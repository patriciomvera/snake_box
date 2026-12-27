import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40466 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3178789) (lf 9224480004834669281302) (lf 1138823)) (node (lf 828759099802173604) (lf 7895990173451506008088) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211819716) (lf 115459526115348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1056857) (lf 747674506776330252) (lf 1056857) (lf 1056857))) (node (node (lf 1216014783430770703) (lf 3539291) (lf 8560181053094384680996) (lf 1216014783430770703)) (node (lf 16174686353) (lf 6862963500321660567580) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 945863679390810145) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 6125057700878335901710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107194376) (lf 927848735286345744) (lf 1062958370958917674) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 738672804676943880) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511223) (lf 1107970178647539732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014031999119) (lf 8043564121643404345360) (lf 9224480052113669275756) (lf 105014031999119)) (node (lf 499761) (lf 9150566947541339553850) (lf 499761) (lf 499761)) (node (lf 138003542139091) (lf 1098987168514752520) (lf 138003542139091) (lf 138003542139091)) (node (lf 137455329837244) (lf 6051225692985136201750) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 565285) (lf 3309867) (lf 9224119719063502241818) (lf 565285)) (node (lf 59926403964965) (lf 8043600154838469885976) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 747686059164614682) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892547) (lf 1125976880844193804) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3211625) (lf 9076843009546522525732) (lf 44531361898505)) (node (lf 64324987297813) (lf 7822257242551085383708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 1044950573076250706) (lf 14027448521) (lf 14027448521)) (node (lf 1080994218401956012) (lf 1062927584633110542) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 120407194837147) (lf 981891932828155950) (lf 1126029657402867754) (lf 120407194837147)) (node (lf 11585104751533025091610) (lf 7600842277067709333544) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 118211661586583) (lf 909811792090447880) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 909818389160312852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351717) (lf 8855419019271705673744) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 88520215609352) (lf 1663171) (lf 1663171)) (node (lf 8191345281055680184474) (lf 1126034055449444360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056895) (lf 7748371183765775745046) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 8560181047596826542106) (lf 40133852274697)) (node (lf 1062952877763625100) (lf 7600977376260437671960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 747687706754334756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361844068098120) (lf 9224281840953506480140) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1728659) (lf 3457393) (lf 8707745999584586399782) (lf 1728659)) (node (lf 65424767508503) (lf 6641584558137745408030) (lf 65424767508503) (lf 65424767508503)) (node (lf 8043744303020015894674) (lf 1062926485121237000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 9076707889463073259534) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043618172539877081226) (lf 6346382602065745772560) (lf 8707809066472044118084) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 8855401020266358947884) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 1125990074983677960) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 891820483057057812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059377319) (lf 7379409281792660979736) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 137449758998536) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832804045) (lf 891789696731086860) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1062931982679621654) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112710479093899) (lf 3293515) (lf 909817289648717860) (lf 112710479093899)) (node (lf 104465350049934) (lf 6641539521041959993372) (lf 104465350049934) (lf 104465350049934)) (node (lf 130306960629901) (lf 882796795087323174) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 909805195020632078) (lf 1925227) (lf 1925227))) (node (node (lf 1252047979033116695) (lf 3424633) (lf 9002956955159259398182) (lf 1252047979033116695)) (node (lf 105015642742935) (lf 8043564129339985739806) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 1125977980355592200) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 945838390622994452) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939724) (lf 7600770206279531741200) (lf 9224281872839343685702) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 8855419035764380090414) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 129749620178952) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 1044946171204288532) (lf 17114816699) (lf 17114816699))) (node (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 891801246435426318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070935) (lf 693631311247785996) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 9076689879462610255894) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597579) (lf 3227943) (lf 7305649328194964455450) (lf 1597579)) (node (lf 1044936280432255142) (lf 9371729699350954491928) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044953874766045380) (lf 134149076582420) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1827025) (lf 8560036924712169029644) (lf 1827025) (lf 1827025))) (node (node (lf 96217938911371) (lf 3440993) (lf 7748542328248197529636) (lf 96217938911371)) (node (lf 12550840467) (lf 8855211860285916020764) (lf 12550840467) (lf 12550840467)) (node (lf 122609439662223) (lf 1107993271278157892) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429734148749316948012) (lf 7453223274187839537166) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118759605141657) (lf 878297595049787416) (lf 945866977925742634) (lf 118759605141657)) (node (lf 16711622837) (lf 8043699237328807100446) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 891795194289242120) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684415537923153974) (lf 882795691481792532) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8191210140627843104918) (lf 7379517363785671557136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 9371927886321861476428) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 1062960569982205960) (lf 138003542139035) (lf 138003542139035)) (node (lf 8523833463) (lf 7305604289999667413014) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 1098962979258712090) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 7600896311467144855576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8043708269824413548682) (lf 882790198017556506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 133056612319426) (lf 8560172032700990390284) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 82209907429036952849055752) (lf 3178861) (lf 9076897052742051069988) (lf 82209907429036952849055752)) (node (lf 93091568025198314593222676) (lf 9150422815860589019164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 639588113840177160) (lf 16174948557) (lf 16174948557)) (node (lf 7181295663) (lf 7305793436785970806798) (lf 7181295663) (lf 7181295663))) (node (node (lf 120407060603019) (lf 981897981551394894) (lf 8560181070686570725444) (lf 120407060603019)) (node (lf 16845889723) (lf 8043618178033072422952) (lf 16845889723) (lf 16845889723)) (node (lf 135804116066455) (lf 1107970178647539720) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363702) (lf 1098969576328445972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98967590600869) (lf 6198808653873847435288) (lf 98967590600869) (lf 98967590600869)) (node (lf 5704851525) (lf 90170758299656) (lf 5704851525) (lf 5704851525)) (node (lf 9224371956382669815962) (lf 7231763265011608305676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 9224110709665224228886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3211591) (lf 9003056027753991962650) (lf 13624254603)) (node (lf 25841409253391) (lf 8855364980474223640600) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 882795695575695396) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 9076743917160580661260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3556974613) (lf 3178869) (lf 7453376409769309945894) (lf 3556974613)) (node (lf 65424633159703) (lf 7527028273677414498334) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 78066667864072) (lf 1744981) (lf 1744981)) (node (lf 132506722107568) (lf 9076743918260092289038) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 51129237069845) (lf 7526974222785304559632) (lf 9076843027138708570180) (lf 51129237069845)) (node (lf 1548469) (lf 7600896323561772761134) (lf 1548469) (lf 1548469)) (node (lf 8120901657) (lf 909818389160312840) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933496) (lf 1062957271447273492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127005875314855) (lf 7895918115857467949080) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 725162012774154252) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832738461) (lf 1098955282677137420) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 7305793441184017317910) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552966797) (lf 3490125) (lf 1107975676205809700) (lf 112711552966797)) (node (lf 7583703085) (lf 7526983236581629083676) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 1125991177113255974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1098956382188765198) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 3539321) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 1515577) (lf 8043591150937750011934) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 91262015406088) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675405039931916340) (lf 1107967979624251412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870935) (lf 9371657637358869921808) (lf 9076861042636729712710) (lf 34636696870935)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905995) (lf 891820483057057800) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578791611) (lf 1126010965704917012) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 57727112241161) (lf 9150341748868272947224) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 88520752545812) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 8559982881516640485388) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 9002920917566147346454) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 172041) (lf 3424553) (lf 8707601877799440515098) (lf 172041)) (node (lf 1342104577880981547) (lf 7896017195049270280216) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 58829979639883) (lf 88520752709654) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810593) (lf 882782497342308364) (lf 1810593) (lf 1810593))) (node (node (lf 7600770206283894702214) (lf 3539297) (lf 9224281854147646013476) (lf 7600770206283894702214)) (node (lf 16308986003) (lf 8043564128240474112028) (lf 16308986003) (lf 16308986003)) (node (lf 999913480378728590) (lf 1044943976006484038) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873101) (lf 9076536752677232869390) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 50031738724379) (lf 878288799225069596) (lf 1107996566926999594) (lf 50031738724379)) (node (lf 1531963) (lf 8855364983772758523934) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 1062931982679457800) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538359) (lf 1044925280483049492) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270367) (lf 8043618164838932889616) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 9372026973210245202010) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 1044950569250865160) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 9002704744784033169430) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 891803995751956615) (lf 3506491) (lf 7453367395972985421850) (lf 891803995751956615)) (node (lf 130304007577765) (lf 7527172385566955733016) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 945844442769276954) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 7748524300655548481548) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252850316) (lf 3162479) (lf 909818389160345638) (lf 7674638256168252850316)) (node (lf 16443220149) (lf 8043699236229295472668) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 738667307118723080) (lf 16174948497) (lf 16174948497)) (node (lf 1648379043382935598) (lf 9076680867865308987406) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 120407194820747) (lf 1144034165206794330) (lf 9224263857341322543172) (lf 120407194820747)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 882795691481792520) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 108856349114388) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12081004709) (lf 7600761203478323494936) (lf 12081004709) (lf 12081004709)) (node (lf 954875284611965122) (lf 107762944606216) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241869853) (lf 8559928838321111941132) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7748380190965030502422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 909811796654784651) (lf 3342663) (lf 7305658340891777351716) (lf 909811796654784651)) (node (lf 3154436111) (lf 8043744270026546003992) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629963) (lf 945846087204503585) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803273) (lf 9224434963340837355532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3309941) (lf 9002902911963730853926) (lf 1237015)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 78068144259080) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 9224480000436622770190) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127537679366701088780) (lf 8043483056850111528976) (lf 9224434994127162933316) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 7600959373956556062766) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 1098969576328445960) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 909835981346619412) (lf 2056315) (lf 2056315))) (node (node (lf 127005338427527) (lf 9371657641756916432920) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007083520135) (lf 88520081621004) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376087631) (lf 6124994649384040972300) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 9002893895968383074326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 918828892453707914) (lf 3277139) (lf 7748515306650433257508) (lf 918828892453707914)) (node (lf 11879702697) (lf 8043492070646436053020) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 127554154201130) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 7748308128972945932302) (lf 8255266891) (lf 8255266891))) (node (node (lf 7896026205551489900678) (lf 3244411) (lf 1044942872669356074) (lf 7896026205551489900678)) (node (lf 8120639543) (lf 7379535385880762466334) (lf 8120639543) (lf 8120639543)) (node (lf 1098997070630109380) (lf 111055640625160) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662517) (lf 84665214124052) (lf 16443662517) (lf 16443662517))) (node (node (lf 52231030431771) (lf 6862963493724590800912) (lf 8707809069770579001418) (lf 52231030431771)) (node (lf 12819292319) (lf 9150666024534118629430) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 1062957271447273480) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846332141) (lf 1108000964973576212) (lf 16846332141) (lf 16846332141))) (node (node (lf 89464347826477860678565896) (lf 7600833261072361553944) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 90170758299668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 738667307521572876) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 8707809041183276679190) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 303117) (lf 3162411) (lf 7305658335394219212826) (lf 303117)) (node (lf 1342130966965370923) (lf 7527091320773662916632) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188956235) (lf 1098966829831716886) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 999920078052524192) (lf 1044912086343565324) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 7600842271574514024582) (lf 3260771) (lf 9076743930354720194596) (lf 7600842271574514024582)) (node (lf 133053390684306) (lf 8043600157037493141532) (lf 133053390684306) (lf 133053390684306)) (node (lf 5436448785) (lf 945866983227408458) (lf 5436448785) (lf 5436448785)) (node (lf 16175177933) (lf 882783596853936142) (lf 16175177933) (lf 16175177933))) (node (node (lf 1270064576834289691) (lf 878304192522305566) (lf 1108000964973576234) (lf 1270064576834289691)) (node (lf 34638576050203) (lf 9150566932148176764958) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 747682203089190920) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775440055) (lf 1125990074983677972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319071) (lf 8043699229632225706000) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 88521021857818) (lf 1450145) (lf 1450145)) (node (lf 120410684874907) (lf 1099005860212703240) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204511772862) (lf 738672805079711766) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 2751668233) (lf 3408193) (lf 9076680874462378754074) (lf 2751668233)) (node (lf 846773498580074636) (lf 8043681219631762702360) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59929625469003) (lf 1107974029354909722) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908841) (lf 9076689873965052117004) (lf 1908841) (lf 1908841))) (node (node (lf 1237139) (lf 3285391) (lf 1125991174495354918) (lf 1237139)) (node (lf 1098981675520925860) (lf 8855419025868775440412) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 891789696731021320) (lf 185823505580115) (lf 185823505580115)) (node (lf 7584194641) (lf 9002902898769591320590) (lf 7584194641) (lf 7584194641))) (node (node (lf 8043492070650799079562) (lf 7600743184681767469072) (lf 9002920942854914785348) (lf 8043492070650799079562)) (node (lf 4094074909) (lf 6862972516317008347180) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 1044925280483049480) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 129749620178964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1324087980348211239) (lf 6420178589958019465240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 116561924366530) (lf 127554154201096) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832853205) (lf 738667307118788620) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 891795194289405974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 9076545771971115532324) (lf 24740957921293)) (node (lf 104465417232550) (lf 9372062965723380514840) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912724033677) (lf 1098968477689872420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621465800) (lf 747675606019375118) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 47832447049751) (lf 3309943) (lf 8707773021182350671910) (lf 47832447049751)) (node (lf 16577454263) (lf 6862972508620426952734) (lf 16577454263) (lf 16577454263)) (node (lf 102762974726246480931749908) (lf 945833992576417800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023667) (lf 82466190835732) (lf 2023667) (lf 2023667))) (node (node (lf 121506572230797) (lf 6198817656675055681552) (lf 8560199086184591867974) (lf 121506572230797)) (node (lf 8523341883) (lf 9150512897748741242926) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 108856349114376) (lf 16711885001) (lf 16711885001)) (node (lf 1702428286225432634) (lf 1098987168514752532) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 1035923583082487942) (lf 6862945483724127797272) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093634) (lf 725164211931660302) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523604055) (lf 9076473701182937939980) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 7748524306153106620438) (lf 3326231) (lf 3326231)))) (node (node (node (lf 43432789811215) (lf 3424597) (lf 9076680879959936892964) (lf 43432789811215)) (node (lf 11879686289) (lf 6862945485923151052828) (lf 11879686289) (lf 11879686289)) (node (lf 5302181903) (lf 891820483057057825) (lf 5302181903) (lf 5302181903)) (node (lf 15906726091) (lf 6125012664882062114830) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945346057) (lf 3416479) (lf 1126007667169984554) (lf 48929945346057)) (node (lf 8120639529) (lf 7896044219945569435678) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 134148203380744) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443416757) (lf 945840589646282772) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550798350) (lf 9371720687753653223440) (lf 9224471026222716846154) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 7896161328929044070458) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961290) (lf 909835981346619400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846266557) (lf 1108015258624950292) (lf 16846266557) (lf 16846266557))) (node (node (lf 128104984289447) (lf 7379481339386699038744) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 107760797122580) (lf 128106595147973) (lf 128106595147973)) (node (lf 1056863) (lf 7748371178268217606156) (lf 1056863) (lf 1056863)) (node (lf 3359007) (lf 9076861016248450646038) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1204359) (lf 3326245) (lf 6125057707475405668378) (lf 1204359)) (node (lf 8560118009301034123428) (lf 8043564126041450856472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044949476249747652) (lf 127554154201108) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 106390194915959185433296928) (lf 7231871351402665394188) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113809185431687) (lf 3318163) (lf 8707755005684329529380) (lf 113809185431687)) (node (lf 12550856885) (lf 7600833263271384809500) (lf 12550856885) (lf 12550856885)) (node (lf 122609439695047) (lf 945863684692525124) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639371844329750604) (lf 738668407033200654) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 101165808427158) (lf 981891930814890000) (lf 1098987168514752554) (lf 101165808427158)) (node (lf 16711622839) (lf 7527172388865490616350) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 747680004065902600) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 1125984577425457172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218043535) (lf 8855220860888101011472) (lf 9224480056511715786868) (lf 122606218043535)) (node (lf 1056829) (lf 9371927876426256826426) (lf 1056829) (lf 1056829)) (node (lf 121510733439131) (lf 1107994367903711240) (lf 121510733439131) (lf 121510733439131)) (node (lf 137454792966332) (lf 6125012669280108625942) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 9592613182896179609608) (lf 3326251) (lf 882790193923702810) (lf 9592613182896179609608)) (node (lf 59927477723179) (lf 9150404799263056248856) (lf 59927477723179) (lf 59927477723179)) (node (lf 129207314800843) (lf 88521021145114) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3228009) (lf 9224416962136467374116) (lf 44531361882121)) (node (lf 11363464596172608667668) (lf 7896044218846057807900) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948559) (lf 1108000967859552338) (lf 16174948559) (lf 16174948559)) (node (lf 8523751503) (lf 1098956382188945422) (lf 8523751503) (lf 8523751503))) (node (node (lf 102814874558611) (lf 981891933633462330) (lf 1126034055449444394) (lf 102814874558611)) (node (lf 12685107355) (lf 7379508369780556333096) (lf 12685107355) (lf 12685107355)) (node (lf 135804116164759) (lf 945840589646282760) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 945847186716147732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3020234789) (lf 9371927853336512643088) (lf 3020234789) (lf 3020234789)) (node (lf 1728707) (lf 10804690952) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029675162) (lf 1126035154961088520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 8560027923010472411158) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 8707755000186771390490) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 7822347312344609701912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 90170758348836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361844068098088) (lf 8560235083095773691916) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1946361877) (lf 3482023) (lf 9002893904764476096550) (lf 1946361877)) (node (lf 34638307581975) (lf 6715371534432717832222) (lf 34638307581975) (lf 34638307581975)) (node (lf 8929188018558074372242) (lf 1098955282677071880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506990739664) (lf 8560235084195285319694) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 9076743947946906239044) (lf 1286173)) (node (lf 1548475) (lf 8855419034664868462636) (lf 1548475) (lf 1548475)) (node (lf 5973385241) (lf 91262283989000) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554745) (lf 909834881834975252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 96218610196615) (lf 7526983234382605828120) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 725157614727577612) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810645) (lf 909804095509004300) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 1098960780235456534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552835723) (lf 3342667) (lf 945846087204552740) (lf 112711552835723)) (node (lf 3288719377) (lf 6715326497336932417564) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 891803996489564198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893035) (lf 945833992576466958) (lf 893035) (lf 893035))) (node (node (lf 118208171532435) (lf 3449251) (lf 9076743931454231822374) (lf 118208171532435)) (node (lf 135802505322663) (lf 8855220868584682405918) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 82464848642056) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 1044917583901540372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 990895282853224588) (lf 7895918111459421437968) (lf 9224317901636362715206) (lf 990895282853224588)) (node (lf 8523341871) (lf 9371927869829187059758) (lf 8523341871) (lf 8523341871)) (node (lf 51133398278219) (lf 134148203560968) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1062960569982205972) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727112241189) (lf 7895963151853741735960) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 909815644944941070) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 7305604284502109274124) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 7748542320551616135190) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597587) (lf 3260711) (lf 7453223280784909303834) (lf 1597587)) (node (lf 1044936280432255140) (lf 6715425574329711493144) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1663051) (lf 135250735710228) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 8707610877302113878028) (lf 1826977) (lf 1826977))) (node (node (lf 113811198697611) (lf 3473761) (lf 8560199067492894195748) (lf 113811198697611)) (node (lf 16308936851) (lf 9371720694350722990108) (lf 16308936851) (lf 16308936851)) (node (lf 999913480378728646) (lf 909835987185123398) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1639370194860736556) (lf 7748371179367729233934) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1269787) (lf 878301993096364056) (lf 1044946171204288554) (lf 1269787)) (node (lf 12416524441) (lf 8855355976573503766558) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 909809593067159560) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684412239320891446) (lf 891802890870751252) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8191210140627843104910) (lf 7896026197850478526480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9372062998708729348180) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 1098989367538040840) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523833407) (lf 7453178242589612261398) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1107970178647670810) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 7896044216647034552344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 891797393312587802) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 9076680866765797359628) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015053) (lf 3244397) (lf 9224480012531250675748) (lf 97316511015053)) (node (lf 12416622757) (lf 9371783744745506291740) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 76967156219912) (lf 14027432081) (lf 14027432081)) (node (lf 8523472943) (lf 7453367389375915655182) (lf 8523472943) (lf 8523472943))) (node (node (lf 120409073885339) (lf 963886881576763476) (lf 8707755023276515573828) (lf 120409073885339)) (node (lf 16845856923) (lf 7527172394363048755240) (lf 16845856923) (lf 16845856923)) (node (lf 9076798002144061571270) (lf 1125984577425457160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968232630) (lf 1107976775717404692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 98967590600869) (lf 6420169582758764707864) (lf 98967590600869) (lf 98967590600869)) (node (lf 5704884293) (lf 91262015512584) (lf 5704884293) (lf 5704884293)) (node (lf 1810525) (lf 7305550241306580729868) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7231871356900223533078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403045515) (lf 3227975) (lf 9076861018447473901594) (lf 10403045515)) (node (lf 3154468903) (lf 9150512885654113337368) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 891802890870751265) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404841) (lf 9224317869750525509644) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5704458261) (lf 3195253) (lf 7748524314949199642662) (lf 5704458261)) (node (lf 12416639143) (lf 7895963155152276619294) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 675618010907656200) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 9224317870850037137422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 9224416979728653418564) (lf 33537051025421)) (node (lf 12684992669) (lf 8043618181331607306286) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 945847186716147720) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521802424) (lf 1098986069003108372) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127004935774343) (lf 8043492068447412797464) (lf 127004935774343) (lf 127004935774343)) (node (lf 113812943986823) (lf 725164211797442572) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810589) (lf 1107962482066096140) (lf 1810589) (lf 1810589)) (node (lf 3457297) (lf 7453367393773962166294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 774704907479523466) (lf 3162451) (lf 1125990074983727140) (lf 774704907479523466)) (node (lf 3288670225) (lf 7600770212876601507868) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 108862456250410) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 1107963581577723918) (lf 1007723) (lf 1007723))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 891820483057057834) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 6863008537417445982238) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 2818736136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 204517015191604) (lf 1125982378402168852) (lf 204517015191604) (lf 204517015191604))) (node (node (lf 52228882915351) (lf 6420223621556246741008) (lf 9076897071433748742214) (lf 52228882915351)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195859) (lf 909834881834975240) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578660539) (lf 1044950569250865172) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 88521021014036) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 8707556834106585333772) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 9076707893861119770646) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 303113) (lf 3457321) (lf 9076536759274302636058) (lf 303113)) (node (lf 10994736881380318609451) (lf 9371756720948718764056) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12175328519692063703115) (lf 909815645481811990) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1777873) (lf 891789696731267084) (lf 1777873) (lf 1777873))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 8560235096289913225252) (lf 7600842263877932630150)) (node (lf 102266796671122) (lf 6862999529118679597084) (lf 102266796671122) (lf 102266796671122)) (node (lf 999913480378695822) (lf 1044943973859000390) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057873069) (lf 7231871352502177021966) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738740763) (lf 878304192388087836) (lf 1126010965704917034) (lf 50031738740763)) (node (lf 33539064422427) (lf 8043735266125826129950) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441748119) (lf 1107967979624251400) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672231) (lf 1062939679260966932) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270365) (lf 7527172381168909221904) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 10805583880) (lf 1548449) (lf 1548449)) (node (lf 122610245001371) (lf 1098993765584617480) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889951) (lf 9076491721079005593622) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1677860873) (lf 3522875) (lf 7748515301152875118618) (lf 1677860873)) (node (lf 103915460010125) (lf 7600959361861928157208) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162635) (lf 1044923634571608090) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845490254913678) (lf 3211631) (lf 1044926379994726438) (lf 936845490254913678)) (node (lf 16443154597) (lf 7896134290838605381660) (lf 16443154597) (lf 16443154597)) (node (lf 1728595) (lf 747674506507681800) (lf 1728595) (lf 1728595)) (node (lf 1648386739964330030) (lf 9224254820455253835790) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 120409073901723) (lf 5756068777307456864272) (lf 7748542345840383574084) (lf 120409073901723)) (node (lf 4094124077) (lf 8043681228427855724584) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 891802890870751240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 111055640805396) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 954875284611965122) (lf 108862456250376) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241820749) (lf 9002650696090946486284) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 9076545764274534137878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3424585) (lf 7453232293481722200100) (lf 1155085)) (node (lf 97318524477583) (lf 9150548914451132366872) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 945846090358997028) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 9224470992137856385036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 30238650343447) (lf 3211639) (lf 9076689888258703278118) (lf 30238650343447)) (node (lf 135802102669479) (lf 8043555122140730982430) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 882783596853706760) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007283) (lf 693636807732150292) (lf 2007283) (lf 2007283))) (node (node (lf 85837127663781805736280076) (lf 8855139796094808195088) (lf 9076897070334237114436) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 7896134300734210031662) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1107976775717404680) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 945864778902454292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875298439) (lf 6420223625954293252120) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023109831) (lf 1125988426924900364) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523604059) (lf 7231799293808627335180) (lf 8523604059) (lf 8523604059)) (node (lf 3227927) (lf 9076680872263355498518) (lf 3227927) (lf 3227927)))) (node (node (node (lf 918828892453732493) (lf 3293523) (lf 8560172045895129923620) (lf 918828892453732493)) (node (lf 11879702673) (lf 8855148809891132719132) (lf 11879702673) (lf 11879702673)) (node (lf 6375989323) (lf 129753177489450) (lf 6375989323) (lf 6375989323)) (node (lf 8255266859) (lf 8559964868217642598414) (lf 8255266859) (lf 8255266859))) (node (node (lf 7896026205551422750854) (lf 3277179) (lf 1062957271447273514) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 7527109338470707314718) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 115454224007176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 882790193923571732) (lf 16712114389) (lf 16712114389))) (node (node (lf 34636696838159) (lf 7527046280379342618640) (lf 9224317903835385970762) (lf 34636696838159)) (node (lf 17114325175) (lf 8043681238323460374586) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 1098986069003108360) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846332125) (lf 1126015363751493652) (lf 16846332125) (lf 16846332125))) (node (node (lf 97318121824421) (lf 6641611576436974796824) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 90168610816020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587295) (lf 7231862344203410636812) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 9002956946363166375958) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 565261) (lf 3195179) (lf 7453232287984164061210) (lf 565261)) (node (lf 1417261) (lf 7600878297068635340824) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972619) (lf 1107974029086474262) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2900074) (lf 1062926485121482764) (lf 2900074) (lf 2900074))) (node (node (lf 1187857) (lf 3309923) (lf 9224317882944665042980) (lf 1187857)) (node (lf 133053390700690) (lf 7379535384781250838556) (lf 133053390700690) (lf 133053390700690)) (node (lf 5436416017) (lf 1044946175029739594) (lf 5436416017) (lf 5436416017)) (node (lf 16175177901) (lf 909805195020812302) (lf 16175177901) (lf 16175177901))) (node (node (lf 87421711769747) (lf 927848736225869854) (lf 1126015363751493674) (lf 87421711769747)) (node (lf 67624193450027) (lf 9371927861033094037534) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068499) (lf 84665214124040) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775308983) (lf 91262283989012) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319069) (lf 7896134284241535614992) (lf 1319069) (lf 1319069)) (node (lf 855787295642878112) (lf 134151224172660) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 138003407855771) (lf 1108013059601661960) (lf 138003407855771) (lf 138003407855771)) (node (lf 1148555360443547838) (lf 7231862349700968775702) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4899151881) (lf 3440961) (lf 9224254827052323602458) (lf 4899151881)) (node (lf 1062952877965025444) (lf 8855337958876459368472) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710733) (lf 1125988427864424474) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 9224263826554996965388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 3309935) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 909804095508938760) (lf 185823505596499) (lf 185823505596499)) (node (lf 7584194609) (lf 9076689875064563744782) (lf 7584194609) (lf 7584194609))) (node (node (lf 8043618172539944263826) (lf 7895891089861657165840) (lf 9076707919149887209540) (lf 8043618172539944263826)) (node (lf 4094009373) (lf 8043618180232095678508) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 1062939679260966920) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 134148203560980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 161631296618535) (lf 6641539518842936737816) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 129753177489416) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 747674506507747340) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 909809593067323414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 9224119724561060380708) (lf 42333143965709)) (node (lf 96768768655502) (lf 6198817663272125448220) (lf 96768768655502) (lf 96768768655502)) (node (lf 130306155323533) (lf 91270269976614) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621465768) (lf 78068144308238) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1252030385236410391) (lf 3342711) (lf 9002920926362240368678) (lf 1252030385236410391)) (node (lf 12282290327) (lf 7379481342685233922078) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400518164) (lf 1044913185854963720) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315731) (lf 882787994900283412) (lf 16846315731) (lf 16846315731))) (node (node (lf 846764701413228684) (lf 6862900443329807499280) (lf 8707773038774536716358) (lf 846764701413228684)) (node (lf 4228309039) (lf 9371873826633658515502) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 111055640805384) (lf 14564270233) (lf 14564270233)) (node (lf 13946306040904549089338) (lf 1107994367903711252) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1035927981128999046) (lf 7379454317788934766616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7896134315035445444742) (lf 738678859104550926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604047) (lf 9224047653772882788364) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 8560181045397803286550) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43433863553039) (lf 3539285) (lf 9224254832549881741348) (lf 43433863553039)) (node (lf 16174686381) (lf 7379454319987958022172) (lf 16174686381) (lf 16174686381)) (node (lf 6375989263) (lf 891820489163980868) (lf 6375989263) (lf 6375989263)) (node (lf 16846250187) (lf 7748326143371455447054) (lf 16846250187) (lf 16846250187))) (node (node (lf 84626873552489231146975240) (lf 3359103) (lf 909835981346619434) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 8043618172535514284062) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 135247849226248) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117027414004367540) (lf 1044919782924828692) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 86441664369572614550765582) (lf 7379481334988652527632) (lf 9224480033421971603530) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 8043735281518988918842) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 104576584825608357357961242) (lf 945864778902454280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443613373) (lf 1126029657402867732) (lf 16443613373) (lf 16443613373))) (node (node (lf 128105521160359) (lf 7527055291976643887128) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 108862456250388) (lf 128107132035269) (lf 128107132035269)) (node (lf 761945) (lf 8560027917512914272268) (lf 761945) (lf 761945)) (node (lf 3473695) (lf 9224434968838395494422) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1597575) (lf 3162407) (lf 738675004102967322) (lf 1597575)) (node (lf 1044931881915957412) (lf 8855220865286147522584) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044953874296258756) (lf 129751030005780) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1827037) (lf 7305658327697637818380) (lf 1827037) (lf 1827037))) (node (node (lf 113810124972175) (lf 3375457) (lf 9076689887159191650340) (lf 113810124972175)) (node (lf 12282405011) (lf 7895981168451274506268) (lf 12282405011) (lf 12282405011)) (node (lf 113813078204559) (lf 945863682545041476) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844329750572) (lf 7231862345302922264590) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 118757994471574) (lf 878288798956634136) (lf 1107994367903711274) (lf 118757994471574)) (node (lf 12416622761) (lf 7600959365160463040542) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 82466190835720) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 747687700647411732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7010483411371519295630) (lf 9371729694952907980816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 7896134315027861192776) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 945866977925742600) (lf 138003542139083) (lf 138003542139083)) (node (lf 134156258083004) (lf 693636808805924886) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 891797393312661530) (lf 10134610055)) (node (lf 59926403964941) (lf 9371765728147973521432) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 882790193923629082) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925315) (lf 7453367388276404027404) (lf 1925315) (lf 1925315))) (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 9076861023945032040484) (lf 82209907429036952849072140)) (node (lf 11363716799950966136852) (lf 8043618171436002656284) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 1126015366369067090) (lf 14027448465) (lf 14027448465)) (node (lf 8523751471) (lf 1107963581577904142) (lf 8523751471) (lf 8523751471))) (node (node (lf 120407060603027) (lf 927851487487967304) (lf 7453376426261984362564) (lf 120407060603027)) (node (lf 16845873339) (lf 7379517376979811090472) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068487) (lf 1044919782924828680) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 1044926379994693652) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1315079681447624741) (lf 9372026932528314974224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1613893) (lf 88520752545800) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029609626) (lf 639588114242846732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 8707601875600417259542) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9597722763) (lf 3178821) (lf 9076689881661633511450) (lf 9597722763)) (node (lf 1433647) (lf 7896134288639582126104) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 882795691481792545) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551554600) (lf 8707809035685718540300) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 29139004497941) (lf 3506545) (lf 9076680881059448520742) (lf 29139004497941)) (node (lf 65425170161703) (lf 6862945487022662680606) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929206032956583854226) (lf 1107962482066030600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132506990739632) (lf 8707809036785230168078) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 15944730714125) (lf 6715317483540607893520) (lf 9224317900536851087428) (lf 15944730714125)) (node (lf 12685058221) (lf 7600878309163263246382) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 882796790993436680) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456473) (lf 945863679390810132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127005338443943) (lf 7600770210677578252312) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167328839) (lf 88520081440780) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832803997) (lf 945832893064839180) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 1107967979624415254) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112710479126669) (lf 3391821) (lf 1044925280483098660) (lf 112710479126669)) (node (lf 7583703087) (lf 6862900449926877265948) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 909818394999078950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255283307) (lf 1044913185855012878) (lf 8255283307) (lf 8255283307))) (node (node (lf 100615985488007) (lf 3473785) (lf 9224317884044176670758) (lf 100615985488007)) (node (lf 135801968320663) (lf 9371729702649489375262) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 84664140333064) (lf 134704470319301) (lf 134704470319301)) (node (lf 204517216788564) (lf 1062931982679457812) (lf 204517216788564) (lf 204517216788564))) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 8707908146763358076998) (lf 1302559)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978131) (lf 135247849406472) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846119099) (lf 1098989367538040852) (lf 16846119099) (lf 16846119099))) (node (node (lf 26940786663433) (lf 8043537104443686584344) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 1044923633766301710) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587355) (lf 7453178237092054122508) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 8560199059796312801302) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 106662426919046) (lf 3309863) (lf 7748371185964799000602) (lf 106662426919046)) (node (lf 32438747504683) (lf 7379508360984463310872) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 137449758998548) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 9076545758776975998988) (lf 1810649) (lf 1810649))) (node (node (lf 113810124955783) (lf 3490145) (lf 8707773020082839044132) (lf 113810124955783)) (node (lf 12550856851) (lf 6862972507520915324956) (lf 12550856851) (lf 12550856851)) (node (lf 8191291231262545068174) (lf 945864784204152902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329504812) (lf 8560027918612425900046) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 32437673631771) (lf 900827138058944536) (lf 1062960569982205994) (lf 32437673631771)) (node (lf 16711622825) (lf 7896134291938117009438) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151174) (lf 945838390622994440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684415537855774774) (lf 909817289648668692) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843072142) (lf 7527109330774125920272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9372026971011221946454) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 1107996566926999560) (lf 138003676356819) (lf 138003676356819)) (node (lf 8523800671) (lf 8559982887014198624278) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 1125984577425588250) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 8043618169236979400728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058123378647646346) (lf 891801247240732698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638257863) (lf 9224254819355742208012) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 3309933) (lf 882796790993469478) (lf 114908697059469)) (node (lf 16443187381) (lf 7600959364060951412764) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 675616911396012040) (lf 16174948553) (lf 16174948553)) (node (lf 1648386740367212622) (lf 7748515294555805351950) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 102815008776339) (lf 1117010368419266646) (lf 9002902928456405270596) (lf 102815008776339)) (node (lf 1126004373065261210) (lf 7600959370658021179432) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191327264458147414166) (lf 747687700647411720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 1125991174495322132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11544101029) (lf 6862891440528599253016) (lf 11544101029) (lf 11544101029)) (node (lf 1459212463857270853) (lf 91270269943816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 7453124193896525578252) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 7305658333195195957270) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 3260743) (lf 747687700915863588) (lf 13624270987)) (node (lf 4228243499) (lf 9371873814539030609944) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 891802894830452772) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 9224416948942327840780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801155093) (lf 3228021) (lf 8560181054193896308774) (lf 46732801155093)) (node (lf 12416639127) (lf 8043537107742221467678) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 738668406630367240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 8707908115977032499214) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 9003074065242245660740) (lf 51129237069837)) (node (lf 1548461) (lf 8855274920576303972398) (lf 1548461) (lf 1548461)) (node (lf 14564384969) (lf 1044926379994693640) (lf 14564384969) (lf 14564384969)) (node (lf 1121531562716496056) (lf 1107993268392067092) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 100617059360903) (lf 8855148807692109463576) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 738667307118895116) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826911) (lf 1125976880844013580) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 7748515298953851863062) (lf 3490065) (lf 3490065)))) (node (node (node (lf 918820095555379338) (lf 3195219) (lf 7305793448880598712356) (lf 918820095555379338)) (node (lf 7583703057) (lf 7822131141761518780444) (lf 7583703057) (lf 7583703057)) (node (lf 5436465227) (lf 111061479538730) (lf 5436465227) (lf 5436465227)) (node (lf 876619) (lf 6051207674188580175886) (lf 876619) (lf 876619))) (node (node (lf 7896026205551489900690) (lf 3195259) (lf 909834881834975274) (lf 7896026205551489900690)) (node (lf 3825655849) (lf 7896026205547059920926) (lf 3825655849) (lf 3825655849)) (node (lf 990910679573217476) (lf 107756703088648) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641320629) (lf 738675003700232212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 34636696870927) (lf 7600815242275805528080) (lf 9224471024023693590598) (lf 34636696870927)) (node (lf 17114325179) (lf 7896134305132256542774) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 945863679390810120) (lf 52232909905947) (lf 52232909905947)) (node (lf 138004481663163) (lf 1062964968028782612) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 57728185999369) (lf 6420241640352802766872) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 84671052595220) (lf 57730333745161) (lf 57730333745161)) (node (lf 14967038111) (lf 9002704739286475030540) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 9224281846451064619030) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 565257) (lf 3506473) (lf 9224110711864247484442) (lf 565257)) (node (lf 1342130966160048171) (lf 6863008534118911098904) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486237360290627659) (lf 1044923634303172630) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 909804095509184524) (lf 1777825) (lf 1777825))) (node (node (lf 7600842271574581174410) (lf 3195235) (lf 8707809048879858073636) (lf 7600842271574581174410)) (node (lf 133053390700724) (lf 8043591149838238384156) (lf 133053390700724) (lf 133053390700724)) (node (lf 999912930287337614) (lf 1107994370789785670) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906726093) (lf 7305658328797149446158) (lf 15906726093) (lf 15906726093))) (node (node (lf 1270046982769180699) (lf 981891931620196380) (lf 1062964968028782634) (lf 1270046982769180699)) (node (lf 67624059232299) (lf 8043744273325080887326) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415303) (lf 1125982378402168840) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 1098968476816801812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270361) (lf 7600959357463881646096) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 88520082333708) (lf 1515697) (lf 1515697)) (node (lf 138003676356763) (lf 1108000964973576200) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578889919) (lf 9224065673668950442006) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 8560172040397571784730) (lf 2751602697)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 1062938033081122842) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845490254913676) (lf 3244399) (lf 1062940778772643878) (lf 936845490254913676)) (node (lf 134702591025317) (lf 8043735265026314502172) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 76968632614920) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 7748524301755060109326) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868939) (lf 5829855753602429288464) (lf 8560199085085080240196) (lf 120409073868939)) (node (lf 4094124061) (lf 9150485872852442087464) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 909817289648668680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 115454224187412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724216359) (lf 6198817661073102192664) (lf 30239724216359) (lf 30239724216359)) (node (lf 112163609419970) (lf 111061479538696) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241820701) (lf 675616911396077580) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9224119716864478986262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 3020038157) (lf 3457353) (lf 7748380198661611896868) (lf 3020038157)) (node (lf 105015105872015) (lf 9371909843336049639448) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1044925280483049505) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 675618010907705358) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47830836387863) (lf 3252619) (lf 7748542329347709157414) (lf 47830836387863)) (node (lf 12819292327) (lf 8855211861385427648542) (lf 12819292327) (lf 12819292327)) (node (lf 102762089264516544363790356) (lf 891790796242665480) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 738672804676943892) (lf 16846348531) (lf 16846348531))) (node (node (lf 85837127663781805736230924) (lf 9150287701274697891856) (lf 9224480030123436720196) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 8043708253324154880046) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 1125991174495322120) (lf 16711885013) (lf 16711885013)) (node (lf 1702429936633856090) (lf 1044943972181000212) (lf 1702429936633856090) (lf 1702429936633856090))) (node (node (lf 819750800968704134) (lf 6641584554839210524696) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151111) (lf 88520215658510) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376087583) (lf 7305586270103599759372) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 9224254824853300346902) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171471) (lf 3342675) (lf 8707745998485074772004) (lf 1171471)) (node (lf 16174686383) (lf 9150296715071022415900) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 135250735710250) (lf 52232104534031) (lf 52232104534031)) (node (lf 7181262891) (lf 9076473702282449567758) (lf 7181262891) (lf 7181262891))) (node (node (lf 13745439023113) (lf 3309947) (lf 1098986069003108394) (lf 13745439023113)) (node (lf 8120639541) (lf 7600896314765679738910) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716100) (lf 127550328307720) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16712114357) (lf 891797393312530452) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882882575) (lf 7822194185559232315408) (lf 9076843030437243453514) (lf 52228882882575)) (node (lf 12819226783) (lf 8043699252721969889338) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 1107993268392067080) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846332093) (lf 1126027458379579412) (lf 16846332093) (lf 16846332093))) (node (node (lf 101716168335525) (lf 6715398552731947221016) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 10804871188) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 7305649320498383061004) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 9076843001849941131286) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 303125) (lf 3244331) (lf 7748380193164053757978) (lf 303125)) (node (lf 59926672416811) (lf 7822239225953552613400) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410416455883) (lf 1125988427595989014) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925351) (lf 1098955282677317644) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3342691) (lf 8707908128071660404772) (lf 9346855575561)) (node (lf 1482805) (lf 7527109337371195686940) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 1062960573539254346) (lf 7583965201) (lf 7583965201)) (node (lf 132507057627309) (lf 945833992576647182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87421711769739) (lf 981891931754414110) (lf 1062977062656868394) (lf 87421711769739)) (node (lf 67623924883483) (lf 9372026940224896368670) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631447) (lf 882790193923571720) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310421719) (lf 882796790993436692) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319065) (lf 8043708236831480463376) (lf 1319065) (lf 1319065)) (node (lf 1614019) (lf 137449759055994) (lf 1614019) (lf 1614019)) (node (lf 138003407790235) (lf 1099008059235991560) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204511576254) (lf 7305649325995941199894) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 4899282953) (lf 3473729) (lf 7453376403172240179226) (lf 4899282953)) (node (lf 1062946280693858444) (lf 9150485864056349065240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551661581) (lf 747687700647411745) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 8707773006888699510796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269907) (lf 3342703) (lf 7748515307749944885286) (lf 1269907)) (node (lf 31339772698647) (lf 9371927859933582409756) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410953392339) (lf 945832893064773640) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279994892218925104) (lf 7748542316153569624078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8043618172539944263818) (lf 8043465042451602014224) (lf 9224281871739832057924) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 8043681230626878980140) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 1098968476816801800) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 135247849406484) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 161631833489447) (lf 6715326495137909162008) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 134151224066056) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810651) (lf 76968632680460) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 945838390623158294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 882795691481841700) (lf 42334217707533)) (node (lf 104465417232526) (lf 6346391615862070296604) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793800333) (lf 882796790993436705) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110232232) (lf 882783596853755918) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1252047977422454807) (lf 3375481) (lf 9224281855247157641254) (lf 1252047977422454807)) (node (lf 16577388711) (lf 7600842271570151194654) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530437) (lf 1098956382188716040) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 891795194289242132) (lf 2056435) (lf 2056435))) (node (node (lf 990879889489084556) (lf 7379409277394614468624) (lf 9002920943954426413126) (lf 990879889489084556)) (node (lf 4228309023) (lf 7896161322331974303790) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 115454224187400) (lf 16711884953) (lf 16711884953)) (node (lf 17114816755) (lf 1126008766681628692) (lf 17114816755) (lf 17114816755))) (node (node (lf 1035927981531652230) (lf 7527028270378879615000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 747686058359308302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6375989279) (lf 6051225687487578062860) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 8707754997987748134934) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863667727) (lf 3359063) (lf 7453376408669798318116) (lf 43433863667727)) (node (lf 11879653521) (lf 8043537106642709839900) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 891820487016497220) (lf 114912858300615) (lf 114912858300615)) (node (lf 137454793089226) (lf 8559982882616152113166) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 945864778902454314) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 8855274911780210950174) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 137447140917256) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1062934181702746132) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 7600842263873569800208) (lf 9224435001823744327762) (lf 87421577519247)) (node (lf 516145) (lf 9371909862027747311674) (lf 516145) (lf 516145)) (node (lf 104576584825608357357895706) (lf 1044943972181000200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 137455329968348) (lf 1126034055449444372) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 128104984289445) (lf 7600842268271616311320) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 111061479538708) (lf 128107668906181) (lf 128107668906181)) (node (lf 761937) (lf 9076536751577721241612) (lf 761937) (lf 761937)) (node (lf 3490079) (lf 9076897045045469675542) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1204363) (lf 3211559) (lf 7231862351899992031258) (lf 1204363)) (node (lf 1044936279962468516) (lf 9150368770466037219352) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045382) (lf 134151224066068) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1827033) (lf 7748380185467472363532) (lf 1827033) (lf 1827033))) (node (node (lf 113811198713999) (lf 3408225) (lf 9224263839749136498724) (lf 113811198713999)) (node (lf 16308953269) (lf 8043555121041219354652) (lf 16308953269) (lf 16308953269)) (node (lf 122609439694991) (lf 1044942876494856260) (lf 122609439694991) (lf 122609439694991)) (node (lf 13429734148749316948012) (lf 7305649321597894688782) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 972878685320454294) (lf 878294296514854936) (lf 1126008766681628714) (lf 972878685320454294)) (node (lf 12416622745) (lf 8043681222930297585694) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 882787994900283400) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537923154006) (lf 90162772344852) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8191075032088930599054) (lf 8043591143241168617488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 8855365006862502707272) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 1044946171204288520) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 7231817313704694988822) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 1062934181702877210) (lf 11208351879)) (node (lf 59926403915789) (lf 7379535382582227583000) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226456770) (lf 882794047985975322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990851) (lf 7748515293456293724172) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849072136) (lf 3342697) (lf 9224434976534976888868) (lf 82209907429036952849072136)) (node (lf 11363716799950764670996) (lf 8855274910680699322396) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14027432137) (lf 1108019657409740916) (lf 14027432137) (lf 14027432137)) (node (lf 7583948847) (lf 1125977980355821582) (lf 7583948847) (lf 7583948847))) (node (node (lf 102814874558603) (lf 954875284275494988) (lf 7748524331441874059332) (lf 102814874558603)) (node (lf 12819325083) (lf 7896026211044618059816) (lf 12819325083) (lf 12819325083)) (node (lf 122609976533143) (lf 1098962979258581000) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968363734) (lf 1062940778772611092) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413531813) (lf 5829873772398985314328) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167980613) (lf 88521021014024) (lf 5167980613) (lf 5167980613)) (node (lf 9224362949183415074970) (lf 6124958620587021942796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 9076536757075279380502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 9224263834251578359834) (lf 10403029131)) (node (lf 34637770743847) (lf 8043708241229526974488) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323595) (lf 882795697723179044) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361843598065704) (lf 9002956940865608237068) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 46731190542357) (lf 3539313) (lf 9224254833649393369126) (lf 46731190542357)) (node (lf 65425170161687) (lf 7379454321087469649950) (lf 65425170161687) (lf 65425170161687)) (node (lf 8929206034056095482002) (lf 1125976880843948040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132506990543024) (lf 9002956941965119864846) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 33537051025429) (lf 6862891436130552741904) (lf 8707908145663846449220) (lf 33537051025429)) (node (lf 12685058205) (lf 9371765740242601426990) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 891803990382395400) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 1044942872669356052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100616656707719) (lf 7822131139562495524888) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393167559) (lf 76974471151628) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810637) (lf 1044912086343385100) (lf 1810637) (lf 1810637)) (node (lf 3375377) (lf 1125982378402332694) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112711552868493) (lf 3457357) (lf 1062939679261016100) (lf 112711552868493)) (node (lf 3288702993) (lf 7379409283991684235292) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 945847192018108454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 1062927584632930318) (lf 7315742795) (lf 7315742795))) (node (node (lf 118209782210711) (lf 3506553) (lf 8707908129171172032550) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 6862999530218191224862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 90162369560584) (lf 134704738771141) (lf 134704738771141)) (node (lf 204517216788532) (lf 1098960780235292692) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 17044242358287) (lf 8855148803294062952464) (lf 9076843028238220197958) (lf 17044242358287)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 137447141097480) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791643) (lf 1107996566926999572) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 31338833174537) (lf 8855193843688383250456) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 1062938032275816462) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070879) (lf 7748326142271943819276) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 8707773012386257649686) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 106505) (lf 3326247) (lf 8560027925209495666714) (lf 106505)) (node (lf 58827831877675) (lf 7600869289869380583448) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 725164212468531222) (lf 58829979623499) (lf 58829979623499)) (node (lf 1810641) (lf 9224119711366920847372) (lf 1810641) (lf 1810641))) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 9076707901557701165092) (lf 6420178585566483398790)) (node (lf 16308986039) (lf 7600842270470639566876) (lf 16308986039) (lf 16308986039)) (node (lf 936862535504150670) (lf 1044943972181000225) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175177963) (lf 8707601871202370748430) (lf 16175177963) (lf 16175177963))) (node (node (lf 50029859676187) (lf 963877532842246168) (lf 1098989367538040874) (lf 50029859676187)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1044917583901540360) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 945846087204503572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1318945) (lf 7600896307069098344464) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9372062999808240975958) (lf 1548473) (lf 1548473)) (node (lf 122610245066907) (lf 1126010965704917000) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800639) (lf 8707556839604143472662) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 7305793443383040573466) (lf 13356032135)) (node (lf 97318390243469) (lf 9371783742546483036184) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 909815645750247450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 7453376395475658784780) (lf 15638257831) (lf 15638257831))) (node (node (lf 936836693155233932) (lf 3342701) (lf 891803990382428198) (lf 936836693155233932)) (node (lf 12685058213) (lf 8043681221830785957916) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 693631310173929480) (lf 14027399313) (lf 14027399313)) (node (lf 1648386740367212590) (lf 8560172033800502018062) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 102815008776331) (lf 1080983770423492698) (lf 9076689904751377694788) (lf 102815008776331)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 90162772344840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957162926262) (lf 107756703268884) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12080971941) (lf 7379400274593406222360) (lf 12080971941) (lf 12080971941)) (node (lf 117111747322053) (lf 10804871176) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869901) (lf 7748272099076415275020) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 7453232285785140805654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 3293511) (lf 7231871364596804927524) (lf 13624369291)) (node (lf 3154468879) (lf 7896161310237346398232) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 909817293339967524) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 9076861010750892507148) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704491029) (lf 3277173) (lf 8707755006783841157158) (lf 5704491029)) (node (lf 16577405111) (lf 6862963501421172195358) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 747675606019325960) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 9224416950041839468558) (lf 16846332147) (lf 16846332147))) (node (node (lf 85835946946058649289785356) (lf 7895909104260166680592) (lf 9076861041537218084932) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 9371783754641110941742) (lf 1548445) (lf 1548445)) (node (lf 16711885015) (lf 1062940778772611080) (lf 16711885015) (lf 16711885015)) (node (lf 1121530463204868280) (lf 1126007667169984532) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005875364007) (lf 9150296712871999160344) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 747686058225090572) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087639) (lf 5682272791614206427148) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 8560172038198548529174) (lf 3522833) (lf 3522833)))) (node (node (node (lf 918828891648401546) (lf 3227987) (lf 7453367401470543560740) (lf 918828891648401546)) (node (lf 11879702701) (lf 7895918118056491204636) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 115459526115370) (lf 5302214727) (lf 5302214727)) (node (lf 876587) (lf 7231799294908138962958) (lf 876587) (lf 876587))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 945863679390810154) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 8043600158137004769310) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716114) (lf 108856348934152) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662549) (lf 747682203089190932) (lf 16443662549) (lf 16443662549))) (node (node (lf 52228882915343) (lf 7895963147455695224848) (lf 9224480031222948347974) (lf 52228882915343)) (node (lf 12819292335) (lf 9371927874227233570870) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 1044942872669356040) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 1098993765584617492) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 89464347826477860678582280) (lf 7379472332187444281368) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 90162369667092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587343) (lf 6125057699778824273932) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 8560235088593331830806) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 172045) (lf 3522857) (lf 7231871359099246788634) (lf 172045)) (node (lf 1342130966965354539) (lf 7379517368183718068248) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156383649867) (lf 1062938032812687382) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1712289) (lf 945832893065019404) (lf 1712289) (lf 1712289))) (node (node (lf 7600842271574581174406) (lf 3228003) (lf 9002956954059747770404) (lf 7600842271574581174406)) (node (lf 133053122248850) (lf 6863008536317934354460) (lf 133053122248850) (lf 133053122248850)) (node (lf 5436465225) (lf 1126008769299300422) (lf 5436465225) (lf 5436465225)) (node (lf 15906726061) (lf 7748380186566983991310) (lf 15906726061) (lf 15906726061))) (node (node (lf 1270064576834273307) (lf 878294296917508126) (lf 1098993765584617514) (lf 1270064576834273307)) (node (lf 67624059232283) (lf 8855419026968287068190) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441649815) (lf 738675003700232200) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 1107975676205760532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270353) (lf 8043681215233716191248) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 10805583892) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 1126015363751493640) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204511772894) (lf 6125057705276382412822) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 4899086345) (lf 3375425) (lf 9002893898167406329882) (lf 4899086345)) (node (lf 130303739076749) (lf 7896107267041817853976) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1098966830100152346) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108013067185733798) (lf 9002902897670079692812) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10403111059) (lf 3260783) (lf 1107976775717437478) (lf 10403111059)) (node (lf 134702859460773) (lf 8043744272225569259548) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823237144659) (lf 882782497342062600) (lf 185823237144659) (lf 185823237144659)) (node (lf 7584194665) (lf 8560181040999756775438) (lf 7584194665) (lf 7584194665))) (node (node (lf 6862900449933387776138) (lf 6420151563962208682000) (lf 8707773037675025088580) (lf 6862900449933387776138)) (node (lf 4094074925) (lf 7896134297435675148328) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 945846087204503560) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 127550328487956) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1324087980348211239) (lf 6346391613663047041048) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 116561655931074) (lf 115459526115336) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241755165) (lf 693631310173995020) (lf 6241755165) (lf 6241755165)) (node (lf 3457285) (lf 882787994900447254) (lf 3457285) (lf 3457285)))) (node (node (node (lf 5167521805) (lf 3490121) (lf 8560036937906308562980) (lf 5167521805)) (node (lf 855780697969049742) (lf 9371927857734559154200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 1098968476816801825) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 738668406630416398) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447000599) (lf 3277175) (lf 8560199068592405823526) (lf 47832447000599)) (node (lf 12819292311) (lf 9371720695450234617886) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632852) (lf 909805195020582920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 747680004065902612) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386186381) (lf 9371648630159615164432) (lf 7748542346939895201862) (lf 103914386186381)) (node (lf 4228341791) (lf 8855364992568851546158) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 107756703268872) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936633856058) (lf 1062958370958917652) (lf 1702429936633856058) (lf 1702429936633856058))) (node (node (lf 1035927981531660455) (lf 6715371531134182948888) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023044231) (lf 725162012908371982) (lf 127008023044231) (lf 127008023044231)) (node (lf 6376054863) (lf 8707538819708075819020) (lf 6376054863) (lf 6376054863)) (node (lf 3293463) (lf 7453376400973216923670) (lf 3293463) (lf 3293463)))) (node (node (node (lf 25840603766799) (lf 3391829) (lf 9002893903664964468772) (lf 25840603766799)) (node (lf 11879686313) (lf 9371657643955939688476) (lf 11879686313) (lf 11879686313)) (node (lf 5302214671) (lf 137449758998570) (lf 5302214671) (lf 5302214671)) (node (lf 16846266603) (lf 6051225688587089690638) (lf 16846266603) (lf 16846266603))) (node (node (lf 48929945346069) (lf 3342715) (lf 1107993268392067114) (lf 48929945346069)) (node (lf 3825541145) (lf 7822257243650597011486) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 129749619998728) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 909811792090447892) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572614550798358) (lf 8043555114444149587984) (lf 9224434997425697816650) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 8043708259921224646714) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 1126007667169984520) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846266589) (lf 1099008059235991572) (lf 16846266589) (lf 16846266589))) (node (node (lf 128104447402149) (lf 6862972505321892069400) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 107762944606228) (lf 119310502125765) (lf 119310502125765)) (node (lf 778329) (lf 7453223273088327909388) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 9224416954439885979670) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 565269) (lf 3260715) (lf 8707610884998695272474) (lf 565269)) (node (lf 24741897609229) (lf 7896026202248525037592) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 738678859909857306) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990887) (lf 1107962482066276364) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3178857) (lf 9003056033251550101540) (lf 26939175854089)) (node (lf 33538661720085) (lf 7600896313666168111132) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 1107996569813041226) (lf 14027448525) (lf 14027448525)) (node (lf 15906480301) (lf 1044913185855193102) (lf 15906480301) (lf 15906480301))) (node (node (lf 102815008792731) (lf 927848737299611694) (lf 1108015258624950314) (lf 102815008792731)) (node (lf 11585104751533025091626) (lf 7379481348182792060968) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804116164807) (lf 891797393312530440) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 891803990382395412) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1319057) (lf 8043735258429244735504) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 88520081375240) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029675210) (lf 1108015258624950280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204243140798) (lf 7453223278585886048278) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 7748524308352129875994) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 9371846792941266337816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344237589254090412032012) (lf 747687708901818404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 9002920912068589207564) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161240211) (lf 3408241) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 65424767508519) (lf 6420223629252828135454) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929206034056162730178) (lf 1044912086343319560) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507057856721) (lf 8560199055398266290190) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8043618171440365453450) (lf 5829873768000938803216) (lf 8560235113882099269700) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 7896161321232462676012) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 1107975676205760520) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 137447141097492) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 161631833538599) (lf 6862900447727854010392) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 135250735710216) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 882782497342128140) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 1044917583901704214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 891802890870800420) (lf 42334217805837)) (node (lf 855780697969049742) (lf 6420178592157042720796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886822541) (lf 882796797234806822) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129196200) (lf 891790796242714638) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1252047979033067543) (lf 3408249) (lf 8560235097389424853030) (lf 1252047979033067543)) (node (lf 16577388695) (lf 7895990176750040891422) (lf 16577388695) (lf 16577388695)) (node (lf 134704738771155) (lf 1107963581577674760) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990867) (lf 909809593067159572) (lf 1990867) (lf 1990867))) (node (node (lf 990895282853224602) (lf 7526983229984559317008) (lf 9076707920249398837318) (lf 990895282853224602)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 9150562459341049888920) (lf 127550328487944) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114816747) (lf 945866977925742612) (lf 17114816747) (lf 17114816747))) (node (node (lf 1384489) (lf 7600815246673852039192) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 88520215838734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523603999) (lf 6125012663782550487052) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 9002902903167637831702) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1216014783430656015) (lf 3359067) (lf 7748524313849688014884) (lf 1216014783430656015)) (node (lf 16174686377) (lf 6420241642551826022428) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 909834887673495620) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 9002704740385986658318) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210760) (lf 3539327) (lf 1044943972181000234) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 9150422816960100646942) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 693636807732150280) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 1098962979258581012) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122608365592731) (lf 7895990169053459496976) (lf 9224471044914414518380) (lf 122608365592731)) (node (lf 499769) (lf 8855419042361449857082) (lf 499769) (lf 499769)) (node (lf 121510733439179) (lf 1062958370958917640) (lf 121510733439179) (lf 121510733439179)) (node (lf 137455329968316) (lf 1126035154961088532) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 128105521160357) (lf 7822203197156533583896) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 111059332055060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1056861) (lf 9224110704167666089996) (lf 1056861) (lf 1056861)) (node (lf 3522847) (lf 9224470997635414523926) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p40466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446a901c39d0c5123d68fb911291db18843198631115300c4006487da3fe201a439c85d10dd20163f687a7910623d2346c50524060f0a2ffc41b247e216c18887a905361f4415d80da857b0af42ff86898022003c6de45f981022024280c8d50f850af612882bc89f7140427d86028baf3ccc2278f2e8a1b23f44174411859248ea18fc0c11e1d0af62ff814302ce00d404d8011002a004c15e831f037620243d587c30102104433188ec863f00d40b3922d0bfe050c04d8011002a004c18f847711d90e0e22f8f38863f00d418f88a90f4e491a18fc31f07060af4009800f0022065c04f85ff006a00cc0b3922524921434206868a8a1b16c4009800f0022065c04f80350066489492482c9028606ec23580330142065c04d8015001e202c3d687d501ba13dc2eb922f00020024024911121f618c41f0431f857a16c4009800f0022065c04f85ff006a00cc0b392252492050c050809b002a489c0aa87bf0fe21fd443e87b30f7220e443388730f4a14340dd880510121e9c3d588a90f86020418f84110d1a23b2286c03502ce48b43d286010bf200d40198167244a0b24050809b002200540078013063e491c3d388a90d1223b4286922b01b9143623885730a19491e40281ba863f103421f42bd832e027c2ff80350066059c912809b063e0af4916c081238b1f0c3d5880903750c7e16181430022005400780130376201c3d487e702320cd491387bf105e0c7c332867111db23b4035924700d923b60248f32857b00d40b382bd066a47121ecc39f07b10af62ff803502ce47140078011032e027c01a8033244a489c3df887d105e0af416182c9063e11ec23c81bb100e202c3d487ad10da23b43ea875501ba1e841c288390f661fc40aa85fb0b6a48b28e2d1c50231489e3f78837244d493647c87f0a4970e1446088c31079492619d8229104a209c3d987b910721fd4913d22710e5491e923823708aa4182923d10d089e43ca922c7a50d0948fe08c87eb0f5a217c20d523b81b61f543d6880b037948e6437857991aa23c227ec50509fa15e4301887f11fa2212917d22f00d948de1ce83f907b1175e2eb847109fa180c44387b310ca10fc34551c5a38a1f9a917c4310d1521ce15e82c3070917fe01a82490bfe21cc1899238981336e41598dc8980b1b643144bf98db21cb2439c5ff006a00cc0b38249244a0b0c15e82c90576027c0cb8011001e004c91482a324760c4418e811118122fe4921922f178e0e1441c87b30fe205542da84b910e61bac3d788d097f300d40198249244a0b0c15e82c90576050c04f81970136004400a800f2486001c060806d247e10c40aa87f10f6620e41c28bf9246e117c602524385361b6436e8f7ea3072064653c8eb1151302691d831d062200d401981670492489415d8011001e004c6048dcd1b9236e436e9240981348ec08883110bfe00d401981670492489416182bd05920aec0a1809f032e026c008800f0026460c00380c100da48fc0aa87f10f6620e41c28ca717e63024920c2b3052948fe01a8249002200542da91c70cea06ec40387a910da12e47af844f1e89471e12491c7042948f615981b0a47717fc01a82492473471c108518386220c7414d86d30db21b748c152378cd248d610a88cd90321e9c454868a8bff00d401981670492489416182bd05920aec0a1809f032e026c008800f0026086c19d9229054617fc0aa87f10fea1ecc3dc8839104e0e1411687a30f4a19a45e38073246a10c434188ab0f56233437352358cd21e9404d807300d610c40038ca705360c4490e881924671e9c4548682994f1b4c36c8ca68bff059c01980350492489415e82c30676004c0078197013e17fc1c288390f6620941168669246347940dd4895912a186a917c0c11b8948b625c850ca4571f543d6880b037548a6415882d0f661ed441c87f3070a489e2ff8154a44b06dc06d92239016488645c87d4a43f03040065209a4120f02427c883109d48761248218a43711ac8de47b18f62208a90cc6752379485e33a92158836473c10c5213a36e0f02407c7b1101d484640783c5241f1ec4428520d91de1f02905c521005a03ca904c84f11062032903d201078948161e292038976480642491ff91de21b242ec8d510b947f6331861aa3f713348f548038f62200a8fcc66f233d47de36e8628a3eb0e8422783b8a3e7200440c51f1828a045a8f7c4f7097547b644188729133226430d51eb8c3612e444cc89910e322e443851e987f219628f3c24b0429479630d880711de22528f1c251037d478644c861a900323ac40051df8cce47228eed19310b9476e10d91d9a32e085a8ebc0450125475621891c8a3a701148e151bda37a106a8e8c61b08de226c8e6841aa39f20848e6c88310c1472e21a8418a39346f420c51c7903647163d488070375470e014800ca38346448c451bf8cde461a8ded19d10b946ee14d82bb037d46e620d83c5236f468442d484591d621128dac2bb2367030414d51b1875e118a8d7c2c9037946b602291ab817246a6012800ca34f011400651a58c360f148d1c895234323bc424519f8c36465410c481d91aa20728cec7ab2337225c30d51998c4a188c29084c6a30f461c8cbc61b232b20748c9c8d5112d46460df918f903646364778806a31711bc1e25189849619bc10c5187849608628c2c6330e51) (ReplayFast.packedGroup 6 0x1fac3d6881f10be0e0c20ac0730862106433a86671e5e117c833438386220044009821b1605074608381cb057a050c0b38033013601d400881d100f60e0c15d80db0fa21ea442d8415083610c4039823724b50e0e008801505360c4491f867524b63cbc11b845f00e5074606880330136004400a81d10576036c3e887a90fce206c42d811906220a6417e82af0706086c11b822f24b6085491d8f1a83a3042c01a809b0022005414d8297062248bc15581190fd61eb440f885f03a20e0e0398431083219d433383831e5d074619e8311043608bc0d38211157e0da48e741078026041c0e8804900223c3227ec26f04ee2afa0e8c10703960af40a181670066026c00a801300d601b410d84fd20ba41bc82783a108aa003483a802f0cd2074483644fd8436059c019801500260e74227845f001a4184829908d005e19a483e81d183a22ffc10a41d18022206c40f87a90f5a1f443f580dd01b6046428582bb0622490a083c1cb057a050c0b3810b00ea041c000800900921eac008824503a248b4119822f09fa313a3d5c0d1006600443d581b121b245ec14d47ab8022004c119822f22e6493c27ec3110f860a62083c10b01a200dc01980350136004400a806b00da08cc117810709fa0aec06d87d10f521f9c08c831105320bf478e8bf70f81072e0a1809b0022005408881cb00f61eac00380c100d601b410d84310fa615cc48b8f348fa71f4c227824f1e651eae00888f50ae61eac0e587d50022004c1278f068fab059c0a182bd0222072c03d88f50066026c00880150faa0aec06d87d10f52206c42d92571e5e19d45648417043610c403952578022495c039843108be105c92dc6750cce3ce292bc011043608cc1178ac91e360b2c91dc2d5239f2fd41cd4ac98cea085a3eac0750216059c0a182bd0ac204440e5807b11ea15cc3ea8001048a00441278f1b24ae07523eac09b0022004c035806d043610c43ea8f07122f19d420b884da39e085a3eac09b00da10c403580d1006e00cc01a8011002a08dc48b82bb01b61f443ea87a90f5a216c42684170cc219d433383c11e5e3c6c90186352201245e14d8297245e069c48b923a91eb050c04d8011002a23d436e8ac900923da2564c06d0dba3da42278f4e91eb072c1228111057a059c008801311ea00040048049189e2b24916c1d121b306c40d682fd055e3c845fe82d524b1074614d8297067a0aac7908f6917fa07440ea4c4f80f600dc0198011002645cc15d80db0fa21f543d487ad10362134564821b046608dc1178c4f042e198433483c122b64364858c6350c51313e8588c6d05961f0247ac1cb0286026c00a801300da23d45ff4c018cd2085a5ffcbff049e41725ffc44f1593093c83048f58286026c035806d03960af40b3810b01a200dc019803500ea004400a8233045e041c27e87d3849e3cba27ec44f09fa1f0e17e8f2117fa1f0616a839a89fb1f0c14c410785360a5c47a922f034e0aac2278ac7136a2fdc08341cb8b62044415e814302ce026c00881cb0006001c00580c100d601b410d843109fa15cc9168f3489fb15840b380330142065c00887d3089e3d7c7908bff1e6615b4108881b0f521f043e8808101ba11ac27b84fd248e3d423e9c011002a3cbc7a18f4f042219ec40d842f0f5211ac3e080808f87113c7908f6917fa06bc19481f50735072e0088c4f0ae6072c3d5c6dd0dbe3dca0e5cc4f02ce00cc0e582bb01b61f4c3d587c308ee02020e5cc4f0ae6072c00481110ac20af40a1816702160344019809b00ea0044009829b052e48bc564807308623004783922d8cea48b2600c011052e0aac14d833d035a495c33a821910361ea43e880dd09ee131c7b98f231802074292cc1f30735495e14b82ab05360cf478d8bf51e7e07460f981d0959300242b08037006600d400880130436018c91d8ac9081a02043e087a910362c0e1088f0695932b244e18b03060a49560ce81078ab6041a91dc2ab2476069c26284c7136a152c929c19d020d313e0e5804902220af40a181670022493c62786dd1ed149461b4832ca49f00cc04d80130576036c3e887a91036493c0398011002a3d0c22f8f331ec619a410c524f843608448588c6d20c20b2c16a9249846608bc1cd4c4f8396012400480010b62044415e814302ce042c06880330142065c04d807500220054009829b052e45cc039917b20a64184627906f08be4234334821910361ea43e087d10102037423585d109ee13f483e92478c6a0f828bdc33d05563da45fe8103065206141cd81ad04e226e28b9c8f51e19072e2d88111057a050c0b380d1006600d405081970136004400a801300d601b410d81cb0422206c3d487c10fa2020406e80db057645cc1ce839f07420e8c313917b0ae611c4893517b91ea41ba8b9c4f70ba211ac2b0800d22f645cc2b98471248e1b7436f90e5005e458a923c4c705360a5c91d9055005e41fa91dc33f045e0aac7b98c0103a145ee227842f0cf63d3a8b9d23b11ea1b6436e86df22f6141c8b948f5853623d414b523ba0a6313c01784fd20f923d619f822f05563da45fe81d186520e6a0e5c431021601d400880151e5e0e74227800d11ea187c78d81d303a2072c14d8abf245f06641b5818491eb004447a86611e6648b623b922b8102105c913c7c111de216a47ac39d11ea15cc90186dd0dbe)) (q (ReplayFast.packedGroup 6 0xaa441587b31072237c1c282c70e7549d61dc8f08911b129c249453983361724034816089ab14e425a860309aa221c43bc8f910ed1eee3dd888d0c0549c61b49271137d49ce2f7837aa4e30d441b78377137a2744937c7a1087d499e2d9868124cd49b61e58030830b00cc085816701b645ec0c289a724d30d3c934526b875e06c478452698336172c0af5267845a110c4148869911e21a2932c83724c723f447d526191de1f420c2c0330216036c8bd80d100ea06640c2818706ea0e1c30285f102be142292ec9f900f628ca91fc7010e0a294a91dd09b0ae64242914c39d115201841dc443f86620bac1c2843f05452fce47c882a9583282403d8a4c936327d403d8a1a91530e740068879041200bc203487983ee0e741fc88a88f8727cc03d8a0e8a1326ac03d89b0887f20ac47c8838857b1e8c26d88770f66221c46f86030a121cea06dc167021603440198035013e065c03a8011001e004c06d8751057a0ba41c4838f0faa10fc4da830505fe26ec4de8f7f065a13f221fc38f07120c2c560832d15890af606d8751057a059c0688037006600d404f81970022005400780130f8645ec48289b5138210fc6df8db9178e2f146dd81f303ee21e41cd8bf31376069c4db833b24c20cec1d789c30b6e05543fa87b9104e08b433f86f90efd2fce1a8833917e6271c2da81550fe21ecc41c838505d60bd44de89cf05c6477e2ac874c97e70ce41a88553075e270c2db81550fe21ecc41c838505d60bd44de89cf05c61d3243cc87911eb0abc0d84879867e26fc18e8dbc8fd321bc26cc8d50fd110fe01980d10f86059c01b8013001e00540088197006a036c8bd89c1136a0af404f91df070e0e2c21f84d904162fcc15c86390cae1b844e788790df2271a26cc09b032e059c06887c322f626d44e08143034e01cc4db88f50676271c2da81550fea1ee44138229063a26fc1b4824f020d10fe009800f0022065c04f8033006a26d401b89c107160e1c1a8875113760ce421f820b0cae273c17a922905521b8437187810b86271a21fc03313760ce41c38351013e065c0088015001e004c0d8843f1e5e0c744df8367137a0bac627443f806600d44da8237067200dc4e089050ea2042c0cb8011002a003c21f83b923ea136422e84b30aea169c4e5443f806600dc4e08035136a1d4405081970022005400788f5138616dc0aa87f50f72219c21f8577139616e43c148798a8216d426d887710f21ecc3da88df0fe61cfc1bf8154a3bf00cc3e18035136a1d440a1809b00220054009923b247e3c24931833d23bd48fe4da82af24b948ee0198037138200d44da87510136004400a801324763c24931839104160fe4785926500e6117c2278f131e1a3c1c332857708e20c7491f5265867e477e8ef8f06a4c72fc41cd827700e6117422f8782a47706c413b8233247549763a8810b065a48ec4df81f3063a3c6a91dc7510216473c19691df863a26fa06dc2bd02ce042c0688037006600d403a8011001e004c06d91df07121f5455f89b51b7207d46dd4abf872e034455f51df81b60af40b380d1006e00cc01a809f032e004400a800f00261f0c91d838724ba002c58189b51382477c4db91ff067637346df8db924c649864e383b90b6a05543fa87b9104e08b41599260a4c736ec0fb8dc70aa61be43a78dc9139e0a1414587351b9618cc3ca8728a4c319fc1c151dfa3be37346dd925f86521b7416a8294a4bb00cc06887c30026003c008803501b60af491d8dcd1b76496619482d5249f1b7414d410381a2040a91dc16701a22c0c4da923b069a493a92bc6570e9d493e13b9243978a0e6a91dd1ff1b722f146dd82af24b148b633b86a0a3ff06c46dc51df84ee0d140d38238a2f703445814f7f86723dfa8b9c23b08be3c2226cc339046e23d44e385b502aa1fcc3da887909b21b841c148f5894e154c1d788f51e394366471882ca11b1b543144abf86161eb23e1c10b00ea06640c2810b0f86044455f4ac1866a0ba4183830b06022b045618f7f86a6313e91482a2988718bc3144bff868a09dc1cd4b03833a040a55fc38d00ea061c1ba86070bce17c49298a0300f6291a47ac1f708111f560cc81848fa719dc31447c3871a01d40c3836b06ea181c2f892530f8328a403d89f68f5b2b1c2ffc55b020913f6562830b137d10563fb83850f7620fa1c1c5c70f09072e62d839a820f2b6c92a89b881b70af40a181670066026c00881cb020e001c060806b00da086c06d83830db21b7420a40db8862000c008801500260c7c7838f091e0a113c22f8f0d24b6106442d88610f521ebc3e8882101ba036c10a850505760914785863503b90e0e218821b0066004411b838324b6106443087af104213f42ebc24f042913f68ef8f38870708dc10d8167002200543e985d707060c4427e82bb01b61f443d4881b042a19a47a4844f1ec513f611b8233052a0acc27e8f4308a61e1227ec45d0f09041e0e581670066004408386d90dba1b7c20acf7f1ee6141c06e84bb23fe1f421c1c119042207463f588b9103d041e0e582bd0286059c0198075020e07441c1807b0cda17fa1c1c10b01a200cc01a809b0022005400983830576036c3e887a90fce206c42d811906220a6420a82fd04360d1427e87ab8cea085227ed04d18860b540c284fd07350e0e04d8011002a004c14d83110232) (q (ReplayFast.packedGroup 6 0x14b2604cf171b96069c037482f8c32056460444118cae495c104874d0dee1bb431981dd0e6200141e784c50a5908a60ab837906ea0dc41b583510fa2066406d8037006600d404f81970022003c11489db135227ac4ec89d713a61e8419a807b029e277c3f787f10be212843df87b3105e20e41c282f113d20c842ac87530c3216f44f2422982ae0de41ba837106d60e2c1c383510fa206640b280db01a200dc019809f032e01d4008800f045222347bf85f10822061a7bfc37906ea0dc41b5838b06a24a2a446c9af147e289c50b87a1066a053c3f787f10f7e1ecc4178839070a0bc451e83210ea21d4c51c86f50e5f16f43c04411882202f42a9809b0022005400792a5027e4a6c250848d111a0e8420e929c88231284068809b0022005400780130c3210447bf84a10002013c912848d0c9e195c1e3872e88231284068809b00220054007801308223dfe05e8f7e882312840198035002a003c0008047009e4894246864f07f2077471584111c054a2e0cb89b124ba2b043e085090f420cd40a787f10f6620e41c282f124f6195c10585590566495a93dca4b00f6281a114c15706f20dd41b8836b07161f440cc80d1006e00cc04f8197013601d40088015001e004c114927f0be2128494581870a9a0f1c2968619017e49ea93fd27f147d4a2e0688199030e05940088015001e128494c85590e564a9495080032516124a446c88d00d94a2e1fb83c903ba4a2a952c4a1008e013c6df92a387ee1232950c5530942026c0088015001e04fc94f929b09194a7e1d0841d00da4a761dc8dbea5370e7c1e5800ca5331284068809b0022005400780130c3249ec00192250c9e195c0ee872b25164a5e1fc8492a51700cc01a8011002a3c742088f4ca44b12849128406a4f712847bf8001008e013c6df848d07f248961e481dd04113dfe09f85bb00da3022114c19713621f0428487c305d63dfa0abc7d10332034401b8033006a027c03a8011002a003c00987d5031a181430386090bda17c42f982290236047408f8157068e0e6c91289eb13be01ec4e982750d46279a912c3470736034403a827124ba4894923828724f60b9c0e381f92513003493ec39f080d49ee4768726a48f1bd492b5225868e209a395c72b0c3e1cba413c29b0da61b743c04157832e055c48389d513d6277c4ec800d0f4201ec21f89d313ae073417386d90531055e0ab87a114b2209c51f4157832e055c912927c82af065c03a815704e21f0c3e0843f1362489614c86270db200340e382e682af0e6c0ab8c099b7e22a46dc48278cae495c3a686cd053108a60688075033206342f985ed0bce18142e687d101b600cc01a80a1032e004400a800f248e08a44d489eb13ca278c3d085b109aa05444f087ef0fe21efc3d9887f110e180c27d853b0af627a43a887530dee276419e87808453491c0688075033206342f986070faa1f4401b803301360044007801317fe4a4c11487a114b249ec51f4229a44a004c0078011013e00cc01b80d101b61f44923928b013601d43ea8199031a2ffc94985f30be217b42f386090c0e18140cb8229251209c428489f10676053c3fa87b9104e08b405e867f002200540078013027e0024027846718120a1c37084c71b7e13bc1dc5289873600440078013252908a65ff8197252e09c4560850913e226c419d814f0fe21fd43d987b91072209c9448228a52f026c5ff929307364a561578db8a51b14142388a44a44b004c0078011013e00cc01b80d101b61f44923928b013601d43ea8199031a2ffc94985f30be217b42f386090c0e17340b28035032e4a3415d927b24ba09140e092251b754a4e023806aa51b4a34948c65724ae101c3a686ed251f18c4398528d946e26bc51c8a3f144e285c38285b106b21d4c0a8879124c61fba945c075033206342f985f10c0e1f540cb809b067a04bc1cd827704e201ac92e8ac10a1249ec4f8833b029e1fc43fa87b30f7220e4413822925120a0c4d8528986be0e1412782f1140d27c64f6807b13e149ee92b86e11811491e0688075033206342f985ed0bce17343e880db006600d40508197002200540078013248e296493d89d5135227a44f289e306724a2293dc0d100ea1f5405e927a94b31e843d18a58a51316c40a7853b0fcd4a1e3de8890a4f7004c0078011013601d406887d50332063493d85e7027e011c8ff8277250b0d341cd528384ae07dc0e283e1080d491e0688075033206342f985ed0bce18142e68197248e27544d489eb13ca278c19c814f0f4216c43f787f109aa1efc3d989e110fe221c27d857b0ea21d4c4ec834325031bcc3c0524780ea06640c685f10bda179c30486070c0a1f5404d927b017a491a93fc7a124fb285c506843f144d491e09f80010012011c02791ff1b7e36e413b839b046a119c1da86570412491c203527b833204bc93b927984ee0cfc1cd527780d647fa3e8c19901a201d43e88389031a181c0824abf8f6a238246fc1510fcf180c3f888f9110d1f460cc810289ab16b426a4415882a053a0c2c839022b23e441240db81a200dc0198035013e02840cb807500220054009810b02ce036c0c28389071e0e5c3ea8abf134e26d418282ff061a26ec4de89cf0f4610fc08a87e70f521f4406e815f0b5716ac2df85c51396271c26ac5cf09a910fe1a9843e9057070c12b42c78f46) (ReplayFast.packedGroup 6 0x13c8ff8dbd1b86086c33a821510421ebc4308e49083506de1c68075036e0024023804f178e36fc4d883270a1204ea0dbc38d013601d409c813706da06dc250929b0bc612342c3929f0aa618620dbc9b10f422b020a7d17b023e046c06d80d10066027c0cb809b00ea004400a800f0026053c1228271036e011c0278bc723fe2f146de82571b86086c1cd81c10cea0cfc10a813b104215843d78861083601e44de89bf087e26ea0dbc271026e49dc19f82a311522fdc1cd414f80ea06dc0048047009e36fc8ff8bc504ee0e6c19f813b029e14262f189f5054f16e42dd83b8829f2f141cd832f032e14240a787c2836f026c09c813724ee0cfc13b81b724850a8e5f8839a836f01d404d806d036e08a6253929b0bc6107424641b7832e14243e18339029f053c3f987b5105a0a8c15382f50dc249ec2ac9256823f45ec08d80db006e00cc04f81970136004400780131092001c0db89c100ee27e41148271000e047c3e887c186ee0da41b7927e836f212400380db013600440078013036e08a677682291b6d1ea64e2807713f906de3e0838d1092001c001917b0236036c01b8033006a027c04d8075002200540078013023e086c7768ef31b6e2fb411b806d1de23bf421884a7089e11743348ef7232a26c423589f515b6105c30385ef080e216c56481f70f520aec7778807049206da8cac033013e065c0088013048a085441087af10c2105c724c07924e226ea4d8c351032e14243e189b10672053c2ac87f124f61ecc17a8bff90720e12582c66f13e3186c8ca82148fa32fac77687d11b6d21268bd811b01b600dc019809f032e004400780130f820d441c38849138201dc4fc888d86ee0da41b7888d24fd212606d8011002a3bcc0078db7013621240098eed034e01cc22f87c1070e0acc1c148a9873a21e400681c3041121263e0838b071a45ec06d80d100ea004400a800f00263bb47798db7073a06c4778821b046e27c42508849077247d422e806313ea181c454484981b6004477e8669002a3bcc01b8b05048a085440d87a9109222cc5ff846b07823bd25ffc46b07f23bec5a8c6b70d612c1603a801101b60054779855301a212840098eed071622a40078db7009200cc2508075091e2b6e2508efd07160fe477d86cb049e1adc5024ac988d6004400a8ef307160dec912831107f22b2477a8a2f9046483c1e049f181b60044009917b1dda1f041c5800f1b6e06c400a8ef3073a03440198075145e0ee48fa84a708ba018c4f888a8945f003c008809f006645ec3e080db17da154c4d8836906de0a4a509c0d9143526c61c58351032e14243e18339029e1fc43d98839070a0bac17a89b124f6195c3a682e304111f56138825c8f8345ec08d80db006e00cc01a809b0022005400780130faa1f042358beb1dda3bcc6db8bff00d601cc77880490862117c77b925b082e216c3d48807055e0e6c0f98eef049206ea4fac4a125461862413c9bd00ee27d23e0c7d501a201d45f58eed17fe3bc4413839b067a09743e0482784e207cc7778249104d27c677b839d0c0e15341fb84fb1dea4a3477c482b8a0a29123e0c9f10f820834413c10700f227f23eacbeb1dda36dc0d882770fa308cc1cd44fb8982130c36d85a48453069c035420f841e01ec03c8ada841f2c1403b8b5082af0804105812d8c5e077208fc06b0362377208ec39d076d046e06d80d1006e00cc01a809f0142065c03a8011002a003c00981990fa2055c17483890faa06342e685e70bda17c42f9812d023e046c08e820f13b627ac4f289e313b21e841ac875304520c0c17e89e913aa1bfc198835f8f2249941c2422993d61e844f184d513c21d4c1ac89d70e0a10fc3c889d511f60c243df89e90e563d34442853b075e180c2d789dc841f0e541c4819700ea0c1417f830d24fe2964107835f0c12181c1ce839f0801083e0cb87c3136210fc3e0412d81a201d40cc8389031a17cc2f685e70c0a17341c78197025a26a44f589e513c61e842d884d502a227843f787f10f7e1ecc43f88870c0613ec29d857b13d204be3a89280825b034403a8199071206342f985f10bda182430387d5072a0ba40cb830505fe083c114890d24fe04b4097835f90560032114c2ff061a1cac52c8305072a0e241148003001604b41af8827247e287c37f8a22904f4a0c78b435f942628bc21f8a2484530e541c482290002002402392831b7108a61ca83891056095c0fd9288841f065c56085090f8626c419c835f189d055e3e8819901a200dc019803500ea055c1ba8229041e276c4e9807b13be17c4250818702360474417420f8452055c1b8836b070e1f440cc80d1006e00cc03a8011002a003c10785f1030e046c08e8e49121a0ecc4134f7f834e082a1d9c5c50b9205641d98dbe9c931284417d29b0925083e1148157070e0664107860502fe057a208d0392452404a107c0330fa2055c1ba80130022065c04f836b0f820dc44d8837915821e8421f87c3006e49741c5822903320594068809b00ea005400781870236047409084110a9a15642a9923f0e563024218882f00d23d344f883f723ea3cf47ad8f67041e0834238922a905f154c2a687c11c5637f41ce83f7034e130471c89f11c92387c282820d1401104656089b1013601d4208882f24f623b42538701181123b639588ed0e52189c36b800d079e)))) (q (q (ReplayFast.packedGroup 6 0x18640af8163054617bc023806f0e560ebc7a6414f8336053a197c4a10336171430c85cd24e50bae250819b0cae495c94886f7081217bc1dc85c90c31041e009800f002a0044050809f006600dc08d811f0206036c0cb8075020e05cc0ba80790a760d8c29b854d0ab2154c43c85ab107209c40cd8825143e294c52782eb0f461b8c21f82c714560cbc415482581b2288c50e87a305ea1b8c26a82bd144216cc3d78a188b57291441c8a1286c709c44548363094216ac46f88390336209450f8a530f4610fc51583411055209606c8a23069e066c1cd837706d2289450a86ff06be28840a7c5bf029d16ae250865724fa20921b1c271033620e450d88fb06c6292c3d1843f0b5628a247dc37706d229349378a289153283c46f887994220364505883986de22a2412c4a104e2195c92b8363082a1d3420386cd06ee0dbc947453b80ee066c068819700ea06dc4f984a10a7614dc303860d0a9a15642a98a01140e27fc3d182f50dc6135415e8a030b6627ec20e89f508ca01840348229036217fe09290068a77128403b817502e6065c03a8879140e1e8c46f8a0101b2209c2ff819b0a7618622ffc5bf0b8a280c26a89fe8a7714ec17a87a30bc617bc5018a090dfe0d7c4fb85ff04ee09fc4f68a05066e0e1441c883b0f661ed441288e1045a1cf635b873c86bf0bd43d1835e91bf12842f483c7092521e625080771212066c0cb80750cae495c20a874d0812280406c8807104e280c38b8a090f42135437989fe820f004c00a80110142027c01980370236047c081819700ea26ec083827124e222a44de887906c6273a43cc11f0336046c019809f032e004400987a310f122a6138888d8382097a43cc43f137e16ae1a0839a8abb1a8c4e643638336195c1cd820b069606c2083c9bb033603440cb8075036e041c1b185370c1a15342ac85531392273c4e387a305ea1b8c26a834f057a272c0af85b3024a04a411489c286c726ec2508905033610544e4855d0b56273c3d183628b57128432b925708121d3438b880713a2272c3d084d50de6271a2aec905082a27244dd89bd0aba273c3d18703087e26fc2d585cd868212840cd815f0c32048c09385ef25361cac203840110f23c5a2aec4a10cae101c1e583c9244a077413b81b1040d14e629c89c286c70d8c2d5861886c70bd43d185cd0bc617bc4e589d10dfe0d8c2ae85ff137e0d7e198875306bd17fe0cd834106ce0e6a2aec27f0d4a273220ac4a1033617a41e3861908021714187c5c90771040e0cd810282a313ec2d0411f8236036c01b8033006a027c0cb8011001e047c17481510aba276c5638a7b060e0c3c0b98b23082a2cd22aec2e9060a0c2c1868a0d138226bc2ae8a3c82a3047c1ca8389023600cc01a807502a217fc4da807704ba274a424c4a1072a1e8c3d289e913ce1f5632886c88bff0e5c1adc0d10bfd054608f839507120ba408d80db0066027c03a8011002a003c009830505fe0c2c186815106b61f546dc81f504ad1f5604d8075008e4a4c0368395071e0e2412b81f522e50d6e0cb88270faa01dc1ad89a7137610544e747d5937226ac4f98a070abb05cc20ac3390f461052161c07b00f226e20a8c30b05fe0c141ca838905d2065c03a8eed03ea3bbc77882570492209c4d589f305860ce4627411f8236036c0688037006600d405081970022003c08f815113b62b1c53d925302ea14dc2ab855d165e2cd42da87a311bd054608f811b01b603440198035032e026c03a8011002a003c0099255136a26a403b817302ea01e44e989df02a21f546df8db9178a06bc0d68807068a09bc09d882b86d20e6a3eac013001e005400880d124aa26d44d489df02a21284023806d0faa0e341b4836f0276275c2f185bb01b218642a689e28fab4a4c137825c8f7f1b3c314415181a22fac7768ef317da06bc0d6880704de0d144f2839b0b620ddc1b4836f02a227ac4ec89d70fde1d4c06c87bf13c623ec2a685e9078e14cc37e8790827b09bc11f411f8236036c01b8033013e065c03a8011001e004c8bd811f138201dc0b989f90faa0e1c446411f823e046c03a8011002a003c09e838d115236fc4158807064e04ea415c00f0022046c08f813d115200546df839d22f6034401b8033036e0ddc1b4836f02760a9c05e81370002013c6de8dc30cea20ac2a6855907ee1cac6e08dcb08e2142c522482b8ac200cc01b80d1023606dc0088015001e36fc1ce838d071620ac10481c5109211dc1fa841b24263702415c3fb07f218646e085e10b1e11c44158dc49153011c19380bd026d053e2f18618827b053c08f917b0236034401b8033013600440078013027a0a8c9498bc5036e22a4138839a9153053c009800f0022026c08f82a325264a52424c619080e17841f0482d8aa613ba0dbc1b70f510a8e13b82a2827b053c08f811b006a026c03a8011002a003c009813d073209dc9498dbf1b7207cc4038dbb02760c441958dbd1b9a092433981bb231e487209ec2a3252636fc5e2839b067a201c09dc13d000e04ea403c39d0942178c15389f50c3210742a983b88547069c1a282a28fa3178430c47c3873a09c4454800d038608023d7c5e3094214220a7c14f017a047a284c41d092106de03d8079020d053e8bd811f0236036c019809f032e004400a800f0026053c0db824506d204ec09b8561008e) (q (ReplayFast.packedGroup 6 0x23e43ee43378f722302187c8c310a90bd6013800c85d30ba41f942eb83420ae2174c3a509e90b1e3de8816857b069c11d4229809e00320d4c26d093a1af20bac883108d05ce36f862882bf1ef43f241518dba0cac05e829a829f012c0a04129865604da093c81d10dd048e8f281be823f1484030411b805a0182083c0bf0207012c00640db843627c2050c5ef0c31027e329874e80d309dc0d3820080c30e7c1f04035806e00cc01a809f0142065c03a8011002a004c06d811b023e066c08182e9020e04a44da89db00ee05cc0ba807913a6277c42484a10246278418785370c0e18342a6855913c627a406c84d513ae279417e89d50dc60af42d989dd083a27d4232806900c206a42ff822882471284483819b01a217142a98619029e17bc2f489e513d6278c06c89d706060bf44f489d50dfe0d7c4ec82f50246049a094c07502a204a2093c5c502bd048e09381230019057e1c7832e82a30e541c4825c82530bfc08380750586209c3d4812900ee03644fc88df140104a608382c30f520bfc413830d060a0e3c17480d1032e27044dd89cf0f4610fc27e8129138e150437182c7066e26dc0a8854d1392135415e89cb0b6604ac29c41518942241420a814f139213544e5412985861ea4250890505fe209c186819b00ea17142a98619082a17bc4e489d10e0a1732083c19b01a20c2c1808129020e2c9406c8b310aa20412094c30b033603443d6410783360d6a081c11f0236036c01b8033006a02840cb809b00ea004400a8013020e040c4da89db00ee01e44e989df05d60d1c483819b01a20d440af89e1061e181c306854d13c6036426a89d713ca0dbc092839b04de0544094800d05eb07349364151833605440b08425083a01ba0afc3470942066c2e285530c32057c0b185e9008e278c06c89d706de0e6c137806f075e06b478442eb93aa276c250835105d6278418785370c0e15342ac89e313d2135417a86e313ca0af42d9850913b90c3e4f084a1120e053c18789e509aa278a175c9db0aa60baa1a8c7a306a227a2187c4a1033617a41e38619061e10021a8c4a10f4a279c13a87d485d7276c250819b0b8a18642f489e301b2275c1b7834f073609bc0d485c503363bb49358163036f011c0374107823e066c08d80db01a200dc019809f0142065c04d80750022005400780130206041c48689c100ee05cc0ba807913f228cc13881b7068e0e6c175837706d20dbc29b860d147e289c50b80d9146e152c2a78a35147a1c044128a39024a0d44094800d07aa070c01843518c1a0d1c197c19b02bd0bae1a38271121a066c1cd837706d20dbc51f8a27142e036451b85e905d628f4380832f146a15044128a3906a2053a197c3470336171430c815f02c6127c023806f034e0ed478442eb944e066c48682eb146a0cbc1d9861906a3128c24f8a3b14620d444f781a724e90d461999266865f0edc77942eb868e066c2e286f702be1d2c05e82a38db20a6a0dbc27103361f041a7839a820f004c00780150022028401980370236047c081819b01b603440cb809b00ea041c1a382a302e605d403c82eb0a6e181c306854d0ab2154c0db82710b560e6c1bb836906de1cac29d8351121e287c52a8a2b247e209452881250f5e0cba1a8c37706de1cac52c834701a203642ae890b144a288c09287af0dfe0cbe1a88129181106de03b80d1032e01d40db89091402281c4ff80d90f46209c26a8a03024a0cba175c07902ea05cc0cb809b00ea1044175453b943a0364527441184e20d1c0cd80d107360ddc1b4836f248e296420888df149a28a450d8a4b0e020bc429d8a430a82209452385bf0bc2186425384ad148229242d98603110e22243d987b510ca238439e844288230d1c0cd827107360ddc1b4836f248e29642d584a1029e10442ae8a1f14a629545158a4f14a2150491f88248abb036450e84d5144110461a3819b0b8a057c0b1804706c702f40a042eb80ee03440cb8075036e242446f8a0101b2209c1b189ff0942053c50184d50f46491c50342a3868e066c0cb809b00ea24141518271107226f417586070c1a15342ac8553073627244e789c706ee1e8c38184d50e56272c092882b06a3066c0b08151207201243e142eb920a20e41a889c511be0bac4de89c9139e1c0c3d184a104e20d1c0cd839b029e0ddc4e5872b09aa1bb44e34351907226f4138834703360e6c1a8837706d227444df85db0822491c4e787010a76271c2a0855d104a272c2df87d0904b1e842d687530c0620943c8453b868e066c2e286ed02be058c02380bd11da17840a04411868e066c138839b06ee27443d08839137a2724382853b0e561bb44e384d5139616fc092855d082220ae09487c31e9910461a3819b082205822aec4ad0ab9209693188848ddb0d1c0cd85c502be058c7a68047075e302229dc2710cae495c376874d0412071439842a3832e026c03a81b70546181c306854d0ab2154c4e489cf138e1e8c26a853b13950cbe1978129084a054229dc125120a14ea092c347033604940af453b894214ec094882e8a7712841a3819b02c20544024882e8547128448288df13920a8c92389cf0f460d8c4e384d5029e272a1b1c347033617140af8163008e0a14197d29b001a071c01842a3937a241446f89c905d6273c38187a309420d1c0cd814f139613544e385c5065e) (ReplayFast.packedGroup 6 0x140c2838fda9557220c20d84f708d60182545c41b10e6220a53dc573110621cc50a4a59869a1e12528c4351e8d293e1f1846b07b929364718fce94971b7405c8a4985b60a6a523ca411f45290e00e801319e9290616d8150947f011c1ce800c947b0e743df4a3b8e6a28ce44a83e10e1528ae19f823e945328743454a27899a12da3fcc6dd0ff12896484814f048a0c4410c4a23856623f2510c4b51429287e26886e8943b086c0d84a1b844a10ec3454a199e3e277e0088d4693071cd4372490788d6105a47ec6dd065602f414c48f9a3da12da477c899110523ae8db841691c7012c4c148d5877e233e20b88c987c6230e21883b4918321cc20c4857873e215a45cc43b082d1fe6195815105761fe2455c6dd01720a6a450c561120d223e00e8f1e910715cc25d4857805a16aa421c471078920ae19b88868ff31c3425d87870ac21dba0c9c1930ff1209e24d88268f531aac46042658b62099227ec5b109f913ee1d184fa85870b0c3d44813809e277a3c8c54310551cfe05c88128e771e8c39f41538326054a0aac19302a91af63d08790832f1e8c39d40a9832e02a2052c197014906563d286bc8203065408040fd832a03f207dc19501f503fe0ca80fe9067210c4194835911e215a3fec88f0ff91f6641a87d88fdb220c3f647d791061f5a011c8c30045219e461886690a7238c429486591f2219243fc8fd10fd227e45c88ce8fd722e43f5489b91aa22aa448c8ef1141222e47588c8911323ac44f461b9136186a301c8910c05221e4458602910b2224301483f910e180a41ec8850c050e1641f83848f6f20f41c240238f6e008a0c8c39d234d05de0c8817682f306440bc40a7832e029a0bdc19102f527ce33589f28fcb0e8c3f247cd87421f3209ec33f02791ee60cb87b883531e940d4411f805a047a153c39d054d01a61828068816b067c05a40af833e02ba059c19f01650ed61ce83b48163067c058415d833605720adc19b02b505860cd816088570e84215418d833206320c4c19903110ee61ce83b889870e8c26144c18746130225fc3a3097d285633a841887630e741d843df873e0f7a1edc39f07b50f761cf83dc898b0e8c26244c78746131a213c3a1084d10be1d0842e821306740844105833a0412214c3a1085110b61d0842c942702ec8cc41878332061a0c5c199031510160cf8404824b16fc092481191c62042420c3850c064a1c4204a11844227c2507c573083528361f183c0906f20dc1c24a0b870a210c4204a0782fa0242502c02900c1280e7ce9009029f02dc0be814e940319c43398665221927ce3378663224124260258908916b140c4f944958c36464c45a448f84a2093c8574261892a1824247425b84b60e2c13049ff8cda105a4fdc66b121527e6368862893ef19ac23c91a493e715c490249b78a0a4692430c6db0c511e9e01589b68eb71d6c3d3886093df46dc20d49ed805603ca4f5c1df03751f1644187c493d3142c1e249e58aea12ea4c5caed00f2262a4f0c7350e15277e2cc842e91af22e446b48f3917223ca4eec1df2461276e0f48b1e93b30f144ead1a11035274e33691d093a3198c8f049cf8ac212ea4e6c3c50d62271e4e1884a912f19ac8fe87590af2225a4e2c46b2349270e46a88b491e319ac3c488f0937b1e243ad49bb8ce215dc20d48f18eb6467447849b98aea243a4c2c025130926de16d80f2936309148cf49ab909e0f124d4c75b247212ea4d2c52b0a062d7a4c2c0b702fa03ca4c1c0b7235126062ba89798a0a12ea47bc6a5233d208e411875b106a23da487c899097524368f281bc92171e243594909804a05f404c48b391de22ca483c46b0835241690881be91f70c448cf489d913a186a476c31d233d238631083b491bf19d41ad48d38cd24762460c6a3130601e457148a9849e0862449c635091521e618e91d890ab10c41ad4849908e259403e8980908f01e403d8ae0907715dc33891c89073186c8d183c0905f083c4ca482b8326031c17b8100904f010413380590a6d1bbe3778628904b19b43588417239a22ea40bc5e50f3d204e16b829b06d603a2202c4b1050202ca201c4030c2610123fcc1790ff223f43e387ef014a0e040a947ff894e16ec30c47f78df21fc62e187808fcf0c2437a874a82c7066c0b147e58db2030426347e38daa18ac3e947df8c0a182423347d58a9a17a42bdc4a10c311056012808e84cb064c2ea810f01b205dc2bd84150ffd098e131898504ca2692131c26d04c62d923e7c193067601640aa47cd809210a217cc2f903e11f2e227804900d91f0e023873c8f8302fc2ae47bd911e1f323dcc26d093a02923dac6cd0f6718ac31447af8c9e18a23d6c52101d51cf605e800c8e07223c3fb46ed8d9a18a22edc5db157a2aac0898a768bb7176c580810f17051b8e1d784688bff492c35e45db8222043458d45cd863a085a02fc5cd12ae017c4bc45cd80b6017454545b39186204a1a8c19506a116ae05b855d808e00322a0c38501fe20ec29dc8e30fbd14e641d8384830b06141c24537832a040405485098fbe238c3e444fd8326043c2ea87e702a5135644787e285eb013417a443f8c061f7c4718888884b1ee43e544158f7a2202208c8fd0ff10d46080835102a90f8647788d287ab1ef43e743bd877a0ece8d1861a86bf224c30d435b8c36477420b43518fe2))) (q (ReplayFast.packedGroup 6 0x10c48d280130442225444883e12336226c40e82151486140c9548d7c9487091431a802f03b207740ef82bb148613dc940c70d0d4a1a12521c3df07c6290c624c6b70c8931160fc81d8988300841604c3da06e13447794bef8272066c0ac86189517134425b450d8ae62a2a162c62f005e0184235841b0ae6004c6838cb710ae3472160c01d1e810afe3e2882083db15cc8f541e7805e4a220f2c1e503ce07b4160875104964b0c61e8a7b112a186c8cd83e1239a207444d8417042a086410e82230d061e94351870d058a0afc190850d252620dc00f8bee987b141c27b824b0c36466c96291cd103a4a8420c8417043215842b9846b08ee0c44030862d256d07960f681e705824a3c21a8c451892092c27c84ff03ca34c23c7c2c901c10b0695281ed83ce07b461e8c41209e10d493e88950c36466c239846d07c247348f6881d11361e3c20c8f970ac6141c25b84cb099a221455f86830d6e1a8c386870705821cea0f6c1e70442186c8cd91cd103a226c10a81ed255520c6281928083db10d492e41e783da4a9441881e7251e4b1612588950c3646348e6841708de4a7450141e79062092c281850703ce280e30d919b239a207420b8419043211dc2b085730622280c74352c38d6e466c44d868283cf140c6268c4b09fe13e41258d3303cb22548cd9231231a20740f282150446079a960c89523362244459889b25694afe3d88214a57b0bec42052bb87ea0f72418c8310496225430d919b07c247348f6881d1136220c10c8311251e105c20c846b08ee158434186b70d461c3416492a3256e4ae631683f907b94ade8078fa3029e3a32947c24b2336207410a861b23da2254459868124fe1ac2418c7511061315638286ae9063141c27b824b112a186c8cd918d1166473440e8215043208741118c550c5a0fe494483d9254611ac4184c5589fe13e495b87a50d6e1ae43408c55251e106295bc6af0e0a06fa952c2212533466c74ac81d23cd230e1fc83dd08d6230c20b41ed83da3a5494c92a520a24ace1d9918aa54b00a40168e811f2e34b478ac477049e2254906803500fd3a561108f15112a466c8d0881d042a4acc2818507091e3eb40128e949e2b00a48cd8013103a175c66749f1899221c425b48d5849e27c20f6d2a503da4144281846f112a186c8d091cd11a914fe24f83b483db4a9495b83bb074a186c0f690570c5a3c520f6c61b239a15a48f6919b113622544598891188230f435b83ef0a7e4aa495a821d0446105c20c846d0ac607b22b4c56908e6106a29fc7370c8214fc25b52b78776310461e83a509ee13e428384ff1f2e4a2482b88950c36466c44888b3239a207444d92b50f1d4a263169288a56b1adc95483ef043a088c187478f882e106423584770ac215cc7408a2520050c3e21c830e87df09343c786ae861f10cc0f6c841110e1ce418786410c8607b41f752ad842a140c283848f1d2a4ab4702843b25554ab69568faca567462c44752b1802632ca957c46f077d4a9695292ae9e2b0fe41ee846b1e294abe110919b103a085444d861b239a4744955c4170d4e1a1a8e8c61b23da4742952c2210a06141c952919b103a226c10a8a1b25563eb4702848f1d2a4ab605c8190a557466c44d862d0442004c6a692a98d6e1a12953c7350c814a96281888f0a0e13dc110806108d6186c8cd91cd103a106c10b82150ac215cc188824f254a4a9c0a780131a054a9e0098d18a54b004c66752a3805200b4736528f8ac64a3c0df52a1805a2c8a94fc249253b0b240df52998a06141c828802d1f2d4a5600a8ce6a527312462288369063186c8e6841b0ae620c23fec7fd070920c644a861b241a46348e68081037e106c1ae82c90ad20c840bb87fd10614a4612481be848f464410a41e7887210cc94781bf037a091c0f38840a51f0b1415f8840a51b40bc7548fc9029e2284484528b8026334a944c3f907bd2cc61d98b31250f047426488f8a5070ecc1e15281a4fa0f1485d527f881a12ea93ec43506b549ee2358f150c3549de08e83b50a96170430c52758cba196418692738a9e1d2a938c0151a593c568e691ed082e10c478a83b0a4df47b444151f3a3e60852936d26524cd49ae2b99016a4cf34b400a904ea4cb008492ec0131a8949561f1924b89920472923d0072487007c776523f862248ae15d829aa453092410a522587ca0f0a908c3490705483e1f483c2a3ff47b48e68573142a47f625c91dd886213241dc51d18862469678a83b8a33b086c8ce91a383be06b28cfc2bb03be076a8cec4310d020ed41f18644930710c41dc84c91305466639a86e8a32b004477f48f991f2186a8c9c3b507720f8c26483c322f7480425b517385660ad492f9249036110560be84149e2b132425b4c93864a0a62647d129208210d42b991c8856b0ad40fa81ae892f140c27c84ff1926323c8948f150c3605d48e684170832158c25a83ad092e0054443830f07e144860a888fd05960b54157839aa0ef12ac0594f15887610d47198a3f225139263ae86289b8f0c4410b4c4f83e60762604c45d07712fb614e81aa978f0dc40c64b5f997e00446e34b3588e227a2598c3e307852cbe1f383c29647340400a8f9a963f140c2838f9c920f1c2c15d81db03be191c32183e30d02241c1ee4aed899a13447844adba0ee133c78a4ac9a0da2b1e00f8f0a9583) (q (ReplayFast.packedGroup 6 0x466c40e8c3f042a08944e1880102ae19fc21886810d621abc235847308ee10343d08e5923ae030495c8157032237ec0ab8191179a0e9444a889107764b0439b92e10c85475e12d8bdb23ae0fe41fb83f50d864b1c5b051d791c20f7272cd19b138630fc40e82150d021ac423b880102ae3a040608e58987f466c44d885d10021b6c0ab82450496093c7408c3f0182396420b8a15255611ac2b08225098a37bc27084dd23ae02b497a4e59887606446f7480182ae07944008e5920fd3ad63d888bc9cb311bc93e9071119f466c30d885d119d20060ab81e525d62254448919b138621740ab81e51002415431a83bb18a2314c1d28e591186424c35b92c30d6211ac23983dd25820f8c39b86409cb30e9444a83e11122466c42e815703ca200482a863507763144629824503b207740ef82bb1cb213dc385870d0d561e3420b88c321261cdc9604e59a5120f7c84983e3189120060ab81e525d6055c0f2824b232e08541128df904320c4444a918d10023a2c0c88ccf9a6e004418f480180ea478c94f82bb1155055e0f282212336186c40e885d109e0854125824f02ae000c4008ccf258a223c0138e3199aa004472f4ccf805e00a4450cccf00223962400c8011142009c0158eb5260a39c2450c8011d2e432c012846f13d23ec2400c02f00523a5a0abce31018238c494988a123362174110889b103a08549558435048a085c18886fd24ba200430e86db058211bc20d85611e2a1dbc2f5879f07120e2c1b9815703a9200692e86db2336088440e8215048a085c188835f100207640ef81a5053a4bb292ed19b0442207410a824b24c92286060919b10ba088444d881d042a4aac21a824b11424972949d29525fe4a4a982c46f13d14b16237841b0ac23c5427b918aa52b38c4060919b10ba088440e821504964b3c450c63518b213dc45080609c63466c42e82211136207410a92ab086a186c42781e51c624a54962912708de27a405c8fcca58b466c42e82211136207410a92ab086a07941259295217a091444a88910c6a31640ec84f703be004c1ef83e3258a312489f529583ca4a5497f9303803a3d4a980d0cb08de27a405c8fb09c63466c42e82211136207410a92ab086a10ec127824b042e0c4430d884f03ca38c485e8ead1c4e0114980912708de27a45258fcca6030e7c0064e31a3362174110889b103a0854955843b049e079494a8e3125ff466c42e846f0c36233e42788ce9c633ad40c88e30a5fb3a5c0c88e06a52b466c110881d042a092c12288951122079494a863518b2076427b81df00264a241ef83e31892364297dcdf3234e3a1297cd2f9002a004478452f99a62007c67352f78db61314261850f258d4bd696386190a323c52979c76f06861e12978c3490f094bbe181874aa5bf4b7c03652ed81820a62975d2e520e12cd6013802f00563a2c83f8b351f414ba623888cea5cf008400e8f44919f233c1e052e5802a34da971c4c5076215842188a14a5c307a465852df869608ea96ec11301014a7e745929f1f414b6e272811c9143228478a52d983d206f296bc4e107714b5669680111e094b4e2708c08a5a3158427b8f14a59f004c966c01d19d14b2e186874aa593007466452c78b02163430c52c587f235b295bc3f907694a963c283870f3d4a86653835ea52b004c6a551d189ca0ee278ac6db098d0b1600a8ccc83cb079400f82c5252931360fd81d8908b12dc437886b10ba211420b8a4f0759312e1f183dc83cb07941628b1f9e120044698490788e226aa27fc02f0c6a0eec21a8c592336225442e889b138622441f08569120e1cdc95a41ed802a34020f2c1ed03ca079e237835a83cb079416284ff03ce291a53dc4a90d8d291e78580111a6507b68e8843b0862079416284ff03ce0e742818b1f1bea00ac2d583b9201213240f64a258cb2280e25186c689ff0e9416281e5148e13fc51282c5074a291c27f8c4b14f6294430d8225109e4b0c5014c4b858a0e9452384ff23a1289630d884f004e00ac8c58e871f3a3c546994a03873a42048078dfb08de27a42d58fa289ff140c27c850709fe2c7c8408c4b189a4b048cd8a03103a2174127841708323a1c23585610ae628948044a47948e0b1496192819e22004469c4a47948e47428d2c02f0c6a1cd44834c59a336225440e889b07c2085412291a4948f0794017863509ee0184235835b03ca00bc31a84f707be0f8c030846b0a0e0b1462c86812336225442e89c31122106c35685730dfe1904523900e98b300bc31a84f707be0f8c030846b0a0e316293dc41b213f21cc25c4c59805e18d48cd8895103a21744488215042e106c122824f062215842b981d9256e077c6244c57a13e315c62c92c083cf18bc01783f903ce0f7427b927a94a3466c44d868a94871e1c38642c583ca088444a861b233646841f091cd103a226c10a8217255610ec521843514a24a0418884f70a06141c1628a4b1f912946110861b239a466c44d881d042a4aac21a8a43112a0f8444891a114a24a06940801d23163d02940c2450c6a00bc8d2c1dd05764a02528c221042a4aac21a824509ee140c52892a92251294631a802f07be07641f181df189200745284a438442186c8e6919b1136207410a92ab086247b452191a509ee140c0f39293803a004c6774a438442186c8e691ed2336226c40e82152556) (ReplayFast.packedGroup 6 0x328439c8e07008a3a5a650c61b23fe1ce46ef80451cf130ae1ce800d1306466c998861b109e226c42e881d042a091412592ab236a10c421d83b507c60fe497e92ad23fe4abc80c4983a3364cc444d885d103a011c0258983043608940d681df03ee1ce46d34983842a091412592ab236a10ec6d343ef912a22440ab89831942086c10e8223036206b40ef80bd07de4ce48ce92c28e73092c91843ef912a224430d91ed2336270c42e839d23fe15a46e38417083211bc23685631bd21adc624864307de0f8c3d187390e6e0edc42084c920ae30aa6f4c0b905663e3477d8dfb209132864c1919b1136217440e8157042a092c955843108760ee41da80bd1b8e4aa472190df194245cc2e1882c9b8f10c41da83e30772132444a88910c3647b48cd89c323fe12dc25c8507081a4cdc05c8f8c9307466c99888951122186c0ab839d001a260c10d8225036206b40ef8db31b8e01146f491ff1c861adc32182b30e6a391a6f4cde905661adc32187351bd9371e6e391ff1d861adc32182b30e6a3b1a6e3ce7d05661adc32187351cfd36ce0858047009637a435b864314461cd46d9498382ae0e74006919b26620d7c445889b10ba207430d8215255610ec99a933d008a4cfc8ff8e4313061b746e382b31c8d4cfe6f486dd1b8e260c1598deca67b466c44d885d103a0854955933106be222c0ab933d1d86260c36e8dc705663b1a99ec431076a0f8c1dc84c923364cc444a88910c3647b44e191ff096e12e473e840d266d4cd60239334a677141c25b53399ed600446c853378d6e190437f86ac9dc73b8c0088d0e9bd336c40258de8a66b466c44d885d103a0854955843b2662012c6d89333a336226c95453319386217440e8477049e4cbe62b8214a65b0924984532b844a4762994c0c109894c9e10d81b1053a4c9621883b909921baa1d6c63b07594c8e2cd80bf1e29468e10d91a2943b287410b532184ee08fa3e0c3a30f81041e1d18106a63f062404c531d9b0200447ac531b868a09bc1cd5319837e0aec16488ab1f994c5e3b785bd25e14c566a5931380223c8a618cc3107354c4639a864693bb085410d89dd03594c3e26686ea943f44a4896873503563d0414e8a1e97db086c21a8681225244b439a86430dce077c5f6530d8e6a1b9a985c215043627ae4f581aca613277406d530793ba055c06dc0db03594bee30886170336067c231806ca5eb13347944c938dba0abc64952e98aae494a971c27b0d8d4b868cd861b10ba213c97452c591ae202a598c50316614b06025873ca36b18bc8da52bfa02e007c77752a3a4fa106c2b9902ea53f00446845295a4fa35b41f483c0a52744fc933c0151b21499600a8d4a9583086c0d64a21a05e005468f49098c3605d48cd885d24fa288423583eb12123422510c43514420eb224bc497016e2b028e5c5732395497668f80111de91e3e283878ea457140c1e151d789460f724f8c5ed01c614ba461c62d073e4a2446183f909ee217c4f883b6a36b07dc0ec4dc783620a6410d8dc6a34b0c141045057a336186c42e91ed082e12dc23584f707b53e7615982969cb315cc8cd861b10ba47b45554dfb8a0e2a2a61fc2bb02a12f3685d8b35803e3c7a0fcc43b086a380c8d38e9283cb0f8c27b83de82af07e4001815703ca466c30d8895103a21744e1884f231a2cd49628c3f042a315c23b8bcd1d0e009c0129051253a3e725e6cbcd253a4a8a61fc24b049e2f34743802720a12f3601780291d012cd659a9055049606fc10c82bb05920c444558fa090034afc43141f9979a466c42e81f902ae200420b846f159120065e6861b109e466c42e81f91002055c21a80c1258a41b25e6d19b1386217440e81f91002055c5e68215044a30fc62bc4170d021ac25e6d19b113621740fc880102ae093c62b8417255611bc1128bcc98af2004060843b049e186c427919b10ba07e4400815718ae06449628df498af4b147434c3f88de11dc5e6ce871bea03040c841f9987e07e45e6863510021b6c0ab919b112a207442e889b07c208641888c57082e11ac030868309ee1a8c8da870c98af466c40e8215044a270c1d184350d020304358847725f530fe5e68635048a077415d919b112a21741f08c3f03f2055c21a8b1e8a8b10d444a88912336270c1dd86b71892190c1f1854507ba4b04235878d0d5907e60ab919b10ba07e420b92c308d64ae494041f9a33620740fc8215112a0f8444889c310ba0e945e68635077620040ab84310d021ac4235847325720f7403083e309ee4a0432091a50e6e474462b41f9912a0f848cd885d179a18d412281dd057607e461fc417144b11ac355806109ee1c320fcc6fd10022f3431a919b10ba09140ec81dd0182077c12788951122270c1d283bb0db6055c33f843b03f218e435b8c490c860f8c2a2873507ba11ac20d86ad0ac21e3426284e518ad07e636d8c3f07f24a2495c92e3097a18d436d84c51e2a137427283c725de30fc0fc8a24987f3a340c88dfa979b20040ab919b112a207442e889b07c22f3461f8417142a158472c821906221a0c35180c10db63c5427b922b0e1939661259266987f2f348cd89c3103a20041d18157086a413c060824b042a1a043588477086a10ec97d4bcd912a46348cd885d103a055c61f821906222f3420b92c308d64ae482b81bf05760b244558fa2979b))))) (q (q (q (ReplayFast.packedGroup 6 0x13c2cc842ca24f059c15fc219057e0202890c0490019437e024844f0855415e333835aa09311c450f4eb98cce079a5c3c6b708de2e1a74bc6b70c8a39fe44888949cfb140c47c43bd8dfe0ef273cc02f07bd390e45986b08e0f1e243834dfb91160d7a6f4c84b0781371e0e082588207009c08148018cea20026d9c1bb114f203c45348019002105a650c49513f5323e8bd83c4990b0f9441c4c8184362c1263ec7350e0d31e60b3808098c3213c1e048239046086262ec8f3103d316626688f898af09440dd4c558182131a625c24b037530fe1cf92c083cb07943234c29849606fa612c57109752fb62b8890e8e131c245d5c8d723c129361d2802125f1289644a88910c8d2886237866d1071287e909841693ab275410a49098cf2012422a842a8e7319bc39c48458cde0852418c67908551e362dc85a48e7b01340064737869608fa353c02f03b91a0612d825d005e09c40ed456986ea062a2a2c30b021113fe2a9854b07b113e627383f70239132e35b92a10d0d125e23b824f08e5087636d859b017e13120dcc7350c85036e0ab81b901b60872239d19b103a21744e1932e81b707dc8da824501b511b614c829706220aec8e043ef81320244111c273016908760ab821d04464994178c24b2611088e10e8895231a466c40e83ef217a092c10c8311263108768cd889b10ba055c0dc856908e610d493e801f08de11b424b86830f4a1a8c10e815726123c7a10ed19b103a0854111821d043210d442e8a150ac649f4235889507c218b403084f7108a1c34383801509960d4c178884126122eaa24bc473086a466c93e889b0d4e1a0a239d19b1386217440e815707de11cc10a8c5708de125c98490ba892f466c42e84731386207410a8c5708d6186c8f6815703720fbc316806109ee220c24b9309202d125e8cd885d1386207410a8c57112a0f8444d873d0c3647b493f447387de092c126cd4500223c720dcc3ef0372093421a92c325250fb614281aa849b09341f781b9112a22448cd89c3113644fc6428c810d6e0fb435892c308d611bc23992b5224e1cdc31a8c4b0c810fb66408c850c36213c1f6912708de4a521f6c245112a0f848cd885d0c6a07740ec82bb03be28942a28416849b0fbc0dc824d086a4b0c933424d912a22448cd89c3113644fc6428c81217a1adc12586af0d624b0c3c6846f256a1cdc32181e91ad907e605c829883730fbc0dc81f92336217412683ed082e2854237857314410fb630d884f233621741f68435233621742b488951122186c8f689c3113611bc2068c8f18f231f46fd43ed99424a8a126c24d0c3647b48cd89c310ba18d41f68c5708d6018427b8883092e4b0c81a801f1df5125e21a9035184a30a427f43ed8c6a22541f0919b10ba09140ec81dd03be0aec51284170d0210d48cd89c310ba106c35685730f4240d46128544849b466c42e861b109e226c40e8215042e4aac1888435049a0fb423792a9191d0fb6951841b13d215cc5258f86849b466c44d885d103a08549558435112a22444e1863518b213dc03083df08d60f8c20d93370ae640d20fcc1b907de0d7c445889507c2224430d91ed23364cc44e1885d02ae07e427c824d18ae11bc1f692c3092e3adc187c0bd0ff2012c312800c849b07e427c8223043a086c1af888b112a224430d884f23364cc44e1885d02ae0914126830f082e11ac23786ab106230fc44a83e123364cc40ab870d0e12141c24b87351212371a418cea918f6288c0258093224209f450f430f861e11bc1f6ca2317d90c3e340856908361ab42b08787061e187430f832b0edd0c3e0ec81df19420c3a0fcc89507c2186c8f6919b1386226c42e863503f20fb462b846b00c213dc93f873d8d061a8c61f870c87db07e41128635073e2254448919b2662055c122873d03b10c3e21a868118fa44a463c8d6918920fb418744f98216186c8f6884f23364cc44e1889b10ba207410a821709f2091495583110c3a187c3108435106211bc206928d0a0e12ea418c41b0ac21dbc3c386ad0d6e44a475789e9149913e68cd93311136217440e8215042e316412292ab0622140c2838435251907e631a839f112a22448cd93311136217440e821518b2091495584f70a0e076421a83df03be0f8c6248a4d1d5d06e61f781f909f2466c40e824b04320c4410a821b112a463430d91ed10ba055c0d681b103be06e415d8831142a4b0c2b98de9249d20c68cd881d049608544e1868118aa4a3a27cd19b10ba20c423792bf233621742b488951122186c8f689c3113615cc441841909f210d462e8c61256a42fa5e6c6b7254d20c693e926b083507e61f781f904964c1a0fcc1f9179a186c427927d106242ea0fcc8951122466c998885d02ae0eec1cf81f91c86086c11281ad0e7b077c6d9873c83f3105c05e81f89c8f11bc20b4bcd88de2f32721d19b10ba15a444a88910c3647b44e1889b103a085492292ab086a103462e90bf1bf712ec27c92b49b8f288c75c4da78bde122a615cc150735260e3678f9c9187154408443ef82ae0fbc4c18c2b043606b40ef81f7017a230c39c93149187186c42791ff11861ce480c8ca18a06462a615c61b23da213c8cd889b10ba207410a824504964aac8da843107720ed426483f926024ab425b498387de466c9988157073a00344c18c2b043608940d681df03ee) (q (ReplayFast.packedGroup 6 0xd5c0c7876f0bb6198433d8c730626282c474873b0d6e1a8c8de8c9c98e731c435b8c72a87b066c55d87a30c220e4c3c187850d9e1b840cc8a7106ae067c4a88915031e185c1cc86390e761b1c4748ab904da282c1998331150e2a54a1d876f0c3a0af432d543b8c160e343af87b50f3d50e69dc86fd0f3d50de30b83990d8d50d6060829b0e461f92a19c19f0332256c1368afca86306640cd8aff021e2aa24d6c199033606744d6810f137d50be3dc814501f950b655d810d1631272e0cc819b033a272c08689b2a857185c1cc86530d9550a630883930ea21e0a3fec0d305de1ff40bd5427985e2f2c21d8c34a84b113c86f842d2742201c1da54238dba0a6c9a1837328430bf4173541f8a062a2a475c46f023a0ee41f1843111d64abaa0ed3ad0c31506e1bb825f283318cc3cf4aed8b7e0cba56dcaed15b5505e2df933e864702f41918298a82b0f949415413860e50462ab8108a81f093c33786b0a81b0c2437b874e84f309e405a540b89ce13a430c5409889a10b2a03c3df09420182a02c6d5280719dc3b75401885a127c21753ff844a10ec42653fd89461b223cdc5f30f354fee337861a90270e8405f88130b324fe631184c6a7ef113c21453498cf64bca913c3670362489c0d752fd893e1b6c97e86db1e2a4d2426253f589ba04729f9c4cf09714fc6331835ea4730ca416c91b28eb312e491c8758a7df20c42f1842ca7db18ac90153eb859e0ab414a53e98c5a0fe432e4129817a04a2506ca0d07694f9e0cf819b00d94f96335861aa7c7141c8e053e18cd648c29efc2b3035d132e33184caa7bb067c0cc8399071a0254048802704b1470633591c0a7b7067c0cc8029090a02423d6c199033a02ec3d653d9804e023a426ca150cea21329ebc199033a000402380eb181d4f5629d8538a7a7185430586330c6a14ca592c6d3052d285e01f8b9e9313067c0ce8b25142e00fc4c453d18ed21e729e7c3eb07ca2eca9e6c30103b54f2e18282fd03b5025e11b81b0812b02540008096a793012c0be814f016e4f1e09b93c58b7e058a9e1ce5702ce3bb2120cc650592304a11ec23d072209029e0c2fd035d391e23c83e5078114d63368e468a130bec2a480ff0a12029a298c5350c0e14c29dfc07706c205ea9dec39d0742171c3b88462a7770bfc13881c104114ee617d8196a76f17cc0c6522f81821b7c9dc829b245e0dac0c5851d276d4ee636f80c106e2039c0c593b78bce131a9dac57509714ece22788e0a763188c30e93af83ba076c14b829b06d209c418282b107354eb62a9854b07bd4eae39887290a2a1d3a9d4c6050c1e12429d3c23504620e6a9d2c3730bd61c8c3cf53a386921fda9d0c04d090a10aa1dbc39f078e4df41da85c1076d475e9b591d70d914e7e31a802f269a01842a68408a69f09d49a7936b26994e76319908ca73700ac17081dca733141425b40af83ee18bc20280af095e1972117c1f70c5e06b4202822f0cba4e5e25780b2a72b12942f18492a72718bc0ed539189461b0a9c7c455046e01ba9c6c1db06de0bf498d5173a2e622ea9c5c77f0f0a18142de93898f3e1dba9c3c5bd0f054e160fb8309035d4e0e2ac8555076d4e063b786cf0f094dfe2f086190a9a152c1db537d8faa17a41db854b0c3115ee1dc842d076a154c2f185b90af54dee1ee80610fff17843ff5379895602d29bbc6b70d0d15a62f68568a4f715c493d53758b92058a9b9c5c502c54dc60d8830503594dbe4689198a6db152c299534d805e4d329b5c4ad0d914da60d68345035d4d9e0fb81aca6cb00bc0305363893e12429b0c7290e624d7e2a7874ea6bb17bc3ce535b8f0e1dba452c30b01d11a9e31a86a68c8f1cd44528646a6a715c49a945458ab615129acc65704154d5e2cb8f14a6974d2c06f47ff8a9a1ffa9aac47708354d4e20d887390e612ea45bc8d7116d04ae1a0812b065d49ae22583f70c31489e17f927881cf0dc407385ed0319291623b841b244e02024c5c1f70c5e197a4bfc199033a49aa4b7c5052409258e0cf899b0332258c03e897f1392034c4c580d1072e0e3417381c1007225ba4e4c19f03320674522893b00f227229a8c6df09854d3e25182750d91229642788a4a69b18d41ee534b8fb221429a4c54b268f17a430c53458b2e10b29a1c6dd05314d0636e8296a67f0d2c19752ef809a19ec2164711a5de1c4438c87d2a67b1c6c97753358a9e1d32997c54b097a14ba98cc0bb0a461b5c2615257861a495a984c669042920c62268830a60f0d3434f878281e31a4c36340ed81da000c078530188be0ed297ec5bb0b82131295fc07100da09e405952b583f60b4c0ed52ad8a060efa5a7c24b169d23468f688d0a34719148d18686a557121421752a989a247aa451c6b70c822d444e188a295a71a8c3528800959f004466e4ab195622c240868b7481b7199c06d4a5d94ba2b4c0888acea54f141c47c52a382a61ee421287f4a33f141c286470b91220f84323919f0e154a560f481ba8827466c42e91e110e24a5420952a188364a5623591ef00c1486e27b921b00c14a4e2bc8758966f0c7410c496f95962cdc03c896e940f012c503528f892a2d42946c669233549fe29084c6a4fb329c42c526b85b603a2933c57309712eae01781da8e0f2eac383524582ca091404c51c18f1226a28cec507121d45ce3e28080a27f) (ReplayFast.packedGroup 6 0x15240c78199033605c453285b1057a0df42ed85d30e390df60a689ad032e50c42a482fb057a06640cd817114ca16c40cf895b031e185c1cc837d0c061b1c371471d8c060bec0cf895b0dc750cc01986cb82be0f549ea437d829a06640b885cf0ade15b42e88af915ea066448c860b071a0aa63cf879d0e3e1c74154867b0c510aa630586170916147c64c42438f6a1e120cbc2bd033205c40a6819b0552090c0cb85cf0ba62be42d985da857b06640b889192852066c1c986170c220e643d287a1173a2bf42ed86cb28761e12121c19902e2066c0a689ad0c2a0e5c2a1853d0a8e2bdc57c8af10b66176c15e82430de61d3a121c2432866066457e82a9033e256c1cc838d0c72195c562803f05ee02a43e4881103de06cc352825915b10af60cc819f12b6066c53286170c22014c02d86e315e5090e30b839904850aa60cc819f12b6185c1cc849d09362bf457882438ca21b2a0cbc14d0332066c0b88a650b62063c301815f029a05c44d68199033e256c0cd8a65072618443c286f30dea2bdc57382f3287d05c60a689ad033e06640c7819b0726184408785d5128e05c42ed87a1286e2a9c24e87830f0a4e04370867b032e50c437986f515422a4c2d68543019a20fc5fe88770ae6135a0cbc19b029a043ca1b8aa70baa06640b885db0f4218441c987850dc21e0c9c0867b135a0bec2a4861d032e31cc33088f6832f1ccc0cf819b128e2a9c24e818f0c2e184431c86590e76239c3dd85af0b5a2a748d88aa082e3066c0a6810f0c2e0e640b886c7154d05ee01980a682e30534087819b02e22a340cf89470baa26b430583930c220e343cf879d05521bf4a188549032e1e143af86e104864ee438f872111ba2a8c54b841101b24efa0b8c171029a175408789ad0c16066c1c9861107320e343cf879d0dfa0aa4a188549032e1e143af86e104864ee438f941b0e4223745518075152e104406c817a832f05344d6854905f6067c0cd810f128e12743d285d5031e0e4c30887bb11ce065c37087848553182c1c6879f0336043c4d6839703320e4c3088399033a51042d98a9701da034c60b86b718561d043c242438336244c1c986110b5a2a84377878482e3067c0cd814d021e251c4d6819906fa0d940b6816906ba176c54b943728822a9ca18849d006614220a6c2430c2e0e6455d819d048628b41548b810a920bec5cb819b154a067c4c8819915f6063c1c98611073209b424e87830f0a05340a483390676051c0a58b69167614dc01f82bd16510536491819d145a067c4c8819915f6066c1b2816d02d20d841ae85db0a122d2c5b5943b007e4eec594414982e212741368841070a05240a687bd09aa1ee40b380fc82e309b40b8816f02d60e143de84d5285d0aa65cb8243033a28b41c9861105520bcc58c4b978486185c1cc87a515771b1c5bf42a9848643645cb82a9033a28b40cd8aa5033e26440c783930c220e1426a8abb165200fc3c88b7b0de61e1255dc24321b22e5c154819f132250ac55d849d16fd43660cc8afb03360d941ae85db28822daa5cbc19b04862a941c9861106722c66a218b6895770674516819b154a067c4c8819915f618540c7838509aa23945b992570de62dec2da8543018e21040b580fc91cb13543de854728710aa60cf899104d609b4594942b16fd090ea14819f0332063c0cd89cb0552043419a8965048617dc30085430a7a151c2a48b13162a2c1c58c82f90b66176c38a86f7141609ac1368acd287a2c5a37bc61503320bdc1798acd15d21bdc92b47158c2a0e5c47f86bd0dfa1bcc3a545b38c160e3438a879e85f306640cd835306b22bbc175d4410bb5090e0cc82a9021a067c4b2833513960e5c0c7819b07262394566803f04d60bdc5cb85db286e2c5c3d2849d15760d4c5779441163218f41218537015203143e48ae9157e204439d82f90dc20baa121c2f704d600fc0cc819b07260e640298059028a297408082430fc206842d982f895770bdc135803f070a2aec3de90d8972f272c17b819f033204344b2826b007e0cd40c7861707321e841ac8abb070a05143de80a9093a2e5a472c199055204344e583930c22239417d82f316322ba4a21c6f50f095106305838d0e2e1e7a472c2a9021a0664472835506a62b8457781c107320e3412c48e5855204340cf819912ca185c1cc88e504da2e5e3638b1691cb0aa4086819911ca2ba44e5819f12ca063c5cb83350a7214ec1c986110f0a1be4a1f8b1291cb063c154810d172e0cd429c853b139603144728100a87f031c0198100a87b185c1cc86550d9550e6020849b27ab040486cc14501512e5e0cc87a50f462c5ca158b1891cb0aa40cc810d1396067c01989648553272c1cb819f0332063c0cd83930c220e64538895106ae1e1437088e50dea1bcc54a8ab506620bcc0668543172e2aec53e942b157209b429c853b21b20404154804103424d645574abb807e09ac9ea810091cb18441c9819b0f0a1b840cc8a7106ae067c4a889cb0c2e0e6455d82fb0a9250f43658ab904da1274a1f943906660cc45438a95288229f401f863d0e76239415984250486014c054544187260e6415e54398336067c4a8826d0a920bec3d186e10c16063c1c68a0b11d250e2a1fc19b033e25441cc861713962aec17d8549287a1b2c55c826d0f4618441c987830f0a1b3c370819914e2))) (q (ReplayFast.packedGroup 6 0x308c0ba8320875b2b4c6174321986a19a4466821682eb022c2ea87511066014c0b8814d0332066c09d8c23033e06741ab8175126616c419a888102a505d604585d50ea217444198393073208ec0298171029a06640cd813b1846067c3088563185e19ec3e59381184e50dc0ba85b1066a054c2be887f0fdd05d661783a106ae17543a88c350cd2067c0cd888512a60c8461a819f03360e4c30885ad0d1625343c288ad0de650ec0ba8955075a30ca2b1c3930732174411d8171029a06640cd813b072e067c30b8611071a102c23188f7110a1ae42d68563129a30c42728784910b067c0cd83930c220cc44a186bb85661e1235cc8f701161754045835702e205340cc819b0276308c61a8b990c16067c0c7861707320e3444284110d8e254c1218ad30d721aec3fe8957107a25143cf853d0e46253a442c14d0332066c09d8c23110a022a47bc08b06ae17544198053029a06640cd813b184616c419a81530fde1044442c24302f11746419805302e205340cc819b0276308c045819f00e625c44bb894108620d5c2ea85d10b620cd40a9875111031fbc208887f02f2090c2be483382e205340cc819b0276308c61a819f0726185c3088399179608fc112883308ce509c4b948338332066c09d814d02e20e641c9823f186a308c5e58225033e25c44bb85d10ea2250419a85b1011617541ab840b064315f44408833064105c60a68199033604ec0458171110a30bc47b88af174d23de21883930c2210b433d8782915f01240268bcb013a2f62442c431186a308c334819f0336102ca138073043601b40228bd900ee085440e928c82e306640cd813b029a30d461186690116067c0b8821b044a2f2c035804500922f64617807906b505c60a68199033604ec61a8885185e308c334868b115a22bc8e687b1082e05c410a48dd984e00545d348858332066c09d814d186a308c334888517b248d4458c04d033e0664122808f004e092c6104885829a06640cd813b1846022c61a866900ee48d2439c7410cb120463a0865a8d5f22cc357471d983e00745f546e390e61062367c57123911a0e3718c1e85531994528408b829a06640cd813b05521744045868307421b3a371c021184d1b3e30883930f0a30d435b943b18651a0e04585d1055206640cd813b029a308c3ae875f0c220e4c3c286b5186a182c0cf819b0c2e0e343cf86b7186618ac3a086590d9e1a0c10d822517961efc9de80728d9f30bc61a84352406309a341cc2f0c2e090c3418bd9008a4f7497d83f91b4d1a0e0cc83930c2e18441cc8467047e2b42121c477049e20020cbc3930c22090a045c5d10552065c0a68199033604ec1c98611270219ec3418b010d4a022c56c46838332066c09d814d186a0aa42e886b718660e4c30893810cf619840cb819f07320e3419a86cf0b621a0c4b486e304ba01d4951805300b208fc56b46e3984606641c9839915ca093c125820d17b2308456b8027236a08ea341cc23185e30d4330868281171a8c6118c2f033e06641cc838d04ba022c4b093dd008a2f2ca1386e281170e641c6825904ba30d435b8c330c220e4c3c286230c3a1ad430586170916022c38e83f927d219640e086f505291c766118c2f186a067c0cc86170c22309c23192fb086a257c5e586e380b22b4a367cc35184630bc0cc8b1b0d071a9435184728ba318441c987828adf30c42b88c2e82e309140cf819908d605c22b6c09517b10aa61c9861105521e0a15ec0c717d50aa615e82a9032e05340cc819b027630d43318199033e185c1cc86c712ce1e1c0cd86ad1162329c34186850862016c10d837d80e62f2a15ec2a9029a06640cd813b0c16067c1c986170c220e649c086c70cc219ec57e8b111846122c2488029057a2b8c047820d008a08fc56a42bd985e30d40cf819b01160af4218806d284d0af620b923310b10aa60cb814d0332066c09d83930c2e18441cc838d08d60af49c086c70cf62c5c58e86ab185e2b8c206825d05522c2a15ec61707321b1c235819f0332259c3af82bd15c605c604a8170857b06640cf8967162e1e1c61a824505790c4e0628bea857b11ac0cf819b0cc61abc4588ca70d061a14218805b081a086c21380731bc90aa6233804527b9065e0cc819b0c2e0e640cb86c714e5065e0cc819b0276053461a86b71866198c48883930c221e0c3c2943b14ee4e0435286a30cf630bc2398c2282e301ec5ec414d8332066c0a6817102260444a1b8a73122206744d3860b071a065c30e82a9057a1e7c38f87b50e4203b45378a6301ae305c35b8c14857b065c30e83930c224e043c142a9872618443c24197872618443c286e1032e066c0a681710226067c0cc8111127e50dc539849d04da1e94488819d134e063c1c986110f061b3c15486f50df229d4536862905f615242d6875f110a1eec2ed8abf06b21cec1c28639062631ca154c61107261e0c0cd814d02e2044c0cf8199022224fca1b8a7304da1e940ce89a7031e185c1cc838d14c20cc417982a90bb64e041ac867b070a1ef43528a5f04ba01d43dc805308ce08fc534805d14b90aa60cd81990c220e4c3c186cf12221d7c3144197829a05c4089819b03320444488860b071a173c2e9856f0ada174453785db055229aa0b8c19f0332185c1cc817112b6065c24e86c715f9065e30b83990d8e05344d681972862) (q (ReplayFast.packedGroup 6 0x19ac650405f8332066c09d805f184505e60cf8199161e267403b8b54829b1b5c28f84c680bf0e4c308819700be1e0207cc00b0c51022e0cf81990759017e369814d011606640cd813b1876017c07c824504c503e60cc819b0276182c30b80f900ea211c1278b6316aa1e242498631187103e607c819f0332066c09d8bd9012a0c6c18a8ae116c60c4c21285df0ff605e218ac60b0c2e092c458889318410c4e0cc819b0276067c5ec80950c3a008c30a860b0c2e0e643c48c390c6618ac3188c2118661b24616848b04962d84026940915221ee42168c2707fe016434f83e51679098e0cc819b027630ec045814d00be03e418a831b0ce60c84131837d00ea0c4c2fa85df0bba2af45c892a300b2085475a86b286fb0e641c6825c84c706640cd813b1876098c58d431386260c8630b8399071a1b243178258862706640cd813b1732063c1cc838d033a0c4c52b8b9104da1ff45b781cf04b10c4e0cc819b027630ec131c399071a1e2412c8633187103e6011867f072e06641cc819d15f628b45c185df06ca03e45bf826d093a064c0bc87fb084a0cdc0538195007e1a9431c8b2916960714104419383322bec1cc838d00ea01dc12e8b4a81f3008c07c869b167503e60cd8023033204ec34c80f880bf05340458199033604ec61d8199033604ec02f80230c2e0e641c68789032630e436487410e520b74610825904962484347862880bf24c431480230332066c09d819f0d2a1a5c5c4807300be2f2a0c9c199033604ec33981930c16185c3c48c3904c618a41d0839f125e122c351892884c7008c1898263041a1a9434b8b42862706640cd813b004619e4617819f142a106c21886a315721a5c02d837c84c706640cd813b072e0e4c1cc838d10be218c43887b1042a098c12c82dd23661cc48f78c3084c7086c0118199033604ec0cf8a910d2a01641be4193804606640cd813b17062dfc49186290cf230bc35286a324290536011808b0332066c09d8c3b072e0e4c1cc838d0da6053413183130ba6104421c8321032618a433c8c2f0ae210ca190cc2107320e3412c824b0641064e30e8199033604ec610808b1876008c305861707320e3412c824b0f161e245a68ad9151a30e424e86a30c622d24245849300ea01340c9842d00b21a7c59c44398332066c09d8c3b072e0e4c1cc838d0aca10ce07b8c3088230e5c1c98399071a0e841d1856e875b0024002809086431a6c34c80f916710c4e6108399071a09645a742638332066c09d814d184230ec04586d300462e6430a860b072e0e4c1cc838d06360c543a98321186215942b8856b185e0e8433c862904b2092c13187b50c5a30e44d28c2c84c706745048615072e067c0c7861707321b245b28263093a0c4c5b386f50e9a1c6414a43218da60e4c07b414d8332066c09d8c3b01161b4c0118393029a0c6c18a875301ee2e6430a860b072e063c1c9861707320e340ce8c310aca15c42b58c2f074219e431486330c5e18d461c874d0d9230b42958503171a2e3c52a826d093a0c4e2a492bc829b1b4c0118199033604ec1cb839307320e341898679185e15c4618814d25d90c4e0cc819b02761854305839707260e641c682bd186215c461783a10c5218cc31a8c39185a14ac3c4850316f90af61d180c1236618a426382db27a505d63c4870c82e319e40a9c04908aa10b207cc21b033e066c0398bcb00ba016454e408b872618443c086d3072618440cc819b027630ec0cf80f90116008c30a839707320e340a980f7053230c4003857117d630bc33c842d28121a7c61384ed099e25d20a9c3930c2206640cd813b0f020536159871c81f306640cd813b033e0e4c0ce8951127a03e43fb82bd133d03e60ce819f127a066c4a8819902760c4c4c3408b843606640cd813b1876008c1cb819f072618441cc838d0f02022c60f821f179601cc22a8c2f0ae230c436880f781824bb43fb84c48117086c0458199033604ec5f580171795022e01183930c221e040cc819b027630ec1cb819f07320e34039809708aa1fdc378806b185e001c2b884c51861008e30b819b1066067c011821b00d60124022860b011612440cd8023043620cc0cf81990276053461a8c2300d60124617866900e610c420b885b241a01145ec8171131e083403f408b8332066c09d814d1066008c10d819f00d601145ec804908ee30ba011c83300a605c40458199033604ec0a68c351732067c0c7819d02ea10c49f38049185e10cc21c802312a224f44c8833506ae03dc0a9899d0fde49342ee8411107e05dc07c8ba6804705340cc819b027620cc1c983990ba208ec0ba843127ce0124617840d186a10d421c84330342014c0b8808b1732067c0ce80f7129624e4011898e81ef05d4419843127ce0124022860b0c2e1242011c3570baa0cd40a984fd0fde1fd4208817701f203dc0114175906605c40a68199033604ec0cf8175131a26649f38949009223dc6174175872618440ba8782832f182c1c6879c82eb05d419083ad02e2067c4818199033604ec0a68c350c160e3433d943713421e7c35b819718650eb60ba85d11066018c0cc819b0276053461a8c230cd230bc50a88630f620854122819f0332090c1258bd927b23082190c171029a06640cd813b1846067c1c986170c220e649c089a30d8e19ec1d689a082eb06640cd813b029a) (ReplayFast.packedGroup 6 0x15240b48771032e176c1b2814902aa2dfa0b4c19d145a052c18d85490f4603f40a3819f1322066457d892300be008c0c7819b072618440c98b7f04da12740a4836502da05a41b0835d0f02176c2848b4b049219dc3ae803f00822ca45b987af2775064e0cc8afb1246017c011860b0336185c1cc838d03260d942ed86c90f3a1f8c3cf43398daa1f4a0c9c19d145a052c18d854901fa03140a3819f1322008c0c78617073205560aa86390d9105563d1873b11d21a6c50582671675052e07e80c5028e067c4c8819d145a017c011867f0c2a0e5c0c790d902962e6c3a786390ba22dfc04f8b29007e2ef20a5c05f21b203f40a3819f13220674516819915f6008c0c7819b0ee2065c2ed87a102962dfc0a485430de62dea0a5c1990336017c0118771032e10cc2ed40fd833a28b417d82f306362da437a819d145a0bec18d82ef0492248c0118615072618443888780818b06745168923004618541c986110dc21e0406282ef05f60924388831a818b008c1c986110dc21e0433b819d145a248c30a860b071a03140638b7b09de030436d91b31e2a18a43b787250f3d03160cf8991018a2cec1338147033a28b402f818f01fa18042fd85490f9e0c6c38190d9070903f601183930c221b843c08677033e26440628b3b00b2099c0ce8a2d1246017c30a81990336185c4138b7301fa17f42db85b50a6e2ac45bd803f075e2ca420484eb0db61eba07ec19f1322067451680c51676209c5b9805904ce1b840a3819915f6017c30a818f0f9e0d443f98703007e14ec59480fd24ae05a418d87a3070903163708147033e26440ce8a2d00460e4c308869b0d2e1a7c3c08b7f16ea09b424e805b0b6e052c3fa8155018e2dec0c980c516d1064e308861509de067c4c8819d145a0e5c1c982b9034e1b74594876f08220af4060803f286a064c18d942301a214220a5c19f13221274011867f0c16185c21288670f72110403a8477081612445bb414780be008c1bf83810676052c19c814716762da434d8b7f0bba067c4c8849d033a28b4011867f0c2a02a429b87bd0a8615244628b7b0636065431c940c8bbb067c4c8819d006628b22e8c26d093a17fa2bec19b033e2544552805f0046099c1368a870adf1a6c2b544d7893a20ac0d441538932016c41f88650881028e0cc819b00be008c3b8856d019a043c0cb85db0ba61e840cf895b0b6226b4370818f0de61bd457b8ae70a86031c17980a2819b017c2b689ad00461dc4370819f0332063c0cd894714ca065c2ea85db0f421bcc37a8aa1152616b42a182f3019a028e60685770aea2ff426b867902a621ec43b8bc502be20fc05181008adb008c3b8805f0332066c0888113032e176c3a98199033a066c4d386f30dea29b453080cd18190a960cc819b00be29c41ab89cb0dc2063c18b86f30dea2ad454a82f3019a2ffc5f982a48ad706640cd8ab9021a2c5a2b2c199033629f40868acc886710cc30a83970e9a067c4c8819d145a194c594803f17821e245df44338c2e0e643a086c88637017c18d8b8088230e5c30a874b0dae1f9499e91b2863706640cd942c8493017c0cc819b16d62bac0878a9680bf008c0cc819b027609245e5805f0cee0c6c2088433280a054c6178c230ee215ac2b24411833e066c00484108acb0e341c98397073230c436a86770ada15942b7819f033618a411b863100d630b428293d68acb19dc36a8c230c5218c42b2456f872e0e4c15c93428adb1c8c14d456b9e2a13dc28f8565985a462c21cc84f27f50c6e011805f0cee182c1c6831b0db64e2221bc35f11161baa219c19f0336001c208c06b0d3e01b218dc3970046017c3b88199033604ec61c82491796308c33b8153185e19d461b839307320e34618831b0822303c283843711f110460cc819b027609245e58023033e0344208806b00da08dc22f86828823001c9eb431b8046017c33b8199033604ec1248bcb02a60c6a1d6c04908590c6e30a860b0a5606640cd813b0046017c3b88c3904922f2c6118c37185e19d446e819f0336117c980807307c60fe411b8ba71866307c39a81eb14490926124843300be0eb430b861100a611941ce86dd06350eb60cc819b027610cc617802300be1dc430a8611075a10e436d841109de0ee22b1c7350e1513f62819192886f13445f544118332066c09d8410875b30dc30a8611073a0e8c61384eb086e0eb4493443980be008c33b876f0c160e343cf805f004619dc12b824888670924011805f0cee0e8436e876f04ae182c1c6879e8637008c33b876f0c160e34a0c83158cee392212bc6330c5109260cc819b0276308c18a8199033604ec610802300be19dc1cc838d0636006c6139409009a2f6412b8249186630841cb819f07322e9c10481e9115e25aa18dc3150332066c09d802300be0c6c208c01b184d0eb62698bea864319bc94c431b8cee182c30b9409089a0134213929707690c560cc819b027630bc6118675062a0d6c0cc819b027630bc0cf8399071a11ac12c84770ad90c560cc819b027630bc61186751842008c02f8677086210dc613831506420c6c1da83f908de30b2190c21b043e1a8460f81ad0caa0ed218dc431184630841da83e307f230b41e08e9510950c560cc819b0276308c33a889d0f620c5410d91e6862b008c02f84310cee185c1cc86c90d410c4e3ae920284c7)))) (q (q (ReplayFast.packedGroup 6 0x43c0cc80a315fd0166052805f00f2043c0cc811115fe2b14051805f014a01e4088819d0332043c4df819f12b600fc1358aff004619fc30a839703361d3c06280cd0152016402d8a5d0d3e2bca066c199033e256c1cb86150e9e031431c819d137e00fc13586110f921ef429d8853118a1e440ca8af715fa1944578854705d1031624e849b15fa19445784079814a017c011867f0c2a0e5c0cf819b025e0334086874f018a051c4d6894700f203ec24e849b154e194454d40fb833e066c4a38a79007e09ac0a480a680f3067c0cd894714f200fc13582f7033229941cb86150e9e18e433f818f072601d40b3807700f205b45468a9f02aa2a9c3d281a90ba2231446384d5058e03ec0f881a1053e0ae454941558c56182c30b8399071a194412f8493174a14a473c4149833e066c4a38a79007e09ac0cc8a650baa0e5c30a874f0c72063c30887c90f7a0f5442988c5032a2a9c3288a9b1726151c1f98603074a16b427a8aa0828f0e5c30a80a5019a1d3c31c805f033e06640cd8393033a044c49f89a714b60bdc135803f028e29cc3288a67177a151c24d8149102a07c40f781a102aa029c3e4853b02020a8415c8a6082ab06cc0cc819b07320e3403a825104be297a0a4c19b033e066449f849b033a269c2a3860b0c2e1ef441a80a707e201d41dd8479092629aa0a3c199033a066c02f80a50226269c0cf893f007e09ac17b80230cfe12740d488c5118e1ef416380a9003207c2062c05f014a04bc1cb8615019a1d3c31c80230cfe031492b8149033e066c4d68947154e051c54d4149872e185405280cd0e9e18e402f80230cfe067c0cc819b033a044c49f89a714e6299c0a3c26d093a06a42a38041118a1ef441a80a900360fca097c199033650c40898a74821b029430a8397019a1d2a062c0a50c2a0e5c0cd80c51552033404f40c5814a017c30a83970332066c0898a750ada027a052c0a50afa031207ec16702de10fc07f40c58332066c0528a71033a26cc0cf8951154a245402f8023072e0e4c1cc810d00ea059c03b8a9102d203f41bf833306622a1c54a869702920c6c2a480c501fe00fc0208a7d155e069c10582b90da61eba062c0230336029448a810d00ea0664538819f12a201dc5488169154a03f41988a9502920c6c02f8333150e1a6c2b585db025e05bc06283570cfe1f6c3f09263066e051c0ca863d0ac903f60cc819b00be008c0528915021a01d4538819f12a201dc54881690bb61e84097816f02ce2a941ab819d136618541cb818f02aa05ac18d80fd106e14e4931853b0d7a03fc37e85430e961bcc55a416b8a920bec2a041698c160e641c6941b029505560cd80a5033e25440ce80331365051e0cd8399071a1af4380888d153104be0cd819f014a25440cc8a71021a017c0b38aa506ae06744d9818f072618443a883170f02065c2ed87a1054a0c6c2a482fb0a7214ec08ac03301fd0436062819b014a2a9402f819914e20d5c0ce89b3033e25440c783930c2204343a883170f02065c2ed87a1054a0c6c17d87b7084a05ea086c19b014a06744d9819f12a200cc062819b014a2a940cc8a7106ae067c4a880230c2a0e5c0c780a70f7a043408a831b0e9603f43f38771152a2e741988384822b066c0cf80a512a2031405387bd154a06645388357033a26cc01186150c160e5c0c7838d0f460bec284838501a2034c06a833306622a6455b8a87152a0b9c2978697050e0af2086c19b033e02944a880c5014e1f1c93187bd154a06645388357033a26cc02f86fd021a0c6c28480d301aa05ac54c8ab70d7a1c8c2ed410d83360294552819914e20d5c48a8023031e03f408a838506660cc45438a950d2e0524387810c822b066c052891500be008c0cc87a1173a176c33b875d021b1c4c31440fd833a066c05289b305de0bcc54c8155152903160cd80a5154a06640cf895100be03f401140a580be03144e5810d028e05a409782f9063615240cc819b06aa2b841a98aef0632067c4b28335004619fc305818f0c2e064c2b5849d022a297434f8b0900b616dc11588c50f7a21a43dd80a5088211d403a840b09222c3a115c19f0332259424e8399071a065431e8dc71599045624e8059045620a408a87bd117e02a40ca803f0c724eec56641938332067c4b2819b0d321a6c584807300b62f420b4c19f0332017c062810d12ca008c0cd87a50ad61a6434d8b0900e6016c5ca4147833e066402f80c5021a2594011819b04ce09b42b78a5c825f066402f80c5021a0cd44e5818f03360e4c30881470bee14f42a185490a8e2c54589831b160e16cc37b85db141604bc38a41478332017c062810d1396051c17782fb05e62bbc18d8ae902ab51040a4c0230c2a0e4c30887e70dea50143c04147833e066402f80c5021a259419a89cb004619fc30a818f0336185c1c288e5160e051c0a48155108216dc2da8ab116261a641d7856b081218e42e8415580be03140868199160e01d40cc805f018a043448e80230c16066c30b838d08f62c3c24983c707922c542ec85db02970c543ce4149831e031419a81470f6e10940cf819900be04344b280230336029402c805b14ba1a7c5584147833e066402f80c5021a2594011819b01fb126424e8ab10d3215aa062c05f0046067c0cc818f0336185c1cc819d15f628b44c88147018a03f40a5831b0f46) (q (ReplayFast.packedGroup 6 0x49fa152c6d327d50a7e02493f6850f01249c7426b8dae48e2133c5e1265d03c613780f084bf18ac95a42498cf64d12115c0b912fd080e112930883e31b4c92041ef8cea105a062c02b0189029e05c80a680b30db402c41a98aaa50320cbc02d0f59065602693da832718d49b2418f86f21e6a0bdc379276d05be31a8e7882db156492b416b873a4e0a0b4c54f2679057e060935082ab171c98341538dbe46ca0a5c6df25d90526915850322f5051e2b084f7098d04be36982b324820c4450e4115855e0a52089c34d0b861e0a087c39f2161043614d8101867a0ae207fc4a1076903f623c8251120903ee05c829681ef16a430285a6819b142c1e140c58c660b940ee40a78db20b7c14b40a58da61bea051c27f0c964ff203cc2370359017e75b846f1d7d017630e8445076a128421540598ed617943ce40558c2a0e5c30b839904124d9420340238332066c02f805d0bb6029402a81130222008c02c85cf14de01e44888315032d01e6305838d0e3e1e7a02cc02300be029402a8111022606640cd805900ba176c1a98a630332066c488860b071a1e743cf8721062901660cc819b00be01742ed8059014a0154088819d0226269c17d8549033e24fc48887a3004619fc30a860b031e185c1c680a3014e297419980790b5e16b45348a6d0d3229cc2e886390c76299c3ce879f075e0c5431883fe80f3063c03c8602814f066c0cf8199127e063c053860309321274534869d14e5029e0cc819b0189028e02c805f014a01540888199033a066c08989a705f6067c49f87a30046063c0518a5d014e03162d7869f14d1029e02f819b0332029402a8113031e01643d18111033e24fc0ce89a705f6028c52e805d0bb6152448880230cfe182c1cb8399071a01e444383370d2e1a6c539826d09ae0434420863914b60cc43ce879f14c21d740d386290c66080a051c33304ce282a02ec05506b202942e9875300b2017c0888199033a066c08989a705f6067c49f87a3004619fc30a818f0c2e01742d785ad14d229b434c869f14e6297413683330ba2282c31c863b11fe299c35e83af0d461bfc1ff8a6b078e29ba02ec02300be029402a8111022601e41ac85d30ea61e1c02c8199033a066c4d382fb0a921e8c0c78393107a180c931815f0d7a1bf437f8a6f00ba06640ce819b134e067c49f86150c1614bc068811480f3066c0cf8199127e126424e8a690d3229ca02ec6df280603da02ac0590f46029402f8023033e06640c7819b135a152417d80550ee2017408785b112b6065c2ed85d300f2010406280a304ce1a6c52e4079814a06640cd805f004601543b8805d021e24640cb85db0ba6067c4ad85b10dc201644d685490f4619fc0c78af100f210c424c805b02a61eec2bb8573081a103c4738bd3194a2bd49dc80730da20ef434b86290792325a03cc0a500be017408781990336008c02a8771032e176c2e985b100b226b417d85490f462bcc03c8699014706640cf895b031e2bf4a19849d0145027e08084db10ee1f7203cc199033e00cc4ad405d80be02944d6819f0336251c01981990336017c01180a514ca17540cf894700b226b417d85490f46063c02e8079154e027c133869b1501027e0cd818f135a067c4a3819914ca175403c8aa7025e051a03cc26d093a051a02ec19b00be008c02a8771014a26b42d6856715421be454980c91819015602c805f014a26b417d85490f46008c0cf818f0336027c2ea810f128e0174553826d093a01545408079028e16bc34f8a9c80f3066c052805f013e043c0cf8947006626b202ac0a500be027c08789ad019a008c02f80a500f2027c087819b0b5e2a742d68aa1033e251c02e8aa7093a09b402c89ad05f6152433f80a702ce03fc3f0842500aa02a2066c19b033e00cc4a340a7833e066c4a3849d04da185430880a70f7a23140d4863b09ea0ebc54d4079833e066c052805f013e043c4a3805d154e127413685d500b226b417d85490f46063c30183d5006603f4053405d8336029402f809f021e175402c89ad0a921e8c011867f031e052c07d8a7900f2180c44383d510ce1a6c54080cd033e066c4a386150c2e099c02e80a9088601041d28a9b0caa102203cc0a500be027c087819b01f629e40cf894709362a6c32a807881f7008c02f80a5021e052c0cf819b128e175402c89ad05f615243d1818f01f605220a5c19b0b5e03320a4c03f04d6051e07e860307aa029a097c19f0336251c07dc499019b1a6454e409f819a066404f8ac5033e256c02c80a500be008c07d89ad0332067c4ad803f04d6066c532891905f6152433f860b072618441c686cb118e1e043ae810d15fa01e43e9862b0f3d043631e81a8813f027c06640fb89321274579869915f9033601183930c221e0433b86dd0edd0316020849b01471b2c301409f814a06640cd8a650b6224640cf895b00b2017c4d685490f46008c33f818f013e028c31c80c509ae2bf2062c60b071a192c0a540a383322464305839707320e343cf879d0cee1b5412b8208813f066448c80a50046182c1c685cf15f21e7c3ce871f062901e630b83990d910166052805f004619fc30a8397033e06640c7819b033a01e408785b10222256c4df8aff00b2028c92b874f013e2bc431c80c515fa50cc2a387a50352231447287bb05de174c1758248814701e402f80a50222) (ReplayFast.packedGroup 6 0x259c00f897492ef007c4b449758cce25ce8cd881d12d2092c4ee4971817a3c0a4b4c0bd1de1259e00f886492bf104c4af894292cb0acc51449618566476c0d8495f8cc6007c178919b10ba472c799495b84964c2a2fad3df1e75104e00f8927003e104c456441f8bea0182209c9430826007c33189570c3647b408580d10016000c1d28f190aea1c444f28adb09ee0eac36980610c52120c2428423083e061c9e18b0892af002c4a54955899a4a9a209c01f115a198c00f894300063c3421a841292a700446a54951800607dc0ed8285035d253e3a0894d8362044e08986fa929719ec8fb4949874a4be24a3d1b503ee06bc9c681ac928b4f2c98d4943803e030449fc01519e524f600d8e068bbb19ec2ee48618cf62182457c167115d24ce05c80bd1f111d663328758926315d418e8758925f222c8cc4929817202f4769492781723b52491c0bd1f1d247605c891c924302f47c5491d817a3e0248cc0c11fc5245627b89e49227007c7984911803e3c1a482c2510101240e00d8dbc91ff006c6fc45f782ce11dc2fb48f78cd645f2477c01519dd1a1e8c186868c77198c5a8445b88b618ea475c66d113923a62698f3489c7186496384e3097d122624484810c31239e292848900c12396336847723792376336861a91a3167421648cd8aea47aa463c0bd2049231640681bc910f000c0038886918302043e293fa8bef09442fb48bf8966036a457c477115d209623b8824916302f477a48af849e17de33188ae8bbb17742c885850bed22be8b98b50915b02f477644138ae6104a452d1ed11b1177621785dd0859221e9d08485032a221a451c01517512236217888d0855224e396837326b9223620e934d0ffe064a28ac51507bd221e9bd842e910b4e84242934d07e2064a440c0b91db520fe333883e90ff03047b6487b81823d7a415c0c1105521e626884b8907f10d441f48778a0a243a439c3030e9d1cee05c873a90d302e47e5486788e227bc4214865817a3bda429c0111ae5211e282888290830f9433f483f8ae6230441ec4cd24cd20de427867e8f9300843e4483580363772419c01f1e1920ae05c8fa090530894600482781723ef2411c5f10311205600c87fc902300746de47e380321f8a3fec01d1b7d07b601081ec8fef133c26687188feb13349cc47f3817236d23f7c67f24024e623f3c66926551f8e00b8f088fc3006c00b8f2e8fbb1f7400d80171db51f766e9801f1b691f6e3ed801b002e3d3a3edce2d003e37323e7cdf1002e3c1a3e4c01b003e36e23dec4cf0f791f1e26893988f7b133479d47bb8e3a401a3dcc01f1e751ede10481aa8c8b1adc0f48db30c891ebe00a801f19e51eb623c824f224d1e9635b940e8f47167421747a1803a3d223cdcf11003e41ca3c8c4df097d1e2e127847913991d76334822110f11cee05e8f868e4b199430d471f8cc619bc8794699909e47b422186988e3b004c68e471981723b9a38ac61b109e391a389c01519e91c462ba866523d51c2e0ec81dd05fe082a383d30320fd1c0e00e8f508def004c36546f5803a3d7a379c4d11ae51bc600e801319e11bae0088ed48d97007467946bd802234da35cc3e910711a7600980210d391a96009869d803a33b234dc2dd0e591a6628283c488e7141423946978a0a481c9cc469586ea0622347c56125511a2e28288ee8d07134447c467f8a0a0f0a162c2c525163a12276c54b09d9194e302860d0a591946035806f0b920cba31dc4610c31180e2f1878c8c0339840088cd68bff13dc0c945fd87c613dc0b745fb8a420f7a2fbc04907fe186423e842a8beb10bc21585e10b76168a2eec48307fd176e035907700e11766184874e8bab19b495944f187ca13c22e9c33d02a5174644f86ea8b9f152c27a45b78cca10da2dac2dd03ad16ce16f81508b63007c7304125824a01c22d7c66f11390ffe22483fe8b534cfc03745a786ce0da4353457d8c1e4ea49cf457b8eca0d0c3c0456f8cda19bc74d456d885e50049a342d180560b4445281da8ad70da40ee45678c0a181c27a45658c1e184c27a45499d761cd475b45478602494a1a5c06d069601ba29ec4c30a7a131a2a0c6630c3514f62dc84f48a772e840088bd48a7309140eb453786ee1e72284c5bd0ef913ce30485a489e30f9c66d44eb818213aa20cc573083113ae16e829689b70c343a744d785b603ea26ac2dd017a0a5a24dc0c1052d126618e9188892f0c440a5447b8b72170421643d5857603ea1dec3d5077a3b1a1eac4cd07a911d628984c288e71584902446d878a110e23589cf085d11062cb824925fa10ba21fc87d096d10ce2b08206882f13cc30684f088231414a0a440f8ae219c48f543ff88a618621f9c8d10dd10fc63ff842e87ab134c73142c580420b121e3c0490b2e09240b884532691050e0a1821b00e10ef626684cf1cd10e16125846c870319b4475437f8cc64a3a1b0c66b0e0d0d76334929286b318c49d543578cc63a5a1aac67310450d4e333847286a3011c5f7422f80925092057c22f015d0cee1ce937e866f0e749be433587ea49aa198c57b08550c6e33188a2862f199c99843158cce125a0abc66702ad0be63338a1a84cb0d7413240ff893e03fa17bc2ff27810bce22693ee85df18ac43942eb8c562042174c6792811081e36f8c54840b081c1ca8204858f0ff49fa42bd8176))) (q (ReplayFast.packedGroup 6 0x29be0d781b103ea492212ac2e304aa07724e5c4a9139529761f1867e93bb197c4e5c27f0d8d12de28184b6928f198438c4929803e2632481c503238121de2ba887691df18bc4a342578d9a095a388c0bd003e24a4388801f139623bc28289dd12063da452ac6750755277600f87111e663cfc33883aa8e23007c05e871112533c0c4b48673014622c449487198a0a277447c471192ee272c38887190cde277644a91a1075219fa481c67313711c6638889771396007c38c8f3e8e23272c4bb801f0fde4e641f391ed0e22186c3398cfc8e23272c4bb869708d6007c79f87111e72242448149cb803e02e476c895f0ce615d418e9293233525de00f88ef814623ba4b3c96722c219d488349678ce619c487d43ab8ae60eac8f549558a0611bc28648b588de22d2460c57522c11c662ba8718883f140c20f471987521a3220fc9e50ce22262051c4b301450ef63c4875487570eac8e440f78042249a051c71901ee18c431a83bd12ee007c318861d032a3ce479e841f1e66006c0108dbd1e0e242422a80a2883f19b452e43bd803e19bc1de81950036008420f88c112aa13348fd88f90ac2141c0b88dca92ab2554178889b1e2d25566dd8f0511d63ca2460cf2705e23c4a20fcf2105e23c321dec6750c36473452a801f017a3bbc44d8f0081ef007c1de841f01ee1c640ca800b1e723ccc4a586791e7e18a433585750db2467479e4887803e3cca20fc3bd000629a21dec97701ef1c644b3801f0cde255405e800b139618a436c86d305221b7407b8887083e11ac1de824f02ce23021dece6b077a4a9a07bc3a5082e03dc53749cb92aa02f41d2801b004200544ee86790cee03dc6e18f0d012e0a24159841714dd25560ca801f017a002c77e8ef70cde19e431486d312a9259e00186751cb219d405e87190016272c31486d3003e25564aa89669397007c33a80bd032a3bf433b89cb1e0529be7b28f69099a29c24aac9551dfd04960b88455046e049404b499f84fa02ca3fbc5eb0f2d161e33c85868fbb15cc43a886315551c665378719017229e43ee801f1db11f7633780b9133a18d444e87b1133e1f7426787f71342092c53a47dd874a47ac2b081710fb929e65378719133a007c05c800b131a25d433c894b110e18a44af8e550db215d418e824f0bea29de3c4835494e722649f948eb8566025a38cc01f14de2634494866d0ae629cc31a91fb13421c6412588eb0f6229d659b877112bd29ce0018a69125129c62ba831d16f5248e05c892294df065400f8a6d81723b921bcc3790f3d226e337889a937b19ac4de4a6b8cde4a9a4a4c66b129129a63368e5894cf086c3504a658cde4442531c66f221929860078d8894bf19bc7994a5d8ae6467252dc57102ea229425d4a5781ea037a051c23700f2028c3504a558ae610641d591ea945b19ac85c4a298cd6359a50ec66f0cd6446a08cc1670231286e3359112941719b43359176941319cc33a917693df15cc84f84188b0f11f4241861908a2161c21649cb800615c44e549dd832a33da4e7c09b139b086c0db49cba4362fb24dfc24b242d26ce0058338935b15cc86e4195804206524d2c5eb0f3925fe05c897e92e715d44b2c31d11e1107e0018007083d224e1ee83f100c110fe4498726832b007c0ca43a7a53a141c21f4195874e06543188635124e3c5c3318f051e0e226e44a918d12e517d605c8ee8874f007c1d381950c6218d430e8943113625944d286630bea4a9c79e45f58cc622548c684cd1e7a0b240de81df0be926964c689659286198c1d381950c3a18d431882f111373cac78d89a10a0e198c9fd919b239a47b444d91cb254e12ec2668561000e3c84794842d086225924d0c0b91dad2666331899890cb02f405c8f92874f007c1d388ac882702f478043a79286065431a86630c3a001c209919b23c2225444d8871231a24a44b483a70a0e4a9c25d84cd0ac210b4218886512e7092c94e486592ca3ca21d3c1950c6a18c433183a68827250c0ca86350c62198c259800323c221c449483a70a0e12ec432896901b615c44b843a792e63caa0cac413032a0e9c93849578a0e26e24a4d1e111ae05d2442c0b91f31065600f83a71e0e198c1d381951342042c4a18949124e255c8cd84d91e324f0c18e8575023106564a183a7129226842428007032a2214330867b0006018427b89b91e31268645683a7803e0e9a4b0c5c11263171495f43a79286104c4a489a1074e002c4a58f1b0cc63cb418e893112c23ca2389c67b085d0e9e00f89510e260e94259810b12a22694235800306fe09140ee81d9050a077c0d8835704360e9c26549a7849e0afa4d2c003000e0f749cf860f0c12185c253888d085219ec2d149a1803e02f44d049a38c1e182425385a30851267600f89289293250c4ce8948933f007c4ba499d803e267405e899f13430054672499f886a199c41f91cb10b2329c4b2801519f1267600f801519e1266635b91a2931f1b344c749318cd21334498498d81723b624afc0b91dd5104e4af8413131a250a4c8c67b2119263e3a086fa87e3065424283f12741263600f866323c2227c4c680bd12d2092c91881df035e4f7c14e930f1dfd263600f866312ae186c8f6919b11360bc479f93b50f7a0eac4b2498782b24afa4bfc0bd1f09248605c892092eb02e476f49678db23c024afc41312be) (q (ReplayFast.packedGroup 6 0xae41c28bf317f3093c12881ca97e7067c0ce89fd12fa00fc5904bcb8c2a185c0878bca97b711e45ec8c8a8baf19bc2eb4849833e066c003806c82f3067c0cc884902f12e665cc8bda97b311bc23b8be09147228c5ec4bef8c1618442d2835097d720bc1cc8393047608e422f8bd9988e00745fb4bd380222ff25e5c62f080d2eb623c83c4870b2ebc1c28bac841f067c0cc820e974f2b9c3188c0492f7007c00d8bc486a3008c30a860b03320e4c30b838d06a125769e78bb907ce3242417c015003e2e8a1a8c32d017a0d42107c20f105e25ec03e895c905f067c0cc882e973b182c0cf81990c2e009c2458090973730441218bd68523185430581990726185c308838d0dba1b7c2cf802305220d4419648a38042228a5ccc013174120061218bdd049611bc4004b97a3da473400192a0972b1b6414b4b9384ee08225c8c16b02da0fe42ec81ae971f0db41964b8d8da63e725c4c3f904112e0e2e084ee9703230c57d4b7f83ea0aac0d74b7d835e06c40f9928496f717a42974b7782d61d325bac61f03920a5a5b9c63317f12dbe5a881dd06ea0e6a052c2b301492b3636f80c106d62b325b5cb4b24a52da60d792790361174e16e85d309d52d9e2f282068b6b18cc2da4b65840e2bd42a585e90a652d8e31982dd16a11dfe3bf87850b02170c57a4b618a6614f25aac6df01822d5427581a905664d7c0af4b558e9a4cd42aa84c296a3076c13881dc969f00bc20148178f3e205c2f58206969b0c1c24d4b4b8aa2155c2614b498db246145748b438a9e1762587c02b161d2cf613e80b49677152c2e186189673011c02485a4966f0dbc1b48389070e0ae4369829a830f0dc4077818696530d243c04b1d864a4d0a460c229207a23048ab42298452458c2bb903e845315cc2b8904682c30e8411440b1895605841c880b082c301940b045cb8b961e12557c6d305662aba39bc2770e6d2c6e2e284ee96330d1c9b94b178da618840058005275d2c561298c4e8d0f1a1c10a4b1385ca00ac0ed4b118da60a62587c4d705b6187c0ed4b0b87f61972584cb09161615cc2ba913c961745142bb9132961340ec819857120612c1e5839015201a15c48054b07a47615dc2ba908895ff0b5416d818895fb50742494afb805603a257cc6df0182131c2e78af495ef0b540ea49ad935a439480e857721a926b64d685750ae2406a4d6c9ad20412bd636f9328953711ec54d441d8b7610742d24af385560b3c24d4af1856606aa577c6d90a5218c416f873095ab4c6429182df014e2afea0980ec85a30b2c05c802b05a22b5455f4aeb888a1592574c6d905ba18cc39847a781721e9a573c1532842052a571c85b15c322cc4fd4adb95b642f486184d11e392b6e56d92f51e452b6e26984cf21c12b66235883095af0a9c2d14ad5859a0c1c0744ad38a6214bc2a683dc95a302f409b8acd86e20a6a411c08f1046024a24dc6df09352b1625886c8957f187c07d4abd8db21b743cc4abb8b8a0cba0b0c5c902c12ae601582db03a92ade1c8832e956b062404a4ab180061b4c1598297155f489c14c4aab8da2000c54b84c295531b4426241cd8e821b343198027039a070c39482eb06ee09d412e4aa783ee06ba078c1f70c5e4d9c07881d6954b01b42528083257d2a8e08480e895431a8454fc34d0fe12a7630f861d085a131426385c11537152c2b647d18b72152c3e84a97952e047254cd401014210ba3ffc7ff08961f542174a9787721ffc2624a95889e0ed2549c251215923a626688e89523006c00a801f19550236046814089c71b6c27149a38942268a2c3c04f0b0d1eb633787ac94c719b45314861874221824a5c3a112952546317895087e301341f844418cf611021e3c6db078d095631982548b9b19cc2e64a098cd22822473c02911cd2a363398b3689d71b5c27542f38cf20bca468c04f11a11e8e02787a2845700ac115473d874200a439e4a87849619bc0914a6d873e474a52ac6691b11281612791f8938f19ec1d0939c93230e844c8499d84ee0d3411f4977895a4b8a494c00511dd224e02684850052224a17ac3a105e903de2428a048147028c07b899c8fe702e47cf471196a2271c1e040f7803e03da1d4c0b91fad03de52a801f0fe624a4334897700161c4407b867b273a028c1d485f481ef007c05189a1014603dc53e898c8fe7007c3f98a559252028c52a8974824b001c09247f3803e03dc051800714da006c09287f29253028c49440f7803e028c07b4a8181723ee2458c0b91db91c6633689548d530f940a440a3803e028c35488b10e3219bc4b44a6b8cc63d8a468c67b11a11e8e33d87a2928f02f482246a994d6251c3544a6b803e1c44354867b0cc2028c1d58f508d531aa42678a6b002a1c64420c66f19d51aa63548a6b273247b49fd46a994d64e6443691a11082007c38886a91e6e002c31791f68d5329ac9cc91ed15024fec00f8a6b273221b48c686970e323cf478d86a925392a0600f939910da468442091ed0e22002c53c93fb1e6d29ae38880a3001600845408a6b099e13347858f311eb21efc2d7866f0f624f7c0e4812e94d7002c3888a81273a028c00f8f5b14d63cc2540ca8101462cd2540c01f0042028c7858f3114fb19bc178463f849606ec31f86b094f318ac84643a98c36213c28183c3075223e253ac1f7272529c6833867920c1) (ReplayFast.packedGroup 6 0x219c5da80f517f9074e10385610dbe015410d861d03a62f2c0a983b5062210c43d48be3109a2f7a3d4c60b0c2e12340cc8bdb13922db40698b0c86fb185430880550456182c299815f040e185c24681c709ea1b7c06083a30436067c0cc800d026a1ea430e837d17960ed4218853b17b62004417850b161a266c03b8b52905f2e6c6094801993e090c63a47a987320e343b6c25d03b104d636f80c10746015414881a716ea052c09a8628838f1b7c06083a300aa0a449ef82b316222dd424d8629038e04d4006409d813a257463d4701806a258a31ec2111935123e0fb862f03ad0e165d2801117d1084630a860b0c2e0eec1f4848d080e083a07ecbbf0022302a061c011176902764ae8c8707d22ec202ac09d00aa086c10880c30cde0e12061c0010422001c0cc819d018603ac07e84f718ca316c63188430c7a2752061c19f0332182c30b848b07320e3412c809504222f6c1c280c3049e067c0cc819d042a27f44be8add103646841e083c5008203545d240c387320e3412c819b033a123c0618bfa870b0e641c682590c16185c245819b033a31b46358bf508e218f4061ca8f018627f207ec199033a03a407582bb09ee0d4407e8c6a86a348a4120d18f252108460cf81990c16185c2458399071a096404a853a83972fec0088bb2826b04d43b68178813b0154148860b072e067c1c9861707320e34245825927ba0d4411b821118da072c5ef8bd117b209444be809d175d08461488351046e182c30b805509164f741cc838d04b2086c10882410cea0e641c68259033e066c5ec838517ba2f0c1258a8f00b625f21c2c399071a09640cf819b033a18f410a8a8f13fa25f440d805b231a2f3c50b81ba8423182c30b848b04210d46305861700aa122c9ee8399071a096410d819f03360e4c11f806d08620d441cc838d04b2182c30b848b072e067c1c9819d18da072c6358bdf0cda2f64128904913fa25f40208bae86a3182c30b848b04220906121880117c108460cd819d191631945f1847904a22a3c4fe80c317f905e630583930c220e340bc419797ea00445d7408f97a62ed202ac39f0c160e4c3088399071a023c1088045009608fc12086df00aa18a433b8179865a16940114055848201540bc808f000e0844025819f03320e641c68259012a0e4c022823f032e0e7c30e83d3174e081c3b2832c851f2fd400b8bd08483086c02a8179011e001c108804b033e06641cc838d04b202541c98045047e065c235839f0c2a182c1cb86110b42008c19686dd0cee18a4316863107920b9c3b8829709de0a7408e824118da31d46088c6f184619b48cf42418c1618442d08023062219bc10b881b104220648c691cd111609041478c650f52106a147c24b253a20bc6444241872e0e4c1cc838d183630ac9868c18832f0e7c3058199072618441c6819d032e03ac07485a107a6008c14787d30659084602a853a811f01540bc8399071a09640cf8199011e14ea0bcc0290a7501561cc838d04b20e7c148821b0c2a182c1c986170c2201d424882410c621b64108805506a2008c0bc83110656212415d83850c5219dc3b4823f25f61ca438083dd023a000c7ce84ee8e030e5c1cc8b8927be2e421c2c29100ea1854308800700a20a5c03182b309de0ee44178c2718fe15cc64143518c1618442d088fd070a054202ac6d90c620e7c14886150c2e147c1ec8061040e0004380862900aa10243b393df17221c9a108c2410db218c4305861700ea12441488199033618441c6879d0422030428f83d900c21cc439382070002169409b8283035e195c02a4211871a182c3ce82910c2e01d424882410c6218f41cc825904360e5c0cc819b072618442cf802302f20d44188832d017a04e400083dd11460aec14181af171225ec1088c6d18de15c463b497b903646348f1897b18bd228e305861700ea1244120863107ba0a4436c82970e520acc5c8880b905e2fdc0088bb08e9b1f4c11f4701873e0e4c1cc87d307f24bec11f42418c16185c03a8491073e0e6438082410d924b8c31686930c521854305819903360e4c308838d0dbe1b74297859f00c2008c000800302720cb2380c63d0c16185c03a849107320e3412c821b033206740168197017203a415d838501d613dc38083110e9a05e4424832b1016478c6328c670ae231a2405c8091016207446b821118ea05d463b48498c7a1ea40df8809103a08446368c6f0ae6308a3d4cc6518ce15cc610474d8c1618442d0832b0b3d1c06305861100464d0c2cf4385857618f4148821b034e0e143378215103620848c691cd0506478c0118c650ac24d52120c38d0c161e7c31e861700ea12441cc82590522086c30a8397033e06640cd819d05ce09044fe897d151e2b745ad8b4501a6304c5cd8c1b0862016c380878917922d6460e884913061d2a31ec39707260e641c68bf8870b182c30b807509220e641c68259072e0e4c6368baf039611dc1288bf28523182c1cb819f0332066c1c9861707320e340ce823b04722fac42488a3073a4c040368001008e01145f782910cee18a41be8bcb04020e141fc83cd0c620f2407586c90f3e2e645fc8615072e1d341208bf316ae2c845ac863d177109061cb838d05ce067c0cc84770f52327c1208b46870b19dc1ce862917960df43b88b990c16185c2468bdb07320e5c1008393071a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28262b58614905f00bc31a81d9175606bc0d6836f105d27fe41882e90a76016a4fec4dd091927d630e927493ab47d43d5829e87970f2c25084069393113c19849bf88de26fa4e0c3b324551f5627287d48edb1f44a008521005a121424184c108f61db24ddc4a1091926be2928060932f3c140f48f10932b078c67449939f5a3ecc2818fb09313007479e4187830e062a2c2c585085923a647490ef09a23cba3dec7bd21e9260e41087ed022d25f61838b028bf318d40c994070bc6123229fd29d02ce17e2244c5e30b721374244848d0a7614fa132c0eb01e6155c132497b95aa148c13c8133040d17ee01685fa92c7179c2f68206883719ac23b8ae308351abe35b86af112925763c4831d04960d524a2c31d06a924a624f891787f60ed2301c4c30c06131a485c6d109ca2122477c3b508b2182a295c54b0a5522e62b891bc914728245008a0b0cce444a446c67b1125212642484c280130024557486780122ac2426c009162d21260048a96905f00244a2480b80122df2403c009167520060048a9a8fff002454c456d801215b23eac00915551f460048a9c8f5700243e847a980122da23c7c0090ffd1db60048afc8e9b00245b74711801224a2380c00914dd116e004845a8d93002447745878012161a35dc0091119138e00484e28913002424445dd80121772220c00908810ffe00483fe8d6b0024a05422f801208ba31ec0092491186600493a68c2f00249d843b780120eda30ac00924f10cee004833a866f002419b433580120cd2198c00906611846004931a8c17002493b45a180124bda2b7c009258d158e00487d48a77002440340a18012028225ac00913e912360048618873700241cd440d87ea11141da4399889a0004001883125360ed21cbc44d07710e4e33885710dc50e363c7924525390a8e0a886dd06560aec521876e84f30b7c151406780ce09e21c2c23104fe06b218dc9c3103a11e4127866f281e085435a8a6685230134179428f81d60996180810884af0e7412b42438c663012120c677273908ae3169236842318c439341cf87920ed20cfc6750835066e28f9322811f198c531408b88de26ea004c08b039e202c0cd819f0f9600241c98611011e117c35d420f88ee27fa0e9c4c90fdd073e0e7800f002e2e8a0e7cbc500222e7a047c19f0336023a0e3c67126a50676196814a8013066c0cf87cb001106663318710832f199c45c417988ee04d63368a0e801300240d841298442294207ec85b10c646343d89291243a031e15d831102a5030e33a8894813b090490e408f801201ca045c08b174600745d4408b802600445f8405b889a0ed202ac62f240500fe8e2807e80470fe408e40098046015400482910c16185c1cc838d091600fc12e805b03ee16d202dc399071a182c30b8023091600fc12e821b0c2a101c02d820f011e02741da843104862ed431e8c8a80b7185414886170046101c305848b007e067c0cd8be317422f942b78be101162f641f48237143e2654556805b1785023e1cc838d0c16185c011848b007e09745d78c6b042231c2045c61707321b2430a84070c16122c5f18ba117ca2f9c5f083e9170d00fe02a80090c66067c0cc83930732009c048808b009601140bc8339047d008e02a802f073e002431982910436067c0cd839307320e3436c82dd0d4e076c12281a703ee18a426a8297052a19840bc800713660c4411f825d27ba01b42358431004631b464d8c9d0d6e1a1a011c917032d002602a80c3004e0024011810702f1008e00483a300aa030c013821b0c2a182c0cf81990726185c1cc86db0456030407e91a70a6608fc10387d30cee15840e3848b179614f404a83b5039e10c40a98311051e213404740098186031c30581990336184400485a1009604a2004c0550186031c36e802300120e7c31a87630c51002606180c700aa08ac36e87510c2a182c0cf81990726185c3088399173a0024022823f0fa619dc245862f17961dc404a869f09de073c0e283b5011e027430586150a5e00fc5d78bb3174a2ee45d8867503a6505201fc19f0332066c0ce8989026a0c6c1c2803f146a27044d78a39146e12d41324385932a10344cb431b965a10345994135833e06745958a31007e264a07ec02707260e641cf8635234e1d32063c60b0332066c30881790b3e02f402581388187015430a860b0c2e08ac06380c30a5e12440c940c380aa031c31a802f07320e343b686df018201540638635005e0e7c148860b072e0e4c30b8399071a07dc0068629026a081c262849109ee4d349cf83e309ca030c5fe91cf1816300c60380fd0ac6206a061c0c3070a14ec0088677175e2efc5dc8bbd177611dc127873506350e1629d8011175e2efc5e0847706fb093c13141cb88ee093c48540fd8cea086c3d58217048a0c440ec81a70295031e02a822b070a015411580fd0c2a182c2998617091a066c0e581d306fa2ed45d08bb7174611c44e48ab3018e323a1bec1d300221c045ea41d38a0a142c65141cb97662f8464a8bfb191a03d428389c881fb072c30a80550456182c29982070ac2074c1be850b01f90df602a822b17ae304c60884712431074e30a80550456182c29982070ac2074c5eb8c13182219d443341d386fa185430880550456182c299815f040e185c24681c709ea158436f83a303a618a4330853b1392) (ReplayFast.packedGroup 6 0x10ec2654bd787c60d5a5eac66325852f4e36b84c69307173418e8982946b155451a4bd1895e0ed25e7c50b01ea0fa49a580cc979700bc31a81d8964306b45908ab8941f0b6c5a88a0f07352f262c9829e978b00ac364447d8b32013c89f84290c46120c23e84c5098e03642a585c509192f0e625918f1539008e31683f90cb215540114bc1866a0ee2494c3f912510c6e23c867900b611341f1831b1bd11d4e3a986b28d2b024434a8092977f001c4854bbd849e175c75a863a958b07840f58f2489a7134c7738fd1099e3fca269cac51dc2134c7e64ac589a2133476d428185022b125ddc0191b6d1c5e38b876105352656698907303d2413a474ccf5132a339a3dec8e90f7a445a5dcc765270d2ede05e8008976b02ec01586df05b62e7414b4bb38c12184c2964bb18ac60ed25d7c67b084d2ea6240802907ea0f6a5d3c46f109e473429a8a0d886228325d2c44509192abe33d90df152a47d42508aae9747054c02c872a97431d0430e82ef0cbe09fc1004b9f84a20dfa5cec84d02a52e6e65a801719d52aa62728aa885230a4402686b508fe20c25ccc663266d2e46396872906da2692426cb5103ba4f2c4264441809a11025c4c4c7098a2e1e28c8b7d89c212325bdcdfb23312dd6036941700dd2dce16e81508a87187c37d409f8a86027a4d7c631135d2dbe25084af01212db608e82ef09521ad253cc6d514f218a4318840696d7150423c89aa96af007467549618c1e25825a6c47f085524a61ef83dd12522b7259cc3df16f60f7255ec4a90c15295633f83e324964e6245cc6711171185e05c8616949b00940c849438876415a46dc29705320c4415d809c8fb3059c4f080e10fb2236a420c84114aa356a420c6750cce358212ac633004e09545a8839a8f5f009c12a435388e2093c1a9419988f20662061c0c3003e005452683a515222d344208b5719fa250c677819302de18d4017940708d61b2420485530ab2057c05287af19f2028c266929b24f60124678494392862ce43d780c3003e00545268b4d10822dfc0048cf9099a39f467d82dd15d21b6414b829b027a0abc1b68abd0b692ce64a1801f002a2d5c0618a4d074a2a445a68841074600240af82070dbe14f42b385550b72154c59c898b001a33d4015941519c6142c67d8b6985ba2dca5abcb571287028c4a14b57969a0e945488a4d16fe496464981738c7a0e6c0f981ac8187005400f8ceb002a007c0618ce309ee2d345b48b6b073e18d45ab81730f5d2d5e00f801516ad2dae00f8015169a00bc1d28a910c3a18945b587af01460034024804719e229a46724b6b8c4a007c00a93fb0f8a0e9454887c119ca030400691a700923324678824f08ee31e25b4c01f002a13dc677801f002a29345a68841282a33d49b386c90436009c46a8cc880e701cc0db926896b710140598b5989561a82061c4f7002a007c06187af16af2104051801f002a293462c800919f1030e00f8015149a2d3401586c919ea13dc1d28a91074602ec290800d19de01241f283c319e233ac8d080c296a703040044b4d802a007c675801f002a33a453e8a4c968f0e6c31e8b4583fa06b2595c04702812a465488b2b19da003c6df4b2b802e004465b4b2785ce2af60f9839a8f330e2c16a820887db1ebc0e2cd6d00223d1209ec13d07da07140d643ed827a0ddc55e8b7f07da1e744d287990c0e1a6c9b3923d0e9d0fb61f68377164e04f45954b3b99b600447324b3380362cb665480111b490fb61bb8b7f157a04f41f682af07362cae13881ac87db0a5414c81c107d904f61bb8b7f04de0e6c30c863d027a184455e829503824da2593c32507362dfc12c4b218556184242ac47110aa0ee24eac06125762752522c66d26a908ee3368a44847309bc11d890904712c5e02692aa961b18c428f84c715fb130c03094070bc616e49d6848c8ab7188c31880610e6217bc1b693d08aaf1b5c28f853c88cb156c2ab86130c1a047423245dd8092177224fc5e3093e1232571c5590e952b762f4860a95ab0fe4316851f0dae0f7c1ec8003004612242634acb8e22310a561c04908812ace1b381b1035e0bfc30a4ab19e7200446b045278a4e120c1ed4aaf8cf61ad41d7859108592ab68d08a5c95573024246454796d6155c2a38b4c9027166422784450896013c26e848d02720d062f685f1102504e60a0813906824dd2326c64d23bd28be2eb8479145d11560b889090bc6115402d80ff0772154c153848c944b1cd45124a9d849621121dbc63517550dd69a6816f093e0eda170d39b05c20dd457d40d98272036409f4a9b8ce2448a54cc02d07b923de33188f68dd337ec3744a978b2e1312547c29f089e11ac5064801840e200457a4a6f817225ec9178ad494cf0b6c353442584fe0bfc1cd40a9884a02a22c2c67b0b09298e194876f06e60a6a528c00100e1290e1c3839104b928e62f18490946f17942cf400980122e3232ac27f0caa4daa51ac3fd0239275e2f3818a83f307e417349b58212123418085e901e503661b5818c80cf12ac03340d5936a03544f180d913ad035606980d5164d26d656589b501ae2b0a518ca35146244041138e12946b420c6fa822520bd28c6110821f1c69285e36b851b098d283e0ee8375279603a446180f2909b0cf41b4839a8c2f18bc01582db0da6185c4268628941706c40d7829316ea)) (q (ReplayFast.packedGroup 6 0x3a6a09bc0b902fa012c0a7813705260d1c9e240dd82f603722fcc635098617e42634ec7901e1ec464d47d1809e16643e84ebb8ce6085275bccb5002236f20f1cd0700263e6a0f0c1e103c526560088f4c83c326540f081eb217d30866108e5c9d6b030c68380111db53a6e339857513513a5e00b8019001e339a74acfab1a0e07a47e74e9385360cf414b48ff804223fa113c2270442385a204c6070bc210241ec4e7980223daa60fc58b183d39262288447091936be0078dae9b53334c0078da89c8f00446ca470d85924a74962870c9be7005c7a647fd9b7a007c70847e38fc61ff46f94dfb80424b920f0c1e113292d165a2839a9be319a411091f303492a76125919115390c0e0f981f507350a46026844d17b60ba41dc82a7052213ba0b4c16906062b8c1ef45fd944a17f451d41b788b206da6f4c11d17060ed252ac84b10de29526f2c0c10881371e23d85530919069611081a49b671e243574a2787ca27021f9c4cd07e6289a6d3c55502bd17e601785f89b4b0a6414d8ae705fa0e1c15c4cd78b1615fc4fe815e995300a49604ca58042388a02cc05915d1328e00e8dc093c30c2415c48a5944e22944f04ca18cde386a64fc2ad045d327633986711c292c76060877f06922c7264dd21d247e4a424dcc5031371326657a80bf02962c6409f49d988f227644544c97804e213264ac4590761324614e930c983b307414b4c4d8d3e267251bc30702110c1617f83050935080617f82008a5b153429649d587163132384c3a1224116fe23b824f242d108e39a8708845f2c749a082cb0735063e0c78137028216fc51b41cf8006001c22791f5152a08bc3e681cf275a0fd4242848312621232117c003045e187421189d4991b500421684510919322e0088cb098d331a47854c89802e37e2643c00723ea2a5486f8c8388f6154c63fc487091931de63b8f0498f7005c6fe4c77802e37ba63ac01f1e2d26be33c8c0487bb000c28a800707ba26bc19a848d054e10a2639c31d15c128f633d8a3c98e30fdc28783de98df07a46254c6d863a225a635c0111a6931a600b8df498cf310c5814c65a3ca4b62631c0111a81317e0088d16949f076c0ee81df048a293a3ecc5070fb1317618e85cd18ba1d5a62dd2a7128d313e1c8938a989b09f4411451587ee145243fc01d10fd311e00e8f7298870c2c9e646af8cc61aba1b0c73506c1293e1bf8a4f06ad30ee521870a987300747b345cb8712082a1a7c34f0b9530de22788d0986b00747ab4c33802e380a618c0111ad130be2c4848c985b00748364bbd84422ef2615c47717792f661128bd8984f15cc43c4c2381723eda610c01119a5302e00e8f4c939700747a746598cbe272c32c49dd93ba1962549ca9318163a4a549c24f1525307e2bf848c83cb1cd40f289e0983b213414d42d38ef607fc0fe839a825716fc095420184e20704100425584a60b4c12a4c1b81be488c0df49ed85ca27b22fcc5b9275a17e25d5c1f71755306614c8ab317292fa607f92ba8edb02ec3b646878cd21a1a3d5c7ab09352abe0248aae88fb02fc23e47178cda2fa2387c70f0e2d2c9e17f8b268a8f1b7c2a346cf8ce21b3a5a4c2dd16912a960008aa4982f19c493d4929925206c22adc0b90ab50ef633583bc8f330e243cc4a638dba298a409c0bf102517e601785f88d3718cc34d4ad1864e2b425aacb7f16a91e2e337878a926f0c1449b4527805a149a454c66f11512a5e36d8a9692f702e44bd4b158c5e31322f1c027162910762f1841c89ab1b6426a4bb986862ee224fc5bb093d15ee2de857a84f302e413c43798be60de2473c63111cd256e337895a839b18ac0ed81cd03ad305639685eb0e51304e05b80ea8cab4c0422f823700f2025c32a922d1251304611e827725bd2ffe257899e96df16bc3d885d696db4d3c5e54929a7460ee23d5c02502be48bc55f43ef800609ce316892881230ed43158b6d05de1d0430489dc807b000c0038099012200f45ff822283772ecc3d540dd8e621ca43298bb30bda153c246403d8006001c5b783ee807721b49308505234219fc01d80dd02ca0f1423c918b241e463401e83e308d6003c0098011014630440dd8e61152a36920ddc3b50006001c04c8091048a09cc25581bb016a2a547908f0d12a23d82608cc111e3a30340dd4c1180063d1c3648f08981f004c6af4b5984420c82258c4b116b130361258f2e9817092c74c4aa3954614ca604c4cf1cf9301e1128320980734fc0088f1684b30e4412c4c019afe1adc6be4bff89560ed24c9c99317fe434c28290e297ff141c28590ca97fb115c1da4bfb84ca130a5fcc013003a33ea5fbc01d1ee12b162b78f14932f1654246493986d2184249bc2771efd23a64748ac5132d24d62dd85e10919122e2f1848a85870b0c49c893500fa24da0f1c9951ade078c6a2437d88f20df25fac6310a3e0f625f9cb8917e3163c2464bef8cc64dda5f5c0c105be09e4291805917cd2e7627582dd0c662e725f4c46f23712f9e24d86df040e057c5d187310c5606a25f2c5e10a6618342d2455b805a0e7c16f86d904f218c42ad862897c700b4a0342d385c60b4c1cd42ad855a0ac41cd4be1843a1be447e4bdf84a214fa5eec67b0b2e109a5edc44d00b6154c1dc475f88ee4b7452243138ebe0c4a56ec00315ba0f7a570c66b1152093c570881a97b3) (q (ReplayFast.packedGroup 6 0x67a3adc6710eb6067a86cd0d923d543860088eeea1bb15c420790d9899247541dc476788de22e22f2c7670a3e1b5c0a684c309ba17943c64afd857624322f2c5e50e4d210e57e8842a1ab11bc4db50cb87c64a1a85cc7451bd142c636c8b9105351cfe39f832ca13f0c448dd4ef984f20b7c5c844098a3e1b5c0a68603098610243c64beb8a462faa38ec0210e39317e01087ba8d7f1afc62f46cf8d9e477420746bf8026007467245bba4060fbc1fc86910d7e16ec5f883b080474fa48f480232595317e62f8eec8b4317842d047678ece127a64fc39d0fa52fa627b8c2497733a4c196838905712e8600e8ef895fb158457e4497853a125a57ec4f7040d2bc60168521057a02ec57e456981d215a407743598d4e1b6409e83588e530fa44e0437586ea0ed234dcb7f0c322bc230bc2dd0db218cc1ce802f076e2d8c121820b071e4f2c1868ee90529182e3a086cd0c660b7430b869b182a2ecc29689dc8a6f18cc394872d182a14dc0628bb30a5a182a3ebc7d702e92cbe92c8c9e906f20dc2a04a578db20b7460e47b5899a39f22ffc46b0bfd156e2818b2e8a4b132473e42a9a64a0aa21efc63100060f7c5f485250c150c4e315839d0d9a1d043da8ba10cbe0e2417f8c150e520c4c3ce45298a52156a323c50307d2191c907477ba4aa48aa175c5070592295c91191ae85a71dec169839b0d820baa3b2c2b3171a052c1b38bb90eca1dec1964beb97d6081a247c48f12724d9a846c3a3243d3ba63948769171d2efe1d18bbf0faa487a24fc7d51f0e4744638849f00c11d9e28c850f09ca3ba42f0848c84231d9c10850778ace1e3277bc02f0d91348669080111ded415e24d8ab302950d0e15986d3171a1e6416d8b2706860a62824c56f1711411e40e880f193506661288198a08b09449f050218cce47826b6c0171dd930b677680171bb92ef660287670e4d2df6237824b0f59213669280111df51ffe2688e7c88d3213414b44678db611a423384e509ba19ec3ff934887d70fa41f58e2280bf017c23c847722b126d6010891093674f1c0a04915803a3cfa464c9b501d5061e0c380ea8f5b0fa490492948d4b3cd400e906286ab30b47a0428d85ba1b645b983551a3a341c1468003005e009c14d8d6919a60c443d68d56851b0d5468382dd0db218cc0ee81db173a09140ef8d6d0d4a0a6c14a89b3053a35c46ab828d1be235bc0fb8d308d4b0b743198219109a2e521aac2dd0db218cc01584d7109a22aa146c639096603441468d690c6a00bc1aa846b00c24e7c3048ad305ba293a1aac28d1ad200bc31a86b70cc64fc41bf8a4f1112091415d82dd179635d40ef92a70a0e06e44a48643099235cc6bb8733014a34c41aa888d19a62ef46ab43559ad622fc6ab428d8cc626dc282846b08de11e46b58cd3004e355c02683a10a8247b425d85610e2610a46bb84310aea132c68e8225017a469c65b4219817a028c68e80b91a0e0a34188800306aa35dc10c8d5686ab028c144925f064a1a946988303035d0866337857527c635d431981dd048a08641aa887390421e1c8f6891515d11df626588c906ad14263be850909c22bd2393c72710e61cc22f3c02d0176148408f83db0236187c1fa85e716fa130a180c521017600b41474105821204141809020a07f48b4494503d89ce47d212cc36904b20cb281dc04916e90d161a2838b065931fe05f93f9227d2f46256805a869b19e4174834d0d412ec602484e118fe2ec47d98bd116e92ec62708bb098ff16645d8c20717620a7a550c679154111fe23f8c7ea063321c0c8434d869a1cba812c05b0d8911f60278599227e10a4509847c8bf31b7c06085f88813182420450218176482a80ec5530a9a057a80dc04913fd4056302860709dd402e2708c1f091a10b42f48007098d3fce05d802d04ca17c42f3811a97e313845c38ac517e6180c1ec45bb89ba0fdc1d8428f851e03ca1d7c0bf0b76129c1d783f717e213027f1c02d07be187c51c82bc93fb17044fe4f8f9f1e150a503c025140d16ee2dd85c109811556103815f0b1e27f227dc48d0a9e155427d4fcd812602540128acd03113ece26e8c1e9f3b3eb42f38f9c9f5b2c5c30e80f69f3b00f439e415582aa23d43c14f8f86921e0a1a2c345047d3e2e0a289829f0f139436884be946b28d45d24f7f889e013c05f81389ebf152c5be4f458d6e38ca228c5190a1e11447a283f507693d1628c850f08a22e1c1dc4f0b8092073c00683cf152939161138e45043e4252113c225044e37e2515c27714553c0e2b18a949e03073c38447d1817e1f4223ec48508f93ba62e391d091b311641da47d791b21f5c52b4bdd8c1e184c5ee4ee78442471a5eec4ef0bc30fd408e4517a54a4bca1f8c67b081a00a40268b17090a4e841f885e10b3a437c28b8686974b18b41fc89dc937711442708bdd13760ed2386c24b0e1924d65df91d10f1e4b6a343c695016a088c1c5931e8b0f092c35b868688a3112c5d241d1809e114433c804f0b0e10aa08cc31d151a074408c44518cf2114422389350ad917a62f085e9084d2d360268b4c8a4f4e842dd8b168a2f00b42428527088a145c1ed4ee58a0e0a84268936f1515145e28b848c9dc34ac46f74ed396f649545124e9b9b760044659491788ae245a08dc2bd0a42187c08d4c618a6a46dc8c543478a8211e4630414f863a) (ReplayFast.packedGroup 6 0x249c0088696830b06145ab8269063e22b40518b571e1218e40d98ce711d221f478b83f107be3c1c78983e30496191218fc18504d20c7c00885730cda4aa45ab866d0ae6322c97c8d3d0ee213e469d85f7233a333469f88e707be0fd435a8aaa84d32d5c667418596ae06140518269066624745cf866d026a11bc5d3885b101a22ec8d083c10c7e221234bc0b91a010cce0c2826905da0c7e05e86be86330e04264869685db14142b9871684d32d5c523422d9896229c624418596ae0c7c6298c5120fe02f400b801f0d7e41c4336846f174e203441088bb0d4a092c8f39189189606fc31d86b1066609a4116831905da06125ddc663106d2e7e05c8f9a96b3342465c8a4d1ad121f628391af10fa220a4d5c57321b120de28290cb106d14364d59124871b141c441850d10da11ac930918d071922c600e88b0923302e448c4195a1da06548864b5783461a6258fc39f23852c5e7a98a6d1b892b1e014928893af140c2828fd28347068c39c49ab94da3892488c771225923fe3b88779057123465f088fd02a20bf415c8779163904d6237813484cb1b6c01682bd0a421634261818704ca50441c489d68b43213c90744a98c5a1b6c56a83f90b42139426e802317e212a495b45578a3e05342ab84c30c2628e427f483588ee2f7a3d1c66721b11c768c984668b7b16f43c246d5802600740d98cf711d23b9a34cc01316ad1a5600e8f30897f004c0108d6a88e7004c6ad44678cea326a1f8c6d50c62327a07fc3f108ce03fc33d85970d2a0eb2233c0ff1915092636d85970cf6001c124842f08ce112c25f856302390fc623983f08b0b0ff454a447381fe1614239808d20190fc62c280ff07e219ec8ca92ea87e316148cf80ff8d32023434c8de50d320fc42c2867b004240cc00c80ff1bcd1a663d1869915860fc405f80490492113c38e438390c2012425584e307051e8e2c283f10d321e8c468844f25cd1e8e33d8021232a40ca34cc0e507e22eea34ac44f25f116162c2808d01ca161634c86950cf616143d1883501fe401a41ac6950b0a490a3d1c6990cf6465434a92470b0b1a6433d87a301fe161229dc53b1529161634c85850f471a5462f46998d3202343d146998d321a5441a80e51bb920d607286990d2a35b23d1c6990d2a30b23bdc835200d167600e8ed8811b02f42ce87a3009a0e84195808d258117be23c89ab20610396027859d0f4619ec05e80e50bdd1a6634a877b177623442268019002632d45ac8cc08bdf02f436e832b0d3217bc3b7469982a20cac5e3814081cb16741d081510656003407281408d2b12cc23945dd922241722c2c67b23290cbe2278049081a0cbc1c880b306950cbe024832f0bb912ae318899088e746dc1f8867b11fe11cc838869507e2467c239c8ff236e0fc433d8db90b0a184c2398c87163d11ce08591b7095623fc6dc867b01fe0e841f884730dba013433d91ab1f36141434c8b9e88e71614309867b08e6321c82e44738cf6417422790df149a0eb423584731f3111b68f6884f0a0611b247fc3a5236512ae8db88ff07e212ac563833525f12b1e33d906d0d2b1a544a544ab809a19ec0858c692742121458b859109561cf247fc8ff1bf60fc40518a6d158d23fe47f83f101461cf456351b79b7219ec8ca91b387e24be2823d19b208e22728d8c24b150e48fc8fc519f9d2e37e284fc1e90e7136e61f88c8b9d2e322c6dc4c6987e231a2818c66f193720344108c9a8b0b012433d8585085610bc2c883fe8b0b0124243847f07fe16120c5c389031503fe024844f21be03fc1d6919f20612ade95f8ab701650fc61f880490cf6042c34e844f21be03fc1d68b75213e020c818509f87e219ec8ca869c973f2084406824b213e462240ac84f23da12da3bdc0211029170623c8b9e896f1dec25b44678db611142e0844d0b2e46c400384669553165c06085e915522c728d8c59715524d5c7af83218bd64d220d1c1a306410cbe309860d089e0cbc95f4527803a004c65543f18026007400c8caa866b19ec58b85910a4e12149d0802907e20cd41ed4811803220423f4c7e9022d468e2278b4d190d467e0418b74a32b113c86f83ad0a760ed2651c0191945320e1f193108f231a549d9844f21be14ec1d6469580924ecc8fa90df00ba320a255c02901721a542558686878f4d5c8ca85190a1e39221c1c5970cf617741e38171075a181c1c144e38c3e165c3c8867b085e50041e9848309c51e462878790926b24d47c343838f3e0e1c1c145e98b2e081c57a854b0cf611342f489baa32b2a5c9ab86db0b2e19ec0a685190b86145a652c0191949464e8e6819ea32310c429a518f8862132a49cc9391571462e33690d494430fa45105183864a0e6a467c46f0cda233a8bec5032565082e29b830d0415028639393a9014145ee16e81db02da37a28b9c6cd22e52eee00e8bbaa2ef14144fb51738e8214da5f6c50517d9323e2378c8f09920e0230bc02f0c2e0fbc52b5163805602e452b5161804e0642483c9070c35455e0088d28984b141c6124d27a32a349a622c02704a6311289fc5030ba9449e23b88b8a24715c48ce5121917217fc61251178dba1f4a872c32d07120e2c1b4820b0b6922ce3a082b8915311bc8c592d1033d11a605c86dd00560b6c2348a4a8ea719c444e87b1112a22cc12788a911ca11dc3a950e388de)))) (q (q (ReplayFast.packedGroup 6 0x3c62180c66d0aae0b246b286d51a7d027604e801300222f1c601409d8cda155c04e8bab17bd099e20580fd029a1b7c5df811f014203042f2826503360d9c173838f0659099606086df1b4908ae5898d12833b3bac00e8fa883372ee414b414d88161b7c07e8bbf023e02840c38635005e1f040a68655075d053636f80c1183a0b2c16a8a3b0572067208fc0fd0182047c28f88ad029a066c0af80010949047e07e826501821b7c08f820702be16342c084dd0456123208fc50f023e2e24115c3f511b1047e133856f07ea325207ecc21081608ac18085f70ce217e40dd840b01823084004811f1d6a2734061824d152616ec21f83df0f3a081c2b080fc8f3b09342fb86710182308400485cf15ea15840dd80fd81fa2912180c5f90376102c0608c210012047c75a89cd0dbe09343ce861d0bce0c023cec40b01823084004811f1d6a273436f839f0b720c0621f816708ce1f1418045f9881603046108009023e3ad44e680c30dbe18d401785f9183a3bdc3e084f705760b542e2843f173e093438f88af13a91d3e2bb8c6c8ccf081c83b815e8bf726d45fe44a58b1a160426e848d07ea11645fa84a516e9163e2fd8dba8a4f322c74b85268aaf353c18a8d4283db37cc71541e383da078a261c557004231d2260c9951ae9127e333867521e510fe06184099a3a0044779424d81862b846ab41bb81860932050c6d70a3e18c456a849f087e102400181bb280e0284030443f8c62147c24f8ad50dae2bc405f88ad029a130c000858f09ba130439383f517ea1e7421f83890e9d308634e92f89833030c6a2800f1c052ff66ab801320b92cb65968017001e3322464c8c919bd2cce5998da897e72fcc9648ccc97e7004c0088e5697e32fc4008801719592fc6671800f1b692f8e681800f1ba12ef65d38cc7002e33f25d3c00f002237325c9cd5500223cb2586c0111acd295e77e83571df524164648cc5002e33ea464c00f0022372a3c6cd53001e383239bcd19001e377a375ce9b002e17ee0078ce88bef030c5d345f18dd634022f0d07b003e3c622ddc5770231155e605907884570f5c060822a8a7b39a47358b7b1cc913fe406882112b513d61648c6487af147c31886db073e0304103815f00120f5c19a84dd17790f5e06080090f190f4633b85e7073e1b6c3e980c10caa212402884dd211a0f5c1e88bfd15890f6e5a584f4851f06bc5c981b084570024586822a823f030436f8521005a057c29e85650aa6295c1ed4105805a02ec29081050c3e131c1478848820b00b405d852117c6047c0828c71275217c446444a3835e1cdc0d8430188ee2412115c51f018218c4204815f0dbe155c27f84dd087e1c9c3a7838926b9062e18891be830f008c2dd822a820b047c2fd802d017614846388301030e04140c58108845717dc0118a0f0456128c2f04bdf9aca004479e4bc792923c625d5c9491acd2e9e6bb80111e9d0d2616582d5045e0d241cd4ba3844230aa5cfc079012e0abc1814b87929245fa51dc391187527568a78a3b22991e3606086310dbe155a372c4c90dc917f664882988bcf1b7c2cd9323065605449d2876e886710cc46845b98dbe23443e9843289ff030436f820702be0f642dc858f09fe12341fa853c8477093c11d45e58a42057c36f82bd13aa1e32204c5e508111226017863503ba076415d81df0bf90a3e24484dd0bce0a3a589c6711a22466c23b86b70f12270c35642658a4202ec99182648867288c58e417582ea093c27b843308352c3656a86d70c5a0304004855695c30044797476581821d9255ec6231dd10d6616e83588b7718b42dd434383ee0d0a4ddc4dd13752aae26e900a94af14847f14a4f805e293a31fc0b90c7d282e5bf8a0a929f1b344a745f788a217da27cc60509f128d636c8ef88c2f18d430b4a0f8c2628d2501c44d154127562908ff2869b11341a6476d8ce63172138c27113a90f7631883dc89531b6460c411b8eda046a19ac3ef09510cbe19a832e8a132c7428440238c5a008a4fcc445077127360618c20924f13745c345c7a6d640920aac5c702a924762cc8f7e917719e4646422fa4b208ba45bcba3040d151e0608546915b1b5c58648a78c66295a3f1c59918fd1f261cf8f0a8e2f112c1dc46bd8f921f8a28ac3a313f106ee318851481cb12f40dd40b18c5e2eaa032c0650161023604680e48d6318cc8b146978c662c4a31fc02b141d12d605f84b48bef2b543168481004614642fb44818faa12022fbc3f9157a4ada2f0c62d00462e9450183950e9505d623b8175018e2b822c1c57712c913e6060858309f22bd20e5ccdf002239aa0bac67502ea22dc0e545c59ade00447a344b597e6160c5c443af8cfa043a180c02d0a4231c41d783010be212d229fc47715c1130624680bf0b06130427cc5c501b112d696b84b489034a2495c84e50a32178424843df808e02fc30281590b06036204dcb5720c62d5c27c909909023a2c23b82510dba19b41ef839f030a326c3e291cd00fe083c04d843100ae37e429f8fa1005a16ac35f875f230d14fe164853f048e273435f44f996ae1204745847704a21b7433683df030a14a47d0906319361f1403f80351a6d12065ab83df030a29b48cf43df96ae41fc8318b5716fa34da0c2cb5701fe0614830909f1a690cce6358f0c863f1af4787426989024aea0c2cb57030a) (q (ReplayFast.packedGroup 6 0x406c29341999d0617044ff906681b34b54128822d01b2418436f80bf2361036612892d5045a066484080d90ada2b2206cc0bf0b3203fc843905f0496013c4008679210636cc8428a1712f62bd4103854b0dbe3a1c27c80d91d8e236c24688bd1632112431d846b0f9906662cc820709ee013c40086df017e172c2f281991d1a17bc83241998dbe179c2f781988bcf505474241999d06417453883e5033117960278599040e13dc57a8813138a10a22e5c56d0f3615b40278599100219e410384f701fe07849128015109e35043928d3a83c334c41f481e08adb166457a82070a96013c27088130ad908b683f908921264bac0278d3720c607a41f4824b045a1eb456c909484a34b54128908901821b7c8d8906084a3094483f8ac91a6615bc0078df48adf113c5d891f484a34b542b792eb2126172c745847904a21eb469b45cba12634dc1f481e905220d5c84a456fa5aa03042b7870901821b7c8d887ce8b7719e4026847f1c9210aa2b7c0010ade16ec4ff80ff0b96403c8518e8d213a11e4128872504c61f148508c7914de3e8a2e5c0c10dbe46c474185c120cd16ee2b780ff0b76403c851919b103a126483245bb81fe16ec68b8d412336207424c8d2e8b9300044188bdb0796016a2ddc7d5000203fc1f481e90b92179480e83cb0b7620c42e545e580b614222e5cc6f045a2024853881d093117260f4873906ae16ec02d90108b77000480e83cb080e182422284af1f9a2d34122864514e116e623c82510f5915be2b780c10dbe46c4697456f81821b7c00a91b120b915b623f84288abb0fa41a34557a3da448222ec04708ba261a2a3c5710f1247042ff875a8a7f28fc293453d80660c7c00980330d950ce61cf86310671148610f8b6e8a3f133c207441b8ae2106a28cc55d0d79143e49e90bc89e73c3400b8df689c738fc00b8f64887b10f426544b5a21e19cc8bc409b81362d5c84944a5802e383a251c6351cb1125e00c8dd287eb293429343df96f6125c8fc41e183c241cc83a822d20b900ce1ef86df018200cc42483f52746415a1fac6df01820f7c42484dd20ae2efc82483f5076a115c9084033818200cc01483df09030644293447d8036380222cc56f14c511462bb831d27fd0f7e019802901820e7c8d38a9087b70b243eb43d9913a226c4078c6f1f450f5e4a48d8e84e300a4129827117950f4e3c4870c87a335240088f20878f005c74d43af9e4e0e0e0088d4e857b030c85642699536443a132cf370022357a0e8d0e11a3106d66a1818780223c6a0a6c4350995046e33a8266820b077c5eb40eb805209a206bc01d1ef100ce0da80330dbe0304132814d01ae1484016811b01d5035e08280d70066099421f4105806616640e8820681d70af4075815f0eca15fc1ed40d781ae00cc13289cc81af00cc08282650bee19ac06b803304ca0932082c0c100662184082818686ff0c748df4335866a098c8a4837f229d0cd68a5837f22a1046e2cc804f1426046a0e8c033009e02fc23e8599036a143c28c81d107fe03642e4856d0c46131458c84a2830f165c9ab83c707a62eba082c033070619ec0da839f0f7e138c0038a970ee21be406ac1af014326740d84033806618040da803309660ebc082833512321b7c5df9057014221247f4829d055e3fac0c384c901aa3f947d78d0b233207a4465918d18ad0cd61d78033066a08ac050c1b507ae028219ac3af0dfa0cd40c3c6df030d0cd619a81b5075e030436f9057055e03540198bbf01821b7c42484c920ae0a7413383d8866b06d41d780c10dbe212482b82af01aa132414e8bbf00660cd41e8808f07b3227440783d90592478a1ecd0db16f6435a1e7ca611c790f366ad80111e650ebe019835181860d066b580111e850c062dc861d0bcd099e3378a1a836b308401981b504ca0cca0dacc21036a0996206845119ae081a0c3c481030d08ae6c680111ecd083e1249356836b00cc378414d8dbe48bc56683410b320af40c6412b8fee2d9c3cb411f8b32013c40040fd849e0c748fc40e79362122206bc24f11d9034e571865a8167004c6c7407d96a20edc2e5868080af20cc837403380fa00cc06086df081602cc0829057055e2cb45f880d30142241406a86eb059211dc8f18251101a20243e291cd138601fc10789fb006a015c66340d58c6a00bc60e882f05aa0c0a069c40b00fa2efc05983d10a1102ce0198526813b0a6c073813a80fb00cc548403980a24232019c0fd01821b7c205839f023e027432a884909ba00cc25a867d07ea11644708628806703f45df840b023e028436f8187013a195445180c11092132482b829d00724b4c082814d073e19f4314812b040e13cc01940398072004429e403999be33745bd8cda8067102c06086df0c06096c9179057055e0aac424854700720a0c196838b041202cc0d682c3043600cc2ab826500fa3b8c1158d1480fb035406b80d3036a2b7a01cc25b245e030436f829b15ce0aec1c58799016606b4161821b04ca00ce019803912b225b403e896a84cb102c451855706a2359468288351a3504ae49383cd08b2238204ec14d08161b7c07e8bbf023e02840c38bf304ce1f04023885709f20994188809d040e155409583f508b22a9447083d8813b0ebc42b87c109ee0f3c980809d1dc608ac0ce409d875e0c0404e43af802600447838f170a7e) (ReplayFast.packedGroup 6 0x33c9da44e7a0ba028c8314139a0f204e480344df9d8e1c74428884289ab18bc5da44758da2137c23a447b801a011435e42278f1215dc113444995ea4db4103444785b61e9c21cc15309ee0bca217c80523e10f6e5da802b05b61f4491787a705a203a41ecc51302110f2e21c83c4877b0e8c47142ad855a2c921d9c6790dd90eb61d0804d23510d8631583a1135d01ee03d8c2086970fec7af431b8a36155218cc50b07b50c2647d815285e70c444ec419f8a462f4a063c46f033e216c8c689bf018e30a2140c51b091909d65ce84eb0ba618cc16e87d513c242c212bc16509ee1e9a11cc62f222d089e18e875a8447290435f417d85b605f44c282d11701074e2828682806f00dc1e0407b80f6074c467906083a7074c33792fe8417009c2404107804e041a0e9c07b066500de01b807e836f141418c419980223c4a07cc4e709d21ad423f85910e25036608e864d0a8501ee1dd82f301b203e40cc86d90c660b7403d93ed129619e430585370e8a45ec001819b83360a6a03dc25101b20eec337807a82032a548fa83e303a503e606c80bd0776023409b807b0a4e161454a82f507f603e206cc2f308160eec06c81990c56252c0808527152a47d41f184c9036d075e6318f18836f0c7c3f785f0807715d401d897883330bcc2938a9523ea0f8c264831f0292300a0c5c741172104063158a35014e09e43a38741020103e622e848d0b260ecc54740dd88f231ca03dc2f300f6037459880f882b7001c14889fe81f3426c787867b12961e4464440dd80f60374179815b031603e405c81b70332140c3c4814f044506de8318f0f212a40344158541063a142c42788f1002e0f142b08df908d60a7a0c5c7510cf2062c0db81d70a0601343c4831b029e39da0ebc9b9200906de026906306363a2a0add09320ca403c28181398f12053a07cc3d901f2140c3c4814f20222dac73b80270322112207cd095201a16bc1be87b11d1617340138191044d01ee06e82f3027201ec36c863305ba03e40018b6303b6252c10540f985ba18cc36c88a7036e2e5414d8001004e19ec51e8b490ed61e4c2179401092501ee8558f170dba19ec03d80f90f2231ea03dd0991e2e01ec22a8c7a80f719ec78b807b089e2abc1d6868f215101ee85090a50d6e19ec78b9069202637f411e8145044a075c8548b2f0722056c544828127221b0c13a8941150611145a68a7f00f63a420ebd2a909962dbc2b0843125de3a4209cc0dd05e61d4409c86d90d6218cc16e81b7000603e40ee81db0a6e19e412281df0e66075c8499065201e3e8c546881d14a9075e0eb819911da088a0ebd063212a403435b8a8d0c86222440c41b785ba1b6474990e5053504e63a89013213241a478b8575063a04e485286790316013418d8e90827315048f587ed099247c48fa8dfc81bb0bcc05e808d01ba0d840db90a321361ca46a040dd811a02f402786d90d6218cc45382dd09aa009c85880dd1d2606a418482b904ae0ee48fa8421027106de940804f017a023417984470da606dc17488310ac211ac0eb83e90782212c2bc83bc83af34dc3c4850312de26a46808311149106de179804f011a02f422383d90892113c384903d152a0bd401583e3080e0f2c02e84af053e0d2c0db8c110ac2086c11c81d7057611ec27c8bcf0d1a3c3a27ccfa5068e39b223dca2f1999112622483e923362704941881d1c8a42542858ebb06ae3e8412281df157111266588d3b0d6e4fc41128ca70d09111e22382e9069a171c1c8872e888f186c1af91ed111211242238ce688930fa44e09095179a425a223cd3d283e34da1ecd0630a064f94427920f1a5d0d868508f17002e37f422a82f5214a3a442ae8d3e85e715bc2934205889a474206cc205045a0362131c4c9074d08b63379060840b0364102866f2099081607f81368317113417482f30b4611ec1dc41378cd619bc83540d9a5aa036409b907d2116062c830820520de0f9405189c1211e1b648d842058496348484584b3040a1fcc0c28a552122207454642058496081436e91b0840b34844769090831741848458d3507d231bc2dc880d1d12213c915920f0cfe423c27b822d1f3d04de96a80ff026e062c80790a306fe41920c5c13725aa03fc0c59009210e0dfc82f418b826e4b54102818a8447404441b8f80840b03fc102909f1a8108168cd8739103a07a424c8d1683174b5409b818b01b1078600b8dfe8333221441b90668317062c02680ff074240148358d2f0aea0fa434691ab1f31062e74185b91a5d04de96a80d9033242043cd90651a7202f40f08e8d0496227440781bf0576062c14d86d921420f64526813683c303fc8518479049622741318ec70db242820ccc19920be22744078c6f1a6506661b08199080617740f0941508222a1c39c84f7057607a44c28d0083c3092c102804f03c234c433c83e918de1eb4224880d08d6213c21589090cfe111c7cd8223140d0d860cc80bd01fe0d848d886d909f23a145138e9089f311e4642907b06fa41e2224c3e913b50d8682e87151d0506660cc8251017a03fc2248d4123621b643698d3f1a7a140c1b044498496013c1f48c6f0c8a1eb4406846b109e20c4915920f0cfe429427b822d1f49094669780111e0d08b616f89848333013c0cc824b045a33341f486450f5a2b64747422d849611e43d685c11a76))) (q (ReplayFast.packedGroup 6 0x11cc4c4841f12290cce17a826300f6046c19986bf074f15cc4e943339a4230e44dc80b286270fa494142c9a2ea505489d42638096009c128c00d073a30820f0c3a10765075e10f8f8a833306640108d708333140c2ad920f228d0616721889482c3412c727911f1ef246040a2821f0aea260a08cc0191ba9043628291e1136e21c422140d38c5e3112067c0d30cb9032e00e8f5a8137184c3a283fd13b9015e30c86a0806b2aec57a4029805200cc2c940299842058406780570b2600d41f8802920aa4224086809a805309442c9803502c200a402b83f125aa032c086852717e604640c285d31a71046623b824b0dba119c38e87c50ac215cc04086bf02ca0cac595410d87f20c4c5ee90b91749032e0678332806b094418f810d02c200a4067859306664b54125811918062fcc2f888350a0e0e9c16486bf183600d40658ce68233092c1fc8c030be2098c08e410d863e09440b08029019e015c36e859306664b5405c80d103c22fcc35f8467239a05e2014c5930232058402b83f100521b7408692d50a4e06440c29280821b18c407583f9158e0c4c1f78ba50e8e1c6c086829682330c7c0cc81610b26046431681d71e0e413483290691a5e3e641c6c1e905d5075e2c9805703ae149c980877108be0fdc1dc877709dd075e08c85930c5a00a41cf92c10a4e1afc0c88161019e015c0eb85730ba6170209cc6090c2614bc5d441198332164c0148161019e015c36e8c9f0bba04e408c838d209a419483484f51a5d0e360678593073e015c0b0802903321b7464f813925821afc08c85dd18064b542938045071a075a0ccc1990b25075e2e58d34833300a405c848082c3033c02b85930332058418f81990dba18d464f8469005e04641e986bf0bba075c199857317e6059c11d43d3805e02f429f419996e6185a0b0c16120c6033c84480570b2618d436e8c9f212a00bc06d909882c3015c36e85930c6a327c01780cf02c21afc30b8c0304a20ccc2b988bf033217020ebce5920c104e607583f9158e27742a78b3882333e7c7d38f99117e3e92067c05701fe033c936859300ae19ec087c6dd021d033e2c98057011a0cbc07f854318ed015e18f825118420f4c09c80570b260fd408c840b0d7e2c1c0eb831d0b7e033c72b41198b2604e402b83d307ea092c0eb841b1cae3bb42ba811912ba3b542948f168837075c2c9813900ae0f4c1fa813700f6033c00b8011083610bc00185411a6910be36c90468837106c58385b88837300c0e38547005a3c042798ddc819f39dc2ba80ce87eb416c8018e81063a15d41278a77023241642948f9687a7094409c8057026e075c96a83d3038e02f460186d9208e2fca1e9c59303c317c442b852680af04e409b859307a6015c128840b160e1afc01481e10bc20fd431887dd0f62126493643f5863a0dfc82c85910b5d07862058b070d7e00a40f081d7076e0fd431887dd0f62126496a43f58d7e106c32241e1805207841fa86310a521f747cb87b109310fd618e83f512ba106e2f78f1687eb3c147cb9059017229344de842f1bdd078678c8fa9017229340f0405787a604e409b82510b2601ec1fa841b00ae00a42a0441b81a2106c326863111ce03ac273905306fe1afa273c02909cd193632281c71805191682c90030c7715d41db43f58b260fd431d8529164518ee31d85e10a8e178405c8a6d0c9a0dfc322464d8aea1dea322ceed14e6401a31dd05b0b22233480143f58b2600a41fa863111ce03ac2948f9f09cf12140268f010d0d0fd62c9841b09ce151c05c83f48b731afc4ae908e8a8f3e047d384f38aea2572273d05912e6400a20dc0291e32424478081e087a7164c172c029187d071e28383d2827304dc2c9813909e6139c01780bd114e05b4172906b1d0641a47cc84770a0e071a172c0bd005e229c60180bd02da00bc31a841b0a0e0b942a38a5b06220aec14986a7166e1a02172cf190a7e0b9220dce6d1f52093c20d44f3827204dc2c9816109cf1afc01784a2876f0c749f141618bfe164a09cc593027205842a18e892122418435f8b07049e0c744a2811914ee1e1c7cf8aef211d05862c980bd02c2015c0178a3f09e5058605e8593005e05820b6c63505b6299c34085a7166e0a4a09cc5930bfe18ec05181392122418435f8b070fe641bc18e861727c6423a09cc0b9000e00bc31a80f7090a05b456981390bda00f4273416d890a4d3431a88930c4603dc30b82dd0f5e0edc4d291850b721d040b641398c6a03dc27b8485014600bc56985ed007a04e483d403d890a3c0401e463b805e229c39e909120c2423c35f8b07063a1e244a293e3048a299c7cf45ff805e30fa2fcc15111fa0b2c47f45ef8ae2033e18e849910421fb48f680cf022d16be2d793b4888302f40b0419f8176067a01fc4410cf6468c12440358a4e00445f992d510ae23a423b824f0be200d401f45e7905a0ee22f2c02f0c6a2db413f91d68bbb198c33790668ba7004496a81851e21172e845909f20a5150e03d85428b831e8c69d45b9a69a268c9cf45af90de15e44de42e5803e41ea077c2e501dd168e43890208b2701ec52345919e0a133c82745438a8200bc52345419842149c7808a46855b0e24156434b8aee274a166c51b069623ba156c395059a0ab2077c633005627b40778c430e99148e33692e089f3305c2648854819f) (q (ReplayFast.packedGroup 6 0x4c1468c0a81f302e4013811101f20b740ee8245142205844d58fe6822318cc07cc16113563faa075c00b000e19ec12180eb021a057202ec0bd0172140c02e86bf011e23e430d84c923da069430d91ed233621741af8ca702c20ee41e984311fca11cc7f3405d8a0602e400380b30cf6252c02e866f021a23e4269850311f2225430d84c9234247b408e84bb07c60b0202ec67b0146001c02e871f021a078a02ec67b000e468c02e823d01f20ee4218866f000e043409489231bae087c08840d781660664317894b011e02f435f86dd01a6028c2c9802703f6035c11187af05ba076c0ee81df03b2091414e8df1044e3d24008828c844f0b7431780b9013645ec6f48b69182a14b2111c3a70455035e05e86bf0c16035c26182210c5e252c1118245261220848e691ed00260f4c6c64223825a2c5416a8775073507ee059862f1296023c05e86bf0172140c30d91ed0026220c0518d6b1b1220dc68541d98dba07040fd9183052906662c9819903b2009c453898883b3066405982230b26076417a80210032004c113834922c234148c58e14869319b487642278a0619dc30d91e1044e47b446b87f90d7d089e281831f0c36213c8f688832216483c6ad41d9833202cc11187710b260bd4233861b23da0762111c027114e066405982f5011e089c888861b21aa47347e281350445089e059859303320bd404780270a06186c8f091ed11ae008400c84bb0ac213cc35f888321da458470a41d98a06290435f88831cfa089c8874199804e229c2c980b303320bd40ec8349090319d45324349804e229c18f81d9069217e435f82c98c36213c8e691ed0902141433f9399108e0f8c264811d0591120609a8fea8693009c45384690c42006400991ab008a33120ecc66f004e478446b861b23da140c4e08e7d09760f8c2648561023a13cc35f81a5910612fa0ccc027114e164c059819905ea023c24280210032120411088a724b21b7444e844310061ec41888215249e4d0c122829d034a077c0ec861d189e0d22279d2c10c4a0a8a242c01d002645f467840eb8cd203aa240ce4f22c2453a18fc0270dba18bc0698349183906662c982f5011e066401388a7003200742618027114e45846e541998166066424080210032007418f917d226d0c7e8b0831f1bad120601388bf166212fa0ccc0b3165e034c52583110886082c0cc447384422fba225d18f0771057600e85f48223042c00385031cfa466c30d84c9103a47b408e83b9042e12ec3c7844b022205745424467803a19b4799445f8cf6468c40843dd80f6417a1e9c4190ae647f21dbc77109a50586282861b11f2213c0b0431fa3163d8a160d2ad0ac211ac389426797de49f429a426388de065a0a6d16922ce08840a6422789a23cca0cec0131b11066630d884f0331050e331866f1e7104663318d6081d719bc88f40b381d602cc973831e81d702cc29e80b30d4a02cc0eb80eb023202f435f8c472606009c0a1863305ba07741228a8d1042473404586f48287007443d82271ee103ae05986a5023202cc14881d7188e03ac3ae887e81d7046405980bd1742075a059cc210232050c07580b300521b3c37840b38232050c05980eb8c6a03ac013848501ee00f49a683dd0a9a27c20a1c119014606741aa81190286067401380a3017a2c2405c85930d7e098c31982dd03ba09144e582670a0a2794437881d151a2ff2133c0a318460b0443442638236028c13389d704c6279443691a1097e4c1426142c1951a2514410878723da2fa4574419d833a1b3c0a186f10b25067608c8143016702cc05e811b13561afa059c0b3212105862648a5d0239050e08c85930146050c1e982c10d7a02f405c866b02c215d40ce890908d625bc75a419d8146067443b8c22833b028c18e84430f41058605187ba828704640ce866b02c20edc8d1844f23ea2a5430e862308be13242338575276a21bc26c881d02862a04953910488cf316c49943b782c2328c2c9416182320a440ce866b004e05848d191f5152a187431183e308be0eda0a1c007063a17340a18116876f13243f788cd1cfa21920b0c66b0b26204405e83b70aea0c74481844302c218cc16e81dd048a2a344398944876f02f41db8837003237aa1dbc0b9017a00646e7419d8b260ecc08c819d076d117e0138b6305ba14dc0ed830d26b1067654a83e323ea132405c87ef03390ede08c829113e6164c05c845f106e0edc6ed445f80323942221c22111a510be9da83f5824e17321e9c0a313950ede00b895e8667077c5874267a26244f44aa915484c73f2c45a8fd283af01ec83f411b8cda099a08cc1190236098c78783bb00322c5a08dc1190c6a009c39e81d70d7e098c08d8a691e65046e01388a70c6a046c72c8f671ed21e242ba8945076e09145338ede84c7007401441d78bfe046619982630e0e098c08c869520bd046617a82630b260f4c08c86bf11820c740eb88f11eb5075e18e81d707ea0c7428f88f1083f38e48b0912e87eb23c48af411987a60bd413189670b2605f408c8f5b1ea2448c76e411992ce0fd42b88119233a106e0088d828233147c7e4916102310fd68af8fd7254e133c8929161003238ba1e9c2630b260ece00e8f5c84c7098c199c027114d098e19986a505ea098c19986bf00f61bd46238bf7044f11bc113433384c60bd4199807b0d7e) (ReplayFast.packedGroup 6 0x3041ed4243818200cc1ed8fb884270b6c3d382d107b22bea095c07d018200cc109812b0486449413a915e848701f40198c410ade328a10ac0c1006643ac13a9104825701f410980330e061bf406880c1006604ac2cc811f009e11245b286790852258c48e814121d644ac188844282571bf40958033245e00640098d1f02ce0854121831d049e1e245728b0114864942121c033226215bc71d4215806643ac2b78e12842700cc38180c100662b0c5548ca483c733640088e6280fb008403e41d78622084a096c61f05360c44502407d80fa1a72070c3eb1c51037e337866b21f101f603e86f717e6078c06f86f10d62095206fc1e30c66271c070836101bd03860f183bb01c2271c16e86b10db2004c12181d704ae45cc09682150a6e2a54001865705363a4c92885b484af1ac41218479049e26dc0c28d0f0d6e34420ebc0130032075c66042439ace45dc68241e3802600740f1420b9aca44fc6ad41e399d633ec281822a82db288476140fd8cde093c23c8a4b06220afc12b89d881c30e74330824281bf0e742e48679089a18a451d86d30f02027e2e183b880fb007403e8f41003a3d4c00e8e5f003a328c04f8f311ea2093c23b88dd11ca237c3e2857316de10c403f89cf0d7d027e0098ca319aa356480d81e280fb01f416292e7005e027c06f82a30c36007425f85571e9d037e220801d0bf61eec07e8f4e813f18d44a582a3005e0e7c00e8f431cb21afc05e851880fb2fcc37b802f04e60d2431a8013003a00640b6807d0576027c01782730692179431a80df0236082c0708d15224e342a105cd8d224e368a070c02f0c6a141c30d83d70aae396466386bf12e228fa06fcf010882082c6638cad198a32bc1608956813f1b7464f8019002609cc12f808f003a33ac06f809f2336342c18b8d1081bf36346cd8ba31b3d027e28391e111f228cc910887101c2037c25d816705f616b435f809f017a28fc39a8cbe84bf02347808a3d197e32b46628caf0fb2330a096c2dd0db22d8c12f812d148609741bb8369230a22cc14a416d817205b21a4c02f0c2e02f4453431f88e213e2187d25b14d50b261648e1b0cca3882164c6730cd23942160c66319410a8e3378348851b19b4884866922e109c624f90ed0cd244da107c4e10b2e083c19089ba84d3102c33a826884ab004c00e86f72316338a0a3c471120e051c8de42418baa051c4e9423d87d244d2115c4790795089e55b85a9257d088e30e879083d70fa40f583568443113c2cc87e325a63c0c14f42158b0a37a48fa83fb08ba20b2105c39f0cf211341cb86ef154107ee01585aa83c7075c6bf41d983be320a0ebc22116dd01f6017863500fa1a9a0d2c00721be113c29d842c833b18d4003867b081a1aec2418add1b8e2f020ccce37001e36020aec62f0a29055e0108496829b087c1108dd68253004465d40eb80660eca059c0111edd017605980eb0cee043c02e40eb98420174075853c815702ac32840eb80ba082c1f78007016600a431a888d011e009c23480bd18ce1afc138870b094609142f2808f0c6a03ac799910b1ab63eec88680f503d61adc52781c113cd03ae8cb82150442067206bcf53019700446bd405d80ba1bdc0eb405d8166164c02e80eb0016028c06582410472035c4638a8121d64414283829121f603e693788dc81af028c06b89471eb644bc337829122be15cc954877122d5035e05e80d70a0e03e414886bf0cde1dc430d91ed110645647a88ee522b903e60518f4122523b9448840d7814602e44998fc90cde4fec14891cd23da0f4c1d440cb80ba164c34a80eb017a002c02e859301661b7401380cb0c660b7412180d703b6077414a81df048a0a746f88c348197164c02e80f9019504462b987a281f3017433780eb014602f405c85930166009c37e85310222186c8f688b10a0e4cec25d84c90ac204a435f80f91106456c8928221089504a6003867b25de500421886c3025205348958221099505368d1823d14622d040098c0082533d5489491a3002e38ca088c05d0cde03ac05180bd0b2602cc317894b0d7e0d5430d91cd23da004c1e98d7881f3459445f915881d701742c980eb0d2a02cc3b88677004e229c17a80f9022204a400c8021083d04a633785070c3622548f683e10976158415186bf0ae600648ae8e2f18b2458428641118cde0c7c01388a70dba3f847eb8fdf1fb623748f0801923da227c6ea85fd22c20cac7e4883d0d7d03e600c812881d701742c9869500ba19bc01388a70b2602cc17a80eb0c3604448f686bf003204a407c87031106141c0a6841e82530344010801316b10446059805d004e229c17a8a4101f2164c337861b112a47b41f08027114e032c0138507061d03e67eb8fe102ae3f72075c31f016501760cc80bd0172164c02e80f902221afc23380ea8223056c2fd40f980ba066405e80b90b2603e435f808f01d7028c075861b23da47340b083d31f7503e6059867b0146001c22f8c230e3e0432075cc2321aa43b202ec1990b260174059800b0482028c05e80b901f21afc088866f025203ac7e941298d1612fa088c0bd0d7e002c11c82410172044424082c8822319bc59840f98146056c6058677000e11b49fd40eb8cde0edc73e40d78c66009c16e81dd03b60c9455e830d04a9017606b8199014602f42c980b300ba03ac35f808f01f2))))) (q (q (q (ReplayFast.packedGroup 6 0xc14033841d1f990c160248aa525c610ac30e865c84e303043848ac316a600cc5798271060a0dcc0a58279055e02ac0184373865a0abc1c843058092030436f838705b2120401a849b053601f42888b4307fe095c552842a84e30124060870915861b7c019862b20ae0abc5f58035098600c416c829b21622e3c3a28be70a360ffc552806d0f9a02b460f40fd81821b7c16c8468818f121c0bb80c30182121c6498373098612145a981b3018e01e404b8237060a469413f80ab245a10c42308af90ac215ec0a982bb152606fc40691cd142a0d02063c0c10746121436f8271018e46b424b40c7890a00cc251848516a603042438c9306e609c401a86df018e05f42c0858d093a184c23180fd008a02ac03882ab0436126c123c2bb048d03f61a080fd1399031e24282710182121c649837309862bcc05583c509ee081c1a08561018d130e82b82ab168d0dce24383a3090a2d4c36f81b3071609ac194815302960aec16b817d0ac20dcc03c82370fa6077c8d2864b037a48b44068431239a28541a84373890e2d4c242826b0652054c16b817d0b1a160406086df093a184c27d901d06e60aec0a5838b071206cc98b861d0cc2277410481ad0436091e1258246897f030c25144b59ae2225c6bb403595da00d2251cc311e81127e0be803317ca199a0becaf50ace05f224ec03316c102ae022863d01560e6a24bd04713990f1606086df00660f144288ec71399121e5a99057055e0f969d1872f15e90f161e183c500be0f949078cd308ee35aa242d057055e2d4c32a877e89073b445bd8ece89030b6428d807c88e7195445182f088e31524374446d8ba24082234c3270535119e72580171ee5107e112843b0b0d06de23781b725c2396c4d5841e88bf1f843fe445d81be028c50e436186c23eda225cef5002e378a224ce5f062a3d5a0c1c1ef1ed1038e39e803d073a238c0c180e315ae3eb2223d1a503590926008800f1b89083e124890b041d0a461488446841f1b6c2f48249041e2a5a223c44d17b60ee427790150c1e0a9c2498bae888715c443c441f883e3b62048c3f901210e368848f331f760e3488544418ede0de409d44398c0e15342d28f86885b19e42268330883f238c778419f8b2e067a1f5ccbd002e33ca1edcf35002235721c8c391067e1eda1ecc1df0e710a66559829887af005465c428185022b121b2c365024a1c244848083050d0f2e33d93490bd6145a1dbc4ff109e473445441e78cda079a1d9c63d03590ea63319332874f0f8c1a343978c3206b21b2c909050e4e540b8436181463ef21acc5bd0edd0d5602483168693384c0078d58863f1ec4407895a862f19ec4e4430988763ae2180c61916890bee99d916e85e74dac1c8878085a305847dd41ef89fe11bc42791cd141a07ba162d2e11d4d0b06710800f1acd0afe2b890e2854736c40078cda84eb2bf4149415f8bda057a136c9d1208a227c0ef8269835e06b414e821b0551026e315809a84bf103427342578c3a2af2121cb7f06b108ee0198bdc843f18d4527421580662ce203ec07d093500f6001803c827300cc09c417d8066112205bc0b702f9084e13484b4840b113c5d841a980662d920d2d1a3034905de1d1830082eb017482a416789c21c5a057c0af00b1017602e805882bf121c7ce4157872e113450192b70b8e0e443f8414d8ce20c7a099c6d927d9042e10283a30da2139449a862913f21c5c60f8f8f0ab24b6a07ec67508e2030436f84de81d7186c28585a081bb19c45f640a98ae24aa203fcc9f0f090166014805917e501f60af81a9116d0166075807d042a037408580fd00b204cc27b866f00fd016607e807d01ba234410a80eb01520b7421c80588153053436f80c104823fac1be8fec80ff093c23c878b175a212c280881d138601fc04085d70d66127413685df06ca05dc10f87fb002602a20a6c0c1006605d207ec07d01d6085406e88d1029a03f408d813309ee241c0b3413385b6054c10381330f4d05362cc87d1040e2ed427b8bad109e08ea06ec0eb00fa037416e805902a613dc18889d9042503f610a859c81bb01f4917821501d6084c0a686bf01fa111c01080dd003a055a07ec0eb029a084c03e821501fa008436f80c1003a095c0abc5231dbd0536109807d042a03ac0ab922f088e00840a68f9306fa3e520a6c14d01bb3f5406e8fd2829b19bc36f856f0256053446a41578dbe030454b8ac326ae2aa41218156842701f410a922f0425095e1208fca84270304109859c84774f947e3421580fa085402c84f70d3203ac16e82f302a5085607582150a162fe210ac699045603aa0bac04f0b32081c22484f712c60bcc0a0405985ba054c02c820682cf27dc889412b840a19e422683b915422f4455540eb804201f40b38175042a03ac3a9812a82eb059c095807d002605d40198d5882eb05d4075416780fa2344917812b02ce08ec12780130cde0c2401982db1a1108ee060803304263ee20b3c8d10d7e030492c816704ae19bc11d82dd02a60c4423b89a6847719bc40b823a84af00cc12acd5900223cc211dc6df08ee093c11d82bf0ac20c4457a814b0ede1be433b8b1c8257008409542438b86135c37c85ce825704ac03e80c10066090c7eb8bb505b604b487d424380fa0304019824304aa3f245da82db0259095603e80330ade09542908dd484ab) (q (ReplayFast.packedGroup 6 0x4aa46b140a985a229f408d89671e62441c054910285a329f417c406d87de0acc5db806d051d0b161fc8a0f1bd1099684f8f60829b35e40088f5080db0e2417b806d03e1046e08d86551146099418d814d001202e416893df05661b4c32a81b102260c340ef800901722edc0d9828f058a253c4c6896910fa3cf2162c30d03be06cc147894f0cae04741da84c9086227bc68d8f8505d640aa0a6c31b04ca046c32a88a3029a444c799910f221a134434192a90b6e39f42828575053a444449084a8829b099418d811b0caa228c0a681b7873a06da0a6c2650636046c32a88a3073a0c8c8d682c50ae205349548ea286470c6c132811b0caa228c00881d39ac6074c682431b84ca0be60188d5d00620a060088f3484cb11cc08dc11b04b33adc00b823e847b005c70e421d935636da08dc1ef043a046c6e1421d83de04a600b81288427005c0078cf6840b005c730418d836228ac0d74123854e167a08dc00f19e103f636c80bd053604fc09d82d900960632072d0150fbe0ee201ad37326ea0ee2018c6df006a00c40cc80e501db030436f832b043a166c9918c9926e60812072c03101821b7c091884909c203942cc804f1026081c1da8563085103960918b53042600c411e80fd0dbe066401a80c110924dcc08d905705560a7427084c9282603b4072826504b22dec5ef40fda0ae0aac36f80c11092138407e86191252115c18d89fc847b084c0919057053a1b7c060884909922d4c11e910f222616dc88641838306387211ec23d04b33cec0088d62847b11b4558421382360bc2072c301122e0c9c072855481db415c15586df0182212427082130aaa115c49480ed0c31084e1d188e320ae0aac36f80c11092137427084bd0a3a0274246832708ae186449440ed959a0b5c07640e581821b7c01980e519320816025809c80a3081400b8050840b08146e4420f86be329c17c4199855e0c8a0c1ce210b6e386a018c03500622d4c0198199006a048c11e820f0062415c14e86df018221242648033068a060c1098259002e3cc47a88675050109667098e2f0cea09621a2c035006200cc19b8f311b82301c7ab4337802e004465c423d806200d4019844b006200d411e42819eaa2dec7ad42599c662dec71c423d806608f400b8f3106fe3d7211ece1306fe38ea018c0350062096401a8123047a083c0188d2101820eda12ccde1002e3bc211ec0310246415c14e86df018221242648b53006a0a041388259047a0b2606086df23610a0601880c10dbe090469042599dfe005c6f6423da05a16dc8134051801e33e2018c12300621b7c01981b300a2327c0c186370427415c15582af0dbe030442484dd09c209ac1cd8619070a48b422b8280830719dc82b82ab055e1b7c060884909ba245c22c830080a300d40918031041e01440c182471e65060e060803500a2060c1078213180e0f3a109c03500a2091a0c1c20f1b7a0edc6e14051802e00d41078051047a3852028c035041e03041db812880632d4c01a81830506060c36f8123018221245a9803104e200d41098f3b1b9201447bb421383062d4c01a825883071b7c09180c110922d4c0188271006a060c1648f3f1b9a3dec1129057055e00d406086df1786084c54e42c9806a00e2138c3a30cf2280c02d8629070a19249b541838dbe048c06088490992415c14e85b703063ce482b82af006a030436f8499103646346258c290427077c15d81ad068a0a6a0c1c6df018221242649057053a00d400b82c9086d00c65a9803500620a0c01a812316a600c4271821304e2060c79d4271824600d40188b5309c6005c0f78e1c8307466c41d881d0862173410d892880a30c743f340318062048c01a805104e2005c0c18f3e84e339346638e4116fa3882028c05106960dfc7994051806a048c82b829d0dbe030442484c9002e327421b4031806a048c5a981b30062014413882839efa005c729427184b23cec6e48f7708a23d9212cc017040b00446614051806a048c0d98031040a00e47b48f3f03de048a01cc017174e331a018d05705560abc36f80c1109213742708033122e0c04246838b159a02d4138803102a60dbc16b8095007100c6019828304b20254028908d0062147455f42719092138419b8602848f07bc11fc68919d508f600881ef19690816500812320ae0a7436f80c11092132421b4159847a35aa070c0e1196d048e01a8a90807300c401c40c7847e111a01ac4850069019e6b18d651abe21045bd4035849a2d4c06086df018e1c24024856f006a166457c905708a605641558a5115a218f201ac0c70ade030401a86df0cde125a01ac0350366031c138803306ca2d4c033406d865a0e3c1b9406781820eb4561806d00ce19bc0a982bb040a08340914205848e054a036c0c1075a2b0c188806782fa158401980c303661ce425a8e9503d23d1c8a591290632452201ac0c701821b7c01a8205109100d682b82af098600d40d980c704e20304384803316a61b7c036815305760b5c1b7803102fa162c24e8613203a019c0ef83058cde2432036d057055e130c1c580350366031c138804901821c245a9803306ce0c1401887ab0a3a144c1ff8aa500da10ac202939713e90c1682b82af09860da406080c7006a06cc1388b530dbe0eb40be858b093a184c80e83d900cf162c024803306ca03043848ac3035a) (ReplayFast.packedGroup 6 0x7c201dc0cb00c200e401d88fd0062023c1ed88951122046c06a9111221a443c88580fd1ab5046e6758f3b1e723cdc79e80fd83d21adc0dc40cb811e0bc204ed32114560e1c0fc829480c300ec053809d011e01840658f33221a443c8858fbb0d06141487d81b1095206bc10d819503be1df2030c0cb007200ec47e809d011e00c407e80611de103f60658039007623f404e80d5811e004417b85731a35032e01c803b011e1b740d981b1035e0a3c10d81df059e0a54043c311010d027601d809c818f1b7419482d905290276018828d00721b740d981b1051e06bc10d82cf03be0a5418883db010f085c40d918d189501b600584a880cf0ca416b88aa80c3186c8f689ab0f7a499a01dc03b00c2019c1328f3280cf01841878067010e0bc477889ab0499019e01d803902a20aec030830f121a22540f4918d18523cda030c0110077021c420803b00c233c467b8cf919ca20fc4d58cec80c300ec420808700c20bc46ad4061913a186c8f6831f1ac6309c68d403b8072054415d803b150e33aa01dc0870072054415d803b150e0aec42082ab053a358c268890d00ce077c16c83b28077021c030803b00220c3c0368a90807700ec4208061010e027468d8ceb0ae60bda04ec0c7063e005c43a8cc3184e32ba030c03900c200ec0a882bb011e00446328f6080c300e401881b3013a0184548409d813a0044548800f048e370204ecb9b013a031e67b8cf5083e32aa04eca91002e07bc65c408780620a3404382f10501021e01882f11ab901861958151017a0e7c15582af0dba039401a80871952031c1c582e7271600b430e823b09222a6403083f7185e0272043c39f0c6230142d9832b055e1b74072823b045200d407e858906760842042c24907d501c60428cec80db0044007821d1b8500f68ae84d11ea100ee6788017197500e601c82b3007601b4018803d012e117c0ad8008807b00e415988670da600ec0368031036600f438493df036202e40ef8233022608fc186828f129e085432b8a9506c201c40518f352236357488c831921f901c68778f2f1aae0bac87b403d80720acc06a403980760934018803b007201b422a8049089e0cc4162829f08d647d454a882d0c1e154c58d83e3099227cc04380f7257e2a940c88839220e23344634039807601b401c80e308bd00e601d845f006200ec038806d00723cec79f8f311e7209b401e8e5a8073046c0658038823700ec11e40cb810e01c44f9803b0366134408d92a90b6e1c940658575053a47b405e88c712fe0c6c99d902a8237084c70d40cb8b6e0a740eb40718076032c11e8071002e3882038c03b13e6032c30d91ed010e058426893b512fe01c2065c9f3010e00ec03683a11e763cfc79c826d02c2396c08d8ed880e301c414e8017030501c61dd81af031a12a40ef8293057601c44624083824a0d941438079046e19e45368082810f00ec17c407180e220541a44071802e387a01dc1b3038a00ec3698867056623ac00493df036202e41198113061a08fc0388215051d01c6036803b0da60acc0e288eb0362044c9ef830d04ee032c00480a3017206cc10480710cae2a540af8f4e80e30c340d88277014606cc104894f0cae2a5400885f71d6a071c6ba403b80da0714038803100761174178403b818601b401d81c514da01c406f81fe810712c44cf403b80da032c0e280710106021c05e80a31e8222047798f4f007633b2043c0c3038a01b406580830cde01c402483a1181a3d049968e5d235a3b6c0df86230219020e06180710cde17dc1b280111ae635a404184d10d06141473e829d1a0e029c6ba40859ae635a4a0f8d74810735cc1918d7080e300c407b8049089e00c48fa8a950aa62c6c038823306620b1414f87cb105a183c80a84930106021c0428407032202a45a3846b0cde092c24a86b30f0e097c1ec81ae84bf0a24142837a82bf0acc0048bb70362028c7a0888104363bcc1fa898081c711341dc8a9f125100f61d080e30e7a32a412f815f00790c8e26885b6863706c40d784a904ee4c841f7838f041107160e28bbc84eb33bc0078dc083af06bc0ef818d04e906fe44a889d231a1ec40df89eb0576086c0eb829a858b108415382c18bce0ed2114c16b0bb107fe99689cc819701b4065822903fd0856316894f0cae085211fc60d0f0508a601893df05661b4c0d888eb02260c340d9828f0cae2a541f6411b809a46aa065c06d03fe032c01883ed01ef01248fa840d0f92088c2278a95105a03dc49840cb83fe01b4018836511ee046c01891f5152a20b41f182a7053e11ac01880cb10723d4a065c0311072032a0ffc03108ce071633982f080db29f41148887045201b40ff81c480db29f403680310f7a071411f840f1e7d08fe00f8229806229f403690ef21f243b411482b308be23ac00493df176e06c48798c2303be408c10d887d21ee253c1d490f0845300c487787bd081e43b20ffc0a30011071603681c5006224fc036801f038b00c40e2411b80620fb2054c2ab03fe06ba036c0310366046c53e80a9176e01b487e90fb04520d2432a87a3220101b60368008815329f41e680a905a200c453e823f0caa228c16282c11e763cfc6758f371e7215c48108c65112e26ac44f82bb062225a414d82930db20a749868f3c85830c6c586423f85a229f411f82c1063719c42b8801105ef))) (q (ReplayFast.packedGroup 6 0x2dfc5ce82dd09d616d44338153027a123c5a440dfa4b2324c1818b7f0056135c16d8ab90c22029a010c60101822aa45618b32802719b4079818700260084085822900ba016402680e901bd042e0798187021601746f2805881e704dc10a80f2826f050c0c381370286061c041894b0ee22a440a18661089a2f6c1da83b905220f240eb422196fe08841cb41378bd2030454b93570012159409b4187842a297a08fc1af036208d4181410b80260084337818680270084009811e81d3050c330810b069a2f4407441718ee22b6a08cc171215d0426113810881bf005406f40f38cde0462074c14305d21134330810b02ce3ecc60f834d07620ff417940a781d203cc4618307014d08b60418a90845319bc5164227860e0c2c0d74215802200820a1c0210022050a109c3030359084622684dd0761082636d82090aca1312104c6db098a3c5409bc567100d03fe20b853115b6264c49540218042085401880ff16ae19b411641198cd63cfa01fc0bb08e90086010866f0231008610882090426017402c8de504220824109805d00b200fc06f8021026d00fe01f82148427084c10ac66f1451084e10882090106085410982218ef20c0a10ec6dd00ce292c26b833d06050856104821116fe020c1cb82110412084e92c80c102b62a42108c66d0cde356a105c47d215908263378d428127012c04941ff85664f7c0ff925f0eea0c0a0ffc2b3036200244a886d3176e0ad40fc8b77129a195404241f990ce0b7431981f103ba0cfc92841ef856a18640d681b1056e0c0a0f4cb570235008e0118ba50d8e0e54507874a826b04d46a741d789de2e0c153842683a7296497881b0838f381400b8f1e838b380400b8f1a837f340c4718d18837b35340078e08836706cc32a81b79966005c67441b38caa00442c74197801e38120b8c03116ae417a07dcadb01f6430c8628f1d217642f485f81b3283e413c43582a1125d03ee932861f032e433486990d1036e264c07d886b06be12e42b090af0cd219d48678171219103ee051888b00424664828829d01f5065e00f81971e4903ee30f829901f506de39a80a3114a0fcc15d829d052d06ce01890c3218a3c7485d90bd217e507c281886d2342483c6a241ab836206bc1948614832f1aa4795419586aa2f8a0c6c0111a05062e2cb86db0066131c54b854b0a6618141904183802a42b20c0cc1f142d05e6318839f0dd9057e703800f1a9504d60078e0a82670f8c9574131986e0cba092cb57023f00c4014411b806201ea08ac0251d260a6c079898503020cb2089c62b031503f602685bb0afe22ea07bc679023d03565ab80310b25027614e809c80df01242278a9517fe01ba065c049089e47d454a81cf081a13a494d86b51792089a056c6cd036202b414740c7803638ba056c743022502a60078cf4814f0c2c0d5409d899216da04dc03301ed023e04d83f91bd101c68fa84dd0442059c227847f053e3ecc056903a807333bc00a8f40806300e40188771006201c4041809c80e3023c12682d10062027404b82ab055e023c01c8677018e029c18080a906a219bc03840a98dba02a2053c0c705a200c404e809705560abc11b8079011e00e436e81b3234a0e2c13f827d015648b43288431000e029c1a840c78062027403c81df0072054415d830481531ecc0058060807702f401d40a78cea10fc4e68419239a326a04eca91011f29f4018807f8caa0962016c2a719260e7433b8067005a0e6c00683850262015c6098457067500ee1958c932792012c06340318076093401c803100fe00ee01d82f10e3e007c0a1407f86aa096201dc03b02860bc201dc03100720d5401d82f080db06c40d7828f071e4c8201dc011002e32d43348cc08063032c12681b3007200ec03f80cb006201b41598a2310ce1b7413981b1035e002405481df013a02e431e832903e20aec0de880d109e47b404780fd222212dc87d408fa212446487e9305104d01fe065824d01aa00ec065807f011e02a4053811522223ccc88787ff21f5045612a808f041600440db40d58076032c03f808f00623cd488491152232466c30d885d109e007c87780a9014e43f4970930508de3a747de8827032e293470b407f806200ec065803907b602a4315808f0dba0934099809b1bd20fe403f80b905be09e40338c930ed22d1c3988689069213dc6758c8f025101fe126809b1bd20fe41ed80a900fe1a241a481d319d5031e649815111fa0cac4d982ab06e20b9a038c31f152210fc27f887510c615cc0bc8135139a0114038862d172e2c7a038c0c300e200447a040a78c5a4adc011808714f501fe03f82d9168e18f447a407f8dba01fc192811480ff18ac36e8b470f2a1cc4329807e80db0acc4c7862b00da031c3ba86ef0ec60a941cd81fd035d021e0fe81ad04f6033a030c32905b2493a01dc08f007200ec03082b30dba00c405380872222442c6ad838d07aa3192043c0a7011e00ec03080870072288c15981b300124f7c14780b903be0c3406a80a50992004479e92a71319029e03083cd0076018401c82b300da029c511803103664f7c147838f054a0b3c18680a504ae1dcc3b086ef0e5618c427b8bb309da152c53c83b50862318412a40fd81aa00447788f3d10fa263206acd651a3621f4682408785f2018601d808f056606bc0ef81b1043606cc14782ff010e) (q (ReplayFast.packedGroup 6 0x5820b3c013113903c60788a8a826f1b6416c8136813b004c95340918dbe415c04e8848811f02440474077873e0e8407a891f120201dc48d40ff8026243a07ac47908ee4322050c3a3073a0e7c07f408b80260eaa043c36f026d010e0508e310116016402180af010e2a9c0b740af96fe18cc36c82dd172a06bc14a8003141206c2043c0a11c62022c282804300b22dfc04386d3021e02ba068c10f0da62dfc5bb894d24be202a057c0130c3623e442784c907861bec2788b7704ad021e2828059154e004c0c3861b11f2316442784c907860f8c08e82568087022c0508e3100b22dfc15982af030e010c16a82dd0736064c31780868087004c02c82b3011603444be80a11c62072c00181430a62059c66c8e631d9205bc07a861b0a1602bc0fb893b13c6213c02183c282870abc15986d904be2d240a1829a82cf059c0c341e18c261d2c4c541cb80b20acc0c3808b014238c453a816b0327059c0b7ccd91d8603ac764416b94ea0acc3198b49027a0772075c01301d5059e00991e110e21fd40b087c71cb9022e00980a11c62022c02c816705aa05ac01586b1017229d40cf8187032622547628ec919b23b0c44883e9179905ae0b382d500b239c4665816f02d618cc433856b03e1059e02c8b7f02ce072c3588e71199605ac15987a903e105ae00986b100b2097c72a86d90c662dfc0c393610d0604f400a84f70b6a39bc396816b09b5072e0b380a11c6201640b7802b017229d40cf818703c6064e00991e110e2072c0098503283e33241898e6482df004c0508e3100b239c46658e750a0605bc0d781f70e5239ca0b7c01302dd059e00980a11c62016416e82db1ce239d4281816702df0acc0c386831ca9059e02c8b7f1015028602c80a102ce022c0b78187139a004c02c802f06ea20bc13983e303be092c0e5416f82ce2dfc36982b3021e25340b6d33523be05ba0b3c02f114e059c05e816c821f254400440a1805e18d404580590142059c0878ec91d3a3b1406d894b1d79043e02c808b0142059c0178193021e022c33d8e611cce396c06d8e6a8327022c05081870c6a252c0c940a180b20acc92f870101424f7a0c9c01300b21b84268808b11f213dc0c993a903a5059e12f8242817f0a540e4894a8117078405f808b047502fe0b38187017e01620f0c167030e01640f781cd8b4e05a616a81f081d32e341a182d50d35022e1dd8167030e016415a81690c6607840e6823901d23b2c66c8ec31d7a0fa423783c1109621740458bb71cf505b615981f9036103a60b48167030e01640b6863303c2195415a81cd01d105b602c8167030e0ad40b4816d039b07dc16982e3039905b60b3818702d218cc0f080c31d663a646698eab042a11bc90982be82d301640b48655139905a60b482611666113427e890482d30814042801322fa24120b3c05f00b205a432a816707761b8411c80e3040a01640b48167077608e4123865502da0a8c3b38a2119c1091e02c86e102ce0eec11c81690caa097c0718205010a004c8be824681d30814074816d82da3362074c01321ba03a20b4c16700b22ccc041823726ce030c6698eab14423aba0b3c05904ca059c0418b3282cf1b84132823b02ce05a402c857d1652025c599416780b202c416e816684cb08ec02c802f0d921954151801300b205a401786c90dc2038c41781df06ea0f8c0198a2504863b4476490dd1d8109866d78cd882d30e7c31a911682cf00bc31a805903ee02c48da816906de059a12fcb7f12a20b7436c8b95091e0a6a12ec0131cfe06e212bc21519a5092e5128b3a83b30dd40ec882e8493004c44a4239847208ee02c823b1d5219546d5800f19a908ee1d289cc847308ec0618238847f004c73e4239847e3ab4764839d0472004c3b881871d861cd48f0889f04923af422686e5077109265108cd8847f08fc758824780b21954464423f80b208fc3888238847f004c281823f1d5e0c4c669423f847e1dc40c3423f8026140c29283b9023a11341f1823f07023afa11fc0130c361cd48f08895109e235c44883bf18fa1a8c320423d80262cc211dc67700b24e7431989910e220e7420182610476334c755821508de249211dc39d08060984278892508de16c211ac01306bd016e20683f900b6008a0ebc0130c3503c6009889881d32e9c670405f80be03c40eb805903ee03a2119c6df044f03041204205840a36b2078c1d700be1b7c02c8b7f044e18bc0fb8acb019e08a44c584ad01e206b416a861925c508a69398da70e95017e0eb80c1004201645aa805f0c660b74858405f80b2273482b829d01821b7c42484c9044e061c019805f002611c202fc01300b2273482b80c10dbe2124264829d0066089c0c38021090616dc1af823304520f8c76683b500b610c475f805f06b508ce0098059139a415c06086df1092132414e8033044e061c01084830b6e0d7c44a91a104523b34138805f078108a644591990395089e0aa81d7824a22820aacb5300b102fe0aa80bf03ad055601888a1004200cc0eb800700061b244e684e523a2047425384070c1a10e42168154842b0f9c1f48eae83af242c4e6419f85b62e320c3cacf1cd1059e12e86c10cb5050e09e836d060616d209bc0bd08d102ee05d86db0b2e067c9ab81670795042e112826681e70ddc1b48358804300840198e308043008446789cc81d3) (ReplayFast.packedGroup 6 0x2e407f8194821703740b880f90166049405c857307a205840ca40dd829e03e40598125017a030406e8575135a3cb40d284a481bb053c07c81250182045c06e815b034a042c79681451c1d042e0b880b3024a0c7408589a11e4e36ec4c081271051042e0598125017205140858dd081bb049405c817502820634059812507a203740b8414182e2049405c8140822f05c407c80b3024a02e4060816302b6045a0b1c17101f202cc09280b902c6045e1e88117028305ac7da4117863a050408b4175824a0f44086817082c705c40a780f90166049405c81a502ea005c79681631e4d05d66e88e0f063a1fa44c041718222049450c414f822204940a78a1882c708944c1414f81f202cc09280c102e22684282810d07a2056c33d8f271e5a15d40a78a55020225bc355881d0406058a086c125021a26820b8c125017206340b8801702c505c607c80b3020205ae059850501f204941e885730496220c218886d155a0ed20b1c0f901660494060810d07a2056c5dd8e0a821b0bb405940f9822202cc0518125017202f480b8f1d1f5642ec28280f9021a30ca0a8c0171bbd050626c87eb10de217c13f4111822204943754111824a06ec0888125017a073c1e881370d7e195480f413784ee02ca088c125037604dc09281cf07a204440594137824a02f40e840b3824a03040598d4b01824c4a059c0c10006017409d80b31c8e3dc2059c0b3026d04fe060805d27be0acc0d88701023e2672059c0b301820fb2064c21b027d02ce060805d00061b240ff80c90282077c05941418182017400181ad035e086c142813f81420752059c0b31b22095c6c940b3818202cc12b8e788193000c060805d02761b245bf8b77017207fc1f1811d06ea132497490150a56030499c80b90182035c1f48d931a1a33cc39a82670a160324529413b815e0b740b5413781820f6a090d0c521821e2409082251c0600244e888f303e207bc188831d0ac2405c0238136824343143c490c1024227445b7876d11e6228480b81f103de012c1888561026f0d3c09f41218f120acc58883110396207c47981f081f303e41e8410d8092042c086867b218d03fe28280fe82171414083c57501fd03ee01881ba81eb06c410d828e81db132411d40d582ea00cc82840bb804e0162050c1f9048a2074422409f90a63d2a046c10700b1021e2c980d5111d01de01881b280d70cdc13a4057846a22240ec40418eee1a7c16040358c0e101c6f4402d817a00d4016925902ee088402e403591fa054417e88ff006a015c0204035806200d45b981ba806b02f464988fd02a20bf401a9259007718641094035944600c401a88fd053a023402083d1032600ec2b088a10a1e291442c885f111621c443c930f1e39015e05e8c93144600c42ca85610cee00d447e815105fa023436e804700f208dc04f80871482215c033839b060210949dd827d01f6015c03584150c520484450936300ed021e03c80351446105c05e8c9300621b741958151164e4964043817101421f4c05d862d0f3102ee11b8031132614c45ae8b79167e083415e409f80f202f464980310cee23f40a882fd011a04dc5b983d1084a0a8402b40418cee00d447e815105fa1b7419580bd0ee21dbc53184170eee1de415c804102c6011c03c8141060210942f9805708b60de413c870f0e460ce44be84030abd010619580bd027e04ec02585f302f609e43cf4035817a2f842cd8208805b02f401688d119261954076402d91fa054417e867706561b7464f87710ef2042c05d8777011a02f415c8655013e00d401d84570d3e110412d8a39053206b419d8465008218b40168799164d010645086550c6e03d432781fd060206dc9bc82d706e2264c161899b00822e12085c031057102ee1f880d50dba327c19581510e4250142b0808d07a21dc4150809f813e0b0203ec505042d01860308f2b04f600cc78f8bbf032602ec76b80c10122075c796884f155227a423783d080c300cc78f8bbf032603041578af303023c94030807d1e4e02447968aa908660f4414b80ab1b763c6c21d810a80fb0e6c0198f1f02de08c41c283d119d240fc23783e90862091a030cbbf032600cc78f80c105b2018403e8f2d09ee02442ea8f2702de0f420c0c6d701822124579862b03020b64674815306da1cc4166800f1b7509ee79386550b1d060616386d727da18ac06082af10920e6c18084e103fa06b413d8b0b091a060450b858d0cf909061c3838f055e1ea205dc0bb1e5a2fac79581f90af23c6c3c4837d03e222841de831d1ddd02ee370824107a217a405d42418dbe02e412042b58a460f42156d3850cb50a9e7f283e91a150a9696792d4854702e415642a1886208520b7c5e902dd0a7e64b805885330a9c4cb42978a462282009c01318110a460098ed2851f004c8ec428d80260c4a107c013041d0a1e0098906828f004c0a3418580260612140c0130f690436009810c84ff004c1e94277802626aa073c01301cd09c600983de84db004c244426780262dea132c01308450986009841084bf004c35c425780262892125c0130dc5091e0098a1e825f004c097424380264aa211dc01323d508e600991bc842f004c47c421580264722102c01323c107e6009919a83e3004c3ab41ef80261d520f1c0130d59072e009821683273ca40088d5082df1b7c09541618026)))) (q (q (ReplayFast.packedGroup 6 0x20ba003c23d1e55000e05e80c10006037402e86c9000e213400580b30082141c06080dd00ba00f40d781df000e028c05e807d01420274264811d07c6095c693409d8166002c04e8040814330f410b407d800e02cc05180bd0812000c06e813f05aa030402e8b7f070e00f492f80bd02d249440ee80f9008206bc0d8800b027602cc06880d911d61324626933b076a21bc1f1881d029204bc1a440418182037402e803d035e077c0058007000604ec36480b3014602e405e873b1f1a33fc0208f91027e03e4068925f1266056c7ca88b51a41010612b864707c60dd47c4403d8182037402e800700061b2405e884d0182037402e82b3053a002c00380b3014602f4020803d206e30f41334041a0523bc42688266807b0374060805d050a000c01e80c9035900f606e80c100ba0acc14e800b000e02f40ef82911a4d002e003800301ba030402e813b017a455c209400780060374060805d02761b2405c80bf001600f47fa8007036206bc10d81df0082047c3be8ff8808301f4003c0c101ba0174001813b001602e401e85f5017e02cc00382b31ffa09dc1218feb0aea005c80083171bb100f606080dd00ba2dfc01e8041050a0abc08340418082091407f80c101ba017464081b0808300f400580c101ba017405c8041050a1c045f84041818201745bf8003020e077415782410c3e0a5201ec00b017e037400180b905aa029401e81dd04462fc201ec00b0172030406e805d00061b2401e804101420b541c580b302762dfc05f8b7701fe0914362820523f221c418e8fff1ff6257c7fb8a8b0d6e1cd4357870516e1029600580b9007a02cc05f80ff014a091413b91f9063a3fb2052c07d053a002c05c80dd0006010405980bf15ee042c13b8fe88143030406e805d0172002c05f865517e101f603e80dd05aa03fc00180c100ba06c414a821b0c3e02840ee407d81ba03fc060805d06220a2407a4041801602fc00180dd0182017409d80b901a223ac5f8403d8182037402e80a5007a05a409f403d807a02e400580bf0166010411e8fde80831b7405f80c101ba01745bf800300fa0a7414282af020e042c0d681db03aa187402080f28217002c05f80c101ba017400186c90172077c1488ee2820f000c181839b035a09bc0ea407d81ba02fc05280c100ba1b7405981af052a072413b807c814b030402e8b7f051206aa03ec00b0172252c685801112e900f606080dd00ba000c36480b9001602cc05f882f06ea03e40ce81df07c6092413b88911fd24c447f2400b817e030406e805d014a00f431a882f06ea077c1f1807d0016004408382570216368436e8c9f06ae3672085c07d01fe18ec05941078182037402e800b002202cc03e8507014a000c3648d9901e202ca005c0b300fa037405f803d06ea0f8c060805d105e077c31a80a501fe000c364800b020e18ec7ba819d04ee3d82083c2570c760d5c7be91171eed01f601e807d01ba030402e80bf000604ec05982771ece073c482407d8166000c06e80c100ba04ec01e80bf105e077c1ba83e30d9200446cd827706ae36340ad8d9e807b092405280bf01664684448807d0a0e041c11e80b3017e042c08680c1017e02cc10b8277046a329c088815b0079044605f84c9023a0f8c1dc84310182037402e80030d92005c7aa89991ead042e0038317040a09dc438915d15163d42083c0b300fa141c052810b0222041c078916c8223041c7ae410d9c6e03c46e0410b816608f405f407d80060374060805d027601f4080c41b1eb501f605f80b30cfe0f8c08e84c900f9029600180dd0182017409d86c916fe02fc5bb80ff016604fc15993df01f2034405282d524be19540d884c9189a04bc10d842f076a206c41083e3234247b433f82fa817f03fc00180dd0182017409d86c90166028c05c80bf027e0acc07c82d502d2497c09782191036468408080111e9e18ec7a641019f9e3f244eb920e817f000c06e80c100ba04ec05980a3017202fc76d8fd31fa2134c11f82431f9215cc2ba86350682252c7ea40bf817e000c06e80c100ba04ec05980a3098102fe059850700060374060805d01461b240fc8205042e207443888d713ca12ec4418561017e0a2c14481011e9e3d2c7a38f430cf64d6c63e40bf81fe030406e805d0166028c0d881af0682086c0e5831102023d3c36e80be8203004437940ff80060374060805d027602cc05180b901fe43dc7db850702021ef410b41018166028c79780c101ba017409f81690022086207fc0c1016602e409b80ff0202056c0b08fba8203030406e805d000604ec05980b901a2058476c8fc51f86140c07840d18566034207fc13700060374060805d0d9203fc87f910b039e096207fc13701fe000c06e80c100ba04ec3648b7f16ee02cc08091051e62141c078821722061324052410180060374060805d027620bc1ba81df07c6040412b8bde820303e406e837507c6030402e882f03be04dc887815b06ae2ac207cc0c101ba03e402e40ff80060374060805d0d9202e47df8fb91f7620bc1ba815b03be0f8c1ab8fc081f3073409f40dd81ba04940da40dd824a02f406e8eef02a202e409280bd01ba3e0c07c81110166040407f83d08203040480c40ff817a044409280dd203202e47c1918b0165037609280b902e203741e8810d02d6063206ec10b01ba05c407c80b3024a) (q (ReplayFast.packedGroup 6 0x1ec0188019011a005c00f90b4802f01fc033807b011a1b5c08884dd177e07e44e18031002e1adc020852308f20d1c5b581e307c613dc3c383b50fca1c9c31983d1088a3eca020c06700f601fc04681d7239a00c4061801f00822284048905705560abc5c981ab02ee09ac13180ab1c01023600c807f03ae4734033807b0062005c1d1808d01463a9485b911f034a03fc70f82632221028e00b806700f601fc00c808d0062028c85a8ea101fe233c88640a3802e019c03d807f011a030c0fc89c3046a22240eb884f177e1adc05c80a30c82033439a846f221e03fc0c340a38d6e0f8c1f483b50862132c10d81ad03be06e405140cd97320efa05cc6b7046a222c44481d7239a00c402088a10e6a097432081df07c609a41da919103550236046847904be3592046c019011a11e412f8d60811b07e44e18235111211e41a38b6b0d6e078c1f186ff076a190c21881df1582132a03fc06700f6005c061801900fe075474c407f83ae0e8c01890ad034a384400c90f3239a098c07f90ec80cf005c061801900ce01de00c80b880cf43cc0f58d56802f030c878801700ce303c03d40678032447401890b302a203fc70c83092215005e06190f11d3e006488e83470a460f8c8858a951e6e005c70c403f96fe03740798172803b007c0bb801d003237940b5800900b10076525832500ce1b6c5bf80df043a0e6c91782531571006600c801d003e03a401f8bbf0d7900fe00c801d003e03a40aa8027008a058a00ec019177e00240ce4019824a006400f801d021603f41e8401d8032007c09280eb0032007c0b7812518310066092803f0032023407540198186006401f8125003a01dc06681b70dbe135c03f810d146d03365c983d10696405a03fc6df00ee0b6c015813b0e7e054a00cc01900fe0b6c06a407f80fe2fc4482803f01ee0074124810b234204a40fe80cc81ab1b7c24d813b01a903de00c86df01ee01fc29340f796fe052a00cc07f0032415c09283c700c10066092807f1dc2049400e80191bde005c101407f824a01fc32a82a502a2016203fc03f024a01fc075c10b07a101fe061803f00fe017c1d181a480ff007436f807f028e44ea03fc07f003a1b7c03b814706fa44f201fc0c300fe049400e807702de03ac07b805f022a00fc5c9837d2189045602f816f00fe007403b8e2b06fa38b207bc16f024a03dc07ec16f024a020c01f926c81d7014c06180eb00a619e4092804d100203f480e821101ef03fc60c40eb80be01fc00e86df00ee04ac3ed837d03d900fe07b8083007d01fe061811b003e057c03f801d0dbe0e8c6ab90f701d643c426a862f1f6e18a428586790baa43b2075c07f00ee43e43c4801d0dbe03ac132825f051a3edc15d847909ee045402f411b80fe046c15e415f8236057c6a1811b00fe060a0afc07f0bf6007c03f80e90f7243d203fc01d0d3201fc03d414b8c5e07dc56593670d26033a08dc69902360072085c233003b049400e403f80b200fc0a8801f036e05f42bf8077165215ec0a5403f8176016436f807705b600fc0b8401d803a073400f8077021603a45cf8097070e0f9201fc01f0dbe01dc01984d705b6057c08a803f05460ac40a9817b159a0cb2085c3a3003a02ec0e6810b00b106de03b849e81ab01dc1f2408d811a1b7c06a8199864e066a06ac6df03322dfc01d401f973a0b742758143017500760198f1f0966007c00e80d4803f00cc78f81b70caa007c0cf41098aa204220f0cd8d1b160a446c3407783c201dc019859316ae0a920f0c1ef00ee0782101c1e91e09078602c80bb03c107f61538f6719e203ac7b0407783de07fc03b41ef83fa07bc0ffc0dd044107f607d81ef80522d5c936814f80b202ec0a741e181b2149a01bc479049e00da0ecc0c30b8907566ab855d21e5074623c81f91386097c3d28d7081532d7c00b80a8839f03249b341cd806601aa0e5c2250879053e1d1814e81fb162c07e41c780663c7c01989de836f00cc0e341b3a59a34b20d5c3d11bca2e4a0d2c0270215057e4b1851d02bd067e0198125217506264b18188833b0494936419b85aa03420cac06b032302140b08bf08017343c0058d10831f00cc04241698c12184c0b4418d873a00320c5c4ad0d8d06066c3821f1b1104867a28e34819303240fb862f019e25dc0f092e2819303249c289771315000e00181208207000c081417b80062a8a053c003014d037e00180de82eb000c0cf41438006050a048c003012103a600180e882e3000c0cd4115800604520b5c003031505a6001849c825b000c09641478006051a0b1c00304a1057e0018bfa82b7000c1d640ef800603ba0a8c00322c1053e001847a8293000c858414580062cba0a0c0030ad104fe0018c1c8277000c7494137800608ba097c003031d049e0018ac2822f000c17041138006282a004c003001104460018848821b000c5a5410b8006469a083c00314d90416001873c81ff000c17a40f980064d5a07ac003268103ce0018c9281bb000c92c40d980060642006c00300190346001829a819307d431782ac81831cdc2b9815e817f000c38440bd8d9a044a05ccbbf0a1102ce01883d08087017c02140a580060a4a051cd63177e355a020c0412159028602e8f6b00163db204ec4d10eb101f600e807a807b00f47f84041977e064a01ec05d1fb23fbc005c375020a) (ReplayFast.packedGroup 6 0x56026839d005e096478087c3009e004400a404f9ab609dc68d40238732008a026c0310369012e7e28fc3283e3b62011c003081a023c011404183ae213c6e88a8f23ea1584076401b8006006c02e80868037006c03540058c42189c002801f05aa04fa010c651157601941dc401f96fe1c041578172803712fc00d814d0042007a01cc655004b002400b81ce8043054412a8655089200446bf831519a9006e00480030036035a00fc031003d006e018801b003e005c080401b8062007c25f80250042006c027818d0056085c283929e804b008400d804f00720634015820510e24cec76e402180423d642648021004a13347a04025a3ea01aa010c4c909a2133c6c0912d23ea003c71b401f9e3e00c44ef401ba4ba002498e801f097e00c40108025215e351c78f90cf00362e4c1aa8196804b000c07f806b0092113c8fa89610581008600180d6803f020c035401d86220a3a00dc575063a0272009c003024a004c02e81b280270074092801b0042004c00e801b003e35e45bf8d83004e18e40048d810e921cd40eb91ed004a02dc68f8c2719dd00960018d830a6234242838883125a4b0468f401f803a006c00f8d8d0012362c11f84d119e1007e0138013003a007c0128d29016e012c689818d04c235d2012c277011635d200fd13f0039004e001801d024a006c00f805d1aa6351c009800300ba0f441ce816104ee06fa00fc01d024a006c00f80219aa60f446a380211a8a0104012918b1a0501060c6804b0e323462010cd53050200240c9401f803a006c013801f0d9235f200fc027003e1b246cd401f804e008438c801f016e0b6c53a8d248043009c3648d86803f009c45a87192316000c67f8d15005a344406d8d04803b000c092801b1a9635ec6c280031b2a000c237805d03ae08e442793051a1a02dc16d8d230aee365c06e821d164203d200dc0c3024a006c07f8d44803703fc6a3800301fe352c02683a123560584681401399d2004c6a2401982f20fe43a083b505de1a4432c40178006017416e8143015d005679982771de1000e00b801f02a6126c001862f0039000e36f801b000607a411383d080070494020801f02a60c44502801f0936000c5df82b30339000e4508021003e1b7c0c98003037615b40b84003914208d44458015008200845c9801f09360a740a980170032016402a800280b300845c9801900e2024409a401580422e4c00f8153062208d41028015111623cc02c878903e1016600f849b053a054c00b8d5300ab18ac0a480bd0e661b9c0c94041808215bc15e4041803242d40108b930036082c5df8193012201f478d4021803e054c188801b024e379407c805f09ee2764554820a803f008403b801f033900ce01886ea804301dc07d801f802e006400f804100b2034c02a8137004201fc0ae40218066008202ac2d50596005c00f804100b2034c1cd82b100c200ce00f82cb0452005c020805901a602ec16a84d50dbe18bc00c803300a9018600f82cb05aa005c020805901a60e6c1588021803e0b2c00b804100b2034c05d82d509aa18bc033401b80c2005c00d862f0041018600d801f0036005c020805901a60064030815d028a01fe07f867c80c3005c00d82cb0082016406980bb05aa135436f862f003200cc114807f00ab015406c80610402023405a80930312208c022804d091606a2049c0190ada05dc33e408d802e00641fd8659076901fe00d8041029d011604a8099008a2cf2033c2290dbe005c00c80610402019c0b489dc80cf00cc80e8401094212bc304809315690186067818b0cbd010600b801903ee043c06481ac8043054c24d801d853e0aac247401b803600cc08c401b8592071a00bc077018600cc030801b0082005c1d19129003a069402f401d8066007c8978019225601d412780591b6600fc898401b80c2010400b80190066019c02f8059003e006c894912b225e388c112824f1b6630ac898801d2249006e0198061003e010400b806700be016400c801b1c66048471a8e39049e36cc71d801d004238ba033c041002e0064019806700fe44a489591311c4637945ec912480ff005c00d803307ad019e03083a301fe040c030801f0082005c019807f00ce44bc81785832249019e00b803300ce15dc063407f803200cc03f8067063a23c48b48e3927fe457a033c0190066019a03fd12f12ca40ba033d0412086072c6f14061802e067c01981251669010600b803321d600cc4894021886a209200bc6df0082018402c8019002e2efc08884e103a5005e0308067004211e400b80c303ae051c115884f09ee0f0407c815880cf010400f8061002e030c00c8067177e01fa033c061002e030c033801900ff017c12784790669019e030801702221324033805f120a02a4127837d04e20a0a033c04100c2016400b80190746017c5bf856f049e19f48fc8629062204b40cd81c90765018603b804107460694548404180ce06ec03f801700320234033804120ae01840518b9301220e0a051c6df27f6213c3a881ab13a6079c2b0843118aa0ed427b8132811b019c06180410dc2005c4508479049e00649fd81f904560614427881d09ee0f042eb83e3011a4304291811d076a081c1e88aeb1f6502361a982250d6e0f4485f8a951c1101fe03392cf00f5019e00b8031034601ea020c12503262efc0dd401780ce))) (q (ReplayFast.packedGroup 6 0x233c0594009800200ca003c00d0012001c318800504e60064011400d800a0004014803100120414006800f000a026c004400f805200c400280010012001c2558b930c62013c036829d005200c400280010326081444f800b00220aa2005c0290062001400083ae801300240148031000a00043754009800600540148031000a000400488a10036001c32a804906aa113c54a91f507c62584160800b001e06b410d8a2e801f0014000806900dd002e4a780ac8013000c00d8009001e001401491f5152a13241f1803100021fbc4a9800a801f000c002802900620004029815b00823ec2004c005000200a40ad803117c6000c0138004800f00a4003801b000a00040188009020a003c0c9805b002604c40de8015006200044508b6f043606c40d6829d03be0a443c640138002016c0188193020a055c0fc8205103a227c00a8031000222842eb821b036206b4037829d03be0044873829121d1004600a8031000208949938bd51c11003e018801b00020414006c0cb0dd500260048005000e006c00683b507720fdc00185c309dd00360028007003610c40018031000202cc10a800d11420b9408380c0801b005400080b308ee237a005c00300620004791400780060014000807b00624c540188001000e08f46a940078062000400880068003000c02e800900060174000800d003600bc0078151003a075c0b387c50f62007c01f804300720e1c1c5802d0016004c0d685db00de0084091832706c600ac0b284790101004e00a821b126e14e4422400b8006007402e81af002606c2000c00300760f8c0078047003a00bc00081dd02a2017401281db006a050412281df0d92012432a8017007e044c021829d006e0054001801d00ba075c8fc91ed007a0114008800b009634ac6948c251a45012e8e687c50ebd0116001801514ae47fc050403d802a06046908011063a3da201bc037003500ee001800f003a00bc000815100ba076c0ef86c900920dd41da801b00c606c414e8017008600de29181d703c2213c3e28036806b1514a08811c805f00540078151003a04b4021402d8006182401a402b849e0052012c015000601740a89371043600941278042804b2c1400a400f8006007402e800f003602c400b818f00a202a40128904801f000c0138003002a007402e8bf1010a00ac5e2818d0152014401289050c661a5c062800f048a0c0c0b387b1108a086c053808914850096001805d047a015c00d401d80060e7400e81a505b600940ca402782c20212012c003002a01741ce801d0206069416d80ff05aa00ec00480e515fe005c01386c9077618d4417813900b207041818045055e11ac0d8821b004a00f4147802d063a22e4690402d9bb63fec4a18fec804b000c00e801700ba0e740d282d50076002431a8059004e20bc0ef837507c61b2415d8003010a2414054850704ae0d5c5c3401d8006017400e882f03e607d416a804307360abc0d8821b16de005200ec2db0006006c02e82d5003e0642009c0150436069c00e80a4801f0e1c08b810901dd001606192f9009600b400a8013002e009402a802f000a35c46ba8d07117e141c6bb8571184a0e4c437835d08760c7465b804d1a39001600a802f00aa009400b801300223d247a68edb117e3d3c2b88c25001e21bc6df835d000a1f0c18e8ef2805f01540128017002600bc013801b0086275c143405580060fb2012c0150006005c009802b004a45048a180db228a1d3c1079033009a389a012cbc50b8a005c0ba8013004a453c8a98f4d0b46005c2218c2722aa290481c402582ea027c00a820510e20b6c0158013004a3d2445f8f4f0e9e083c7798dbf009b00143e14025802a507c268801b04ce039c14e83110149004e0018025002e004c899913b040a21c47a1804d02ea44e402a941f003501360018f4322663f2c28380f1001244e2009c013003600bc026401380060eec0128017074207e412485012342004c0078037008606940708e2b2456389a01bc0370029004e00a83bb002e35bc00981d10085013605f8a90805b4be4016804c80ab000c20b801716fe05b40178635227644e489a8f4309a209b439a8249042e099c09e8b8b11220f84283829d0e0a07941998fca809b08b41a8402d80964be40268015000600b4819801703fe450c2c19144809b4be4025804d26ce08dc548404da5f2012c00b8009009a027a01dcb7f023e0abc01d404d952200fc001802d1522025c14e805500f2077c2058b0903b2005411d84d119da3d3c7a68647063a013202acc3d206a099c81c404d81ce006a016ca91081600b2006c39f005e0032016c00300f207cc11b937126ce011c0168009002e2e7c00284170e920b540cc8327034a00340fd8623025e00bc0e18b4f0a622c0c5ad837b0abe01cc0bf845a809703ec97c401580060f6c126801500360154018804d0096228415a8015003601540258031114207140188655152a0e9c85a404f873a19e437680e28097015400a801b02c20814438800916fe005c025802b05b6044c157863f0c3e034402781ad014e0dac181404f96fe069c49c404d80ea01541ce805f00c2040c0278d1b19d615cc121804c80c301540188d4280bf01540088031073a3c6c0d2868880b303cc2f18b7f01ba0e6a02ac0150d320f7200ac699002a00a2027ccd101fe356a026c0091ac5) (q (ReplayFast.packedGroup 1 0xc967800080070014001805c800b0684000c0050052002400a802900620014000800d0036041c4508655000e02cc18a800a801b00140148001000e) (ReplayFast.packedGroup 0 0x24a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40466 : (runProg 6 (evenMask 217) (s40466,get4 s40466 0) p40466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40466 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7397,(R u65 Z24 65)⟩,⟨(R Z1036 u68 68),Z4973,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1866 u68 68),(R Z6206 u74 74),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2466 48),(R Z6959 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3741,Z7533,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5091,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,Z6541,Z2010,Z2010⟩,⟨Z2750,Z7082,Z2750,Z2750⟩⟩,⟨⟨Z591,Z4020,(R Z7655 u85 85),Z591⟩,⟨(R u96 Z1445 96),Z5267,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,(R Z6765 u68 68),Z2202,Z2202⟩,⟨Z3006,(R Z7200 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z767,Z4821,Z7848,Z767⟩,⟨(R u32 Z1633 32),Z5744,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2327,(R Z6853 u68 68),Z2327,Z2327⟩,⟨(R (R u126 Z3207 126) u128 128),Z7293,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3524,Z7422,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨Z1905,Z6298,Z1905,Z1905⟩,⟨(R u113 Z2513 113),(R Z6981 u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3794,Z7555,Z360⟩,⟨Z1327,Z5141,Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z6630,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2783 u114 114),(R Z7113 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z648,Z4404,(R Z7681 u85 85),Z648⟩,⟨(R Z1489 u25 25),Z5332,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2230,(R Z6785 u68 68),Z2230,Z2230⟩,⟨Z3043,(R Z7219 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z883,Z4894,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2343,(R Z6882 u68 68),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7313,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3619,Z7455,Z159⟩,⟨(R Z1146 u85 85),Z5021,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1948,Z6351,Z1948,Z1948⟩,⟨(R (R Z2649 u50 50) u51 51),Z7015,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3829,Z7592,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1370,Z5195,Z1370,Z1370⟩,⟨Z2131,(R Z6726 u68 68),Z2131,Z2131⟩,⟨Z2879,Z7150,Z2879,Z2879⟩⟩,⟨⟨Z670,Z4753,Z7749,Z670⟩,⟨(R u96 Z1548 96),Z5495,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),(R Z6805 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,(R Z7248 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z967,Z4927,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6026 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),(R Z6908 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R Z7338 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z282,Z3668,(R Z7504 u85 85),Z282⟩,⟨(R (R Z1200 u85 85) u119 119),Z5060,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1970,Z6411,Z1970,Z1970⟩,⟨Z2681,(R Z7045 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3860,Z7615,(R (R Z538 u3 3) u9 9)⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2167,(R Z6747 u68 68),Z2167,Z2167⟩,⟨Z2946,(R Z7181 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z721,Z4776,Z7775,Z721⟩,⟨(R u32 Z1580 32),Z5577,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,(R (R Z6824 u68 68) u85 85),Z2295,Z2295⟩,⟨(R u126 Z3135 126),(R Z7266 u74 74),(R u126 Z3135 126),(R u126 Z3135 126)⟩⟩,⟨⟨Z992,Z4945,Z992,Z992⟩,⟨Z1817,Z6134,Z1817,Z1817⟩,⟨(R u112 Z2428 112),(R Z6934 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z7368,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3501,Z7402,(R u65 Z30 65)⟩,⟨(R Z1040 u68 68),Z4978,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1870 u68 68),(R Z6223 u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2474 112),Z6965,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z340,Z3760,Z7539,Z340⟩,⟨(R u89 Z1286 89),Z5098,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2021,Z6562,Z2021,Z2021⟩,⟨(R Z2758 u62 62),Z7087,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4068,(R Z7660 u85 85),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1452 96),Z5280,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,(R Z6770 u68 68),Z2208,Z2208⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7205 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z773,Z4839,Z773,Z773⟩,⟨(R u96 Z1644 96),Z5810,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,(R Z6858 u68 68),Z2331,Z2331⟩,⟨(R u55 Z3222 55),Z7298,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R Z7431 u85 85),(R u65 Z127 65)⟩,⟨Z1116,Z5004,Z1116,Z1116⟩,⟨Z1919,Z6311,Z1919,Z1919⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6995,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z379,Z3810,Z7564,Z379⟩,⟨Z1333,Z5145,Z1333,Z1333⟩,⟨(R u112 Z2070 112),(R Z6713 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2803 55),Z7128,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z653,Z4632,Z7735,Z653⟩,⟨(R u89 Z1505 89),Z5368,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2235,(R Z6791 u68 68),Z2235,Z2235⟩,⟨Z3047,(R Z7224 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4905,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u2 Z1727 2),(R Z5974 u68 68),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2347,Z6891,Z2347,Z2347⟩,⟨Z3320,Z7319,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3644,Z7476,(R u65 Z227 65)⟩,⟨Z1160,Z5032,Z1160,Z1160⟩,⟨Z1954,Z6363,Z1954,Z1954⟩,⟨Z2660,Z7020,Z2660,Z2660⟩⟩,⟨⟨(R u2 Z473 2),Z3842,Z7597,(R u2 Z473 2)⟩,⟨Z1380,Z5199,Z1380,Z1380⟩,⟨Z2136,(R (R Z6731 u68 68) u74 74),Z2136,Z2136⟩,⟨(R (R Z2891 u119 119) u128 128),Z7156,(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩⟩,⟨⟨Z678,Z4759,Z7757,Z678⟩,⟨(R u126 (R u96 Z1558 96) 126),Z5534,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨(R u48 Z2261 48),(R Z6810 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3100 u128 128),(R Z7252 u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z971,Z4931,Z971,Z971⟩,⟨Z1797,Z6038,Z1797,Z1797⟩,⟨(R u112 Z2389 112),(R Z6914 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,Z7353,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z293,Z3677,(R Z7510 u85 85),Z293⟩,⟨(R u32 Z1216 32),Z5064,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1976,Z6446,Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R Z7050 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,Z3864,Z7625,Z559⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2179,(R (R Z6751 u68 68) u74 74),Z2179,Z2179⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7186 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z736,Z4783,Z7789,Z736⟩,⟨(R u96 Z1600 96),Z5603,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2306,(R Z6839 u68 68),Z2306,Z2306⟩,⟨Z3146,(R Z7271 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z999,Z4949,Z999,Z999⟩,⟨Z1828,(R Z6170 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2432 112),Z6940,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,Z7374,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3510,Z7406,(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4985,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1885,(R Z6246 u85 85),Z1885,Z1885⟩,⟨(R u112 Z2480 112),(R Z6972 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z348,Z3764,Z7545,Z348⟩,⟨(R u89 Z1299 89),Z5110,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2027 u119 119),Z6578,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2763,Z7093,Z2763,Z2763⟩⟩,⟨⟨Z628,Z4124,(R Z7665 u85 85),Z628⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨Z2218,(R Z6774 u68 68),Z2218,Z2218⟩,⟨Z3029,(R Z7209 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4854,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,(R Z6863 u68 68),Z2335,Z2335⟩,⟨Z3234,Z7304,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3595,Z7445,(R Z139 u68 68)⟩,⟨Z1134,Z5012,Z1134,Z1134⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z7002,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z403,Z3818,(R Z7570 u85 85),Z403⟩,⟨(R u89 Z1340 89),Z5160,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2076 112),(R Z6717 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7135,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z659,Z4708,Z7740,Z659⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,(R Z6796 u68 68),Z2239,Z2239⟩,⟨Z3051,(R (R Z7229 u74 74) u85 85),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4913,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1759 u114 114),(R Z5990 u68 68),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2352 48),Z6895,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z7325,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3651,Z7492,(R Z244 u85 85)⟩,⟨(R u55 Z1167 55),Z5042,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1958,Z6373,Z1958,Z1958⟩,⟨Z2671,Z7030,Z2671,Z2671⟩⟩,⟨⟨Z512,Z3848,Z7602,Z512⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2146,(R (R Z6736 u68 68) u85 85),Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z7172,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z693,Z4763,Z7762,Z693⟩,⟨Z1572,Z5543,Z1572,Z1572⟩,⟨(R u112 Z2275 112),(R Z6815 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,(R Z7257 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z981,Z4936,Z981,Z981⟩,⟨Z1801,(R Z6054 u85 85),Z1801,Z1801⟩,⟨(R u48 Z2403 48),Z6919,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,Z7359,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3703,Z7524,(R Z298 u66 66)⟩,⟨(R u96 Z1232 96),Z5068,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R Z6470 u85 85),Z1990,Z1990⟩,⟨(R u49 Z2698 49),Z7061,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z563,Z3869,(R Z7646 u85 85),Z563⟩,⟨(R u32 Z1420 32),Z5258,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2186 u74 74),(R (R Z6756 u68 68) u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 Z2979 126),(R (R Z7190 u74 74) u85 85),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z740,Z4802,Z7798,Z740⟩,⟨(R u96 Z1604 96),Z5702,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,(R Z6843 u68 68),Z2312,Z2312⟩,⟨(R u126 Z3189 126),(R Z7276 u74 74),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1015,Z4958,Z1015,Z1015⟩,⟨Z1843,(R Z6178 u74 74),Z1843,Z1843⟩,⟨(R u112 Z2436 112),(R Z6947 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7378,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3517,Z7414,(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4993,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6282,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z6976 u85 85),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z352,Z3771,Z7550,Z352⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5133,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u48 Z2045 48),Z6602,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u126 Z2774 126),(R Z7108 u85 85),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4212,(R Z7671 u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨Z1480,Z5304,Z1480,Z1480⟩,⟨Z2226,(R Z6780 u68 68),Z2226,Z2226⟩,⟨Z3034,(R Z7214 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4871,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5895,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2339,(R Z6871 u68 68),Z2339,Z2339⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7308 u85 85),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3615,Z7451,(R u2 Z155 2)⟩,⟨(R Z1142 u85 85),Z5016,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1932,Z6342,Z1932,Z1932⟩,⟨Z2628,Z7007,Z2628,Z2628⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3823,(R Z7577 u85 85),(R u89 (R u65 Z446 65) 89)⟩,⟨(R Z1359 u74 74),Z5183,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6722 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u55 Z2843 55),Z7142,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z666,Z4743,Z7745,Z666⟩,⟨(R u32 Z1531 32),Z5420,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),(R Z6800 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,(R (R Z7233 u74 74) u85 85),Z3061,Z3061⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4923,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6006 u68 68),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2375 112),(R Z6903 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,(R Z7334 u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3661,Z7499,Z261⟩,⟨(R (R Z1196 u85 85) u119 119),Z5055,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1963,Z6391,Z1963,Z1963⟩,⟨(R Z2675 u114 114),(R Z7040 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z531,Z3856,Z7607,Z531⟩,⟨(R u89 Z1399 89),Z5224,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2161,(R Z6741 u68 68),Z2161,Z2161⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7176 u74 74) u85 85),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z706,Z4768,Z7770,Z706⟩,⟨(R u32 Z1576 32),Z5563,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R (R Z6820 u68 68) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3130 u57 57) u62 62),(R Z7262 u74 74),(R (R Z3130 u57 57) u62 62),(R (R Z3130 u57 57) u62 62)⟩⟩,⟨⟨(R Z985 u81 81),Z4941,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1812,Z6110,Z1812,Z1812⟩,⟨(R u48 Z2407 48),Z6930,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,Z7363,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z309,Z3710,Z7529,Z309⟩,⟨(R u96 Z1241 96),Z5077,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u55 Z1996 55),Z6533,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2713 113),Z7069,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z574,Z3875,(R Z7651 u85 85),Z574⟩,⟨(R u32 Z1431 32),Z5262,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,(R (R Z6761 u68 68) u74 74),Z2192,Z2192⟩,⟨(R u126 Z2991 126),(R Z7195 u74 74),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z748,Z4812,Z7816,Z748⟩,⟨(R u96 Z1608 96),Z5732,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2316,(R Z6848 u68 68),Z2316,Z2316⟩,⟨(R u126 Z3193 126),(R Z7285 u74 74),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z1022,Z4969,Z1022,Z1022⟩,⟨Z1847,(R Z6195 u74 74),Z1847,Z1847⟩,⟨(R u48 Z2459 48),Z6952,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z7398,(R u65 Z25 65)⟩,⟨Z1037,Z4974,Z1037,Z1037⟩,⟨(R Z1867 u68 68),(R Z6210 u74 74),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2471 48),Z6961,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z333,Z3756,Z7534,Z333⟩,⟨(R u89 Z1281 89),Z5094,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2014,Z6542,Z2014,Z2014⟩,⟨(R (R Z2755 u50 50) u62 62),(R Z7083 u85 85),(R (R Z2755 u50 50) u62 62),(R (R Z2755 u50 50) u62 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4032,(R Z7657 u85 85),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1446 96),Z5268,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R Z6766 u68 68),Z2203,Z2203⟩,⟨Z3009,(R Z7201 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z768,Z4822,Z7852,Z768⟩,⟨(R u32 Z1635 32),Z5746,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2328,(R Z6854 u68 68),Z2328,Z2328⟩,⟨(R (R u126 Z3208 126) u128 128),Z7294,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z61 2),Z3525,(R Z7424 u85 85),(R u2 Z61 2)⟩,⟨Z1104,Z4999,Z1104,Z1104⟩,⟨Z1911,(R Z6302 u85 85),Z1911,Z1911⟩,⟨(R u113 Z2515 113),Z6992,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3795,Z7556,Z366⟩,⟨(R Z1328 u25 25),Z5142,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2064 112),Z6646,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2795 55),(R Z7115 u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z650,Z4536,(R Z7686 u85 85),Z650⟩,⟨(R u89 Z1498 89),Z5342,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2231,(R Z6786 u68 68),Z2231,Z2231⟩,⟨Z3044,(R Z7220 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u2 Z895 2),Z4897,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5962 u68 68) u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2344,(R Z6883 u68 68),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7314,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3620,Z7456,Z160⟩,⟨Z1147,Z5029,Z1147,Z1147⟩,⟨Z1950,(R Z6354 u85 85),Z1950,Z1950⟩,⟨(R (R Z2650 u50 50) u51 51),Z7016,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u2 Z470 2),Z3830,Z7594,(R u2 Z470 2)⟩,⟨Z1377,Z5196,Z1377,Z1377⟩,⟨Z2133,(R Z6728 u68 68),Z2133,Z2133⟩,⟨(R (R Z2887 u119 119) u128 128),Z7152,(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩⟩,⟨⟨Z671,Z4755,Z7752,Z671⟩,⟨(R u126 (R u96 Z1549 96) 126),Z5499,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u48 Z2255 48),(R (R Z6806 u68 68) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3082,(R Z7249 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z968,Z4928,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6909 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3385,(R Z7340 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z283,Z3670,(R Z7505 u85 85),Z283⟩,⟨(R u32 Z1209 32),Z5061,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z6414,Z1971,Z1971⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7046 u74 74),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z551,Z3861,Z7616,Z551⟩,⟨Z1404,Z5231,Z1404,Z1404⟩,⟨Z2168,(R (R Z6748 u68 68) u74 74),Z2168,Z2168⟩,⟨Z2962,(R Z7182 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z723 u74 74),Z4778,Z7781,(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5580,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2300,(R (R Z6826 u68 68) u85 85),Z2300,Z2300⟩,⟨(R u126 Z3140 126),(R Z7267 u74 74),(R u126 Z3140 126),(R u126 Z3140 126)⟩⟩,⟨⟨Z993,Z4946,Z993,Z993⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u112 Z2429 112),Z6937,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7370,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3503,Z7403,(R u65 Z32 65)⟩,⟨(R Z1041 u68 68),Z4979,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1871,(R Z6226 u74 74),Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6966,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z342,Z3761,Z7540,Z342⟩,⟨(R u89 Z1290 89),Z5101,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2024 u119 119),Z6570,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2759 u50 50) u62 62),Z7088,(R (R Z2759 u50 50) u62 62),(R (R Z2759 u50 50) u62 62)⟩⟩,⟨⟨Z618,Z4076,(R Z7661 u85 85),Z618⟩,⟨(R u96 Z1456 96),Z5281,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,(R Z6771 u68 68),Z2209,Z2209⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7206 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4843,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5851,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,(R Z6860 u68 68),Z2332,Z2332⟩,⟨(R u55 Z3226 55),Z7299,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7432 u85 85),(R u65 Z128 65)⟩,⟨Z1119,Z5006,Z1119,Z1119⟩,⟨Z1920,Z6313,Z1920,Z1920⟩,⟨(R u113 Z2603 113),Z6999,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z382,Z3813,Z7566,Z382⟩,⟨(R u89 Z1335 89),Z5147,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2071 112),(R (R Z6714 u68 68) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 Z2807 55),Z7129,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z654,Z4652,Z7736,Z654⟩,⟨(R u89 Z1511 89),Z5373,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2236,(R Z6792 u68 68),Z2236,Z2236⟩,⟨Z3048,(R Z7225 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4907,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u2 Z1730 2),(R Z5977 u68 68),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2348,Z6892,Z2348,Z2348⟩,⟨Z3322,Z7322,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3645,Z7481,(R u65 Z231 65)⟩,⟨(R u55 Z1161 55),Z5033,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1955,Z6365,Z1955,Z1955⟩,⟨Z2661,Z7021,Z2661,Z2661⟩⟩,⟨⟨(R u2 Z474 2),Z3843,Z7598,(R u2 Z474 2)⟩,⟨(R u89 Z1388 89),Z5202,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2138,(R Z6732 u68 68),Z2138,Z2138⟩,⟨(R Z2892 u128 128),Z7157,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z679,Z4760,Z7758,Z679⟩,⟨(R u96 Z1559 96),Z5537,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),(R Z6811 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3101 u128 128),(R Z7254 u74 74),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z972,Z4932,Z972,Z972⟩,⟨Z1798,Z6042,Z1798,Z1798⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6915 u74 74),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3395,Z7354,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3697,(R Z7511 u85 85),(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z5065,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,(R Z6458 u85 85),Z1977,Z1977⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7051 u74 74),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z560,Z3866,(R Z7643 u85 85),Z560⟩,⟨(R u32 Z1414 32),Z5247,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,(R (R (R Z6752 u68 68) u74 74) u85 85),Z2183,Z2183⟩,⟨(R (R (R Z2971 u50 50) u57 57) u62 62),(R Z7187 u74 74),(R (R (R Z2971 u50 50) u57 57) u62 62),(R (R (R Z2971 u50 50) u57 57) u62 62)⟩⟩,⟨⟨Z737,Z4785,Z7794,Z737⟩,⟨(R u96 Z1601 96),Z5658,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2307,(R Z6840 u68 68),Z2307,Z2307⟩,⟨Z3147,(R Z7272 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z1005,Z4951,Z1005,Z1005⟩,⟨Z1834,(R Z6174 u74 74),Z1834,Z1834⟩,⟨(R u112 Z2433 112),Z6941,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7375,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3512,Z7409,(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1064 u17 17),Z4990,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1892 u33 33),Z6262,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2481 112),(R Z6973 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z349,Z3765,Z7546,Z349⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5116,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2028 u119 119),Z6579,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2764,Z7097,Z2764,Z2764⟩⟩,⟨⟨Z634,Z4148,(R Z7666 u85 85),Z634⟩,⟨Z1474,Z5293,Z1474,Z1474⟩,⟨Z2219,(R Z6777 u68 68),Z2219,Z2219⟩,⟨Z3030,(R Z7210 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4859,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),(R Z5875 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2336,(R Z6866 u68 68),Z2336,Z2336⟩,⟨Z3249,Z7305,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3596,Z7446,(R u2 Z152 2)⟩,⟨Z1138,Z5013,Z1138,Z1138⟩,⟨Z1927,Z6326,Z1927,Z1927⟩,⟨(R u113 Z2616 113),Z7003,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3820,(R Z7572 u85 85),(R Z404 u68 68)⟩,⟨(R u89 Z1342 89),Z5166,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2083,(R Z6718 u68 68),Z2083,Z2083⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7136,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z660,Z4733,Z7741,Z660⟩,⟨(R u32 Z1521 32),Z5377,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R Z6797 u68 68),Z2240,Z2240⟩,⟨Z3052,(R (R Z7230 u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z936,Z4916,Z936,Z936⟩,⟨(R Z1760 u66 66),(R Z5994 u68 68),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2359 48),Z6898,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z7330,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3654,Z7493,Z247⟩,⟨Z1180,Z5044,Z1180,Z1180⟩,⟨Z1959,Z6375,Z1959,Z1959⟩,⟨Z2672,Z7035,Z2672,Z2672⟩⟩,⟨⟨Z518,Z3852,Z7603,Z518⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨Z2156,(R Z6738 u68 68),Z2156,Z2156⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7173 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z695,Z4764,Z7766,Z695⟩,⟨(R u32 Z1573 32),Z5560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R Z6816 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,(R Z7258 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z982,Z4938,Z982,Z982⟩,⟨Z1808,Z6098,Z1808,Z1808⟩,⟨(R u48 Z2404 48),Z6922,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3425,Z7360,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3704,Z7525,(R Z299 u66 66)⟩,⟨(R u96 Z1235 96),Z5069,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u55 Z1991 55),(R Z6474 u85 85),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u49 Z2699 49),Z7062,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z564,Z3870,(R Z7647 u85 85),Z564⟩,⟨(R u32 Z1425 32),Z5259,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2187 u74 74),(R (R Z6757 u68 68) u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z2984 126),(R Z7192 u74 74),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z741,Z4804,Z7802,Z741⟩,⟨(R u96 Z1605 96),Z5712,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,(R Z6845 u68 68),Z2313,Z2313⟩,⟨(R u126 Z3190 126),(R Z7277 u74 74),(R u126 Z3190 126),(R u126 Z3190 126)⟩⟩,⟨⟨Z1016,Z4966,Z1016,Z1016⟩,⟨Z1844,(R Z6179 u74 74),Z1844,Z1844⟩,⟨(R u112 Z2437 112),Z6949,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7380,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3519,Z7415,(R u2 (R u1 Z42 1) 2)⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨(R (R Z1897 u5 5) u33 33),Z6286,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6977 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z353,Z3773,Z7551,Z353⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5138,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u48 Z2048 48),Z6606,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z2775 126),(R Z7110 u85 85),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z645,Z4224,(R Z7672 u85 85),Z645⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨Z2227,(R (R Z6781 u68 68) u85 85),Z2227,Z2227⟩,⟨Z3035,(R (R Z7215 u74 74) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4877,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5943,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2340,(R Z6872 u68 68),Z2340,Z2340⟩,⟨(R Z3260 u128 128),Z7310,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3616,Z7452,(R u2 Z156 2)⟩,⟨(R Z1143 u85 85),Z5017,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1934,Z6346,Z1934,Z1934⟩,⟨Z2645,Z7008,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z447 65),Z3824,Z7588,(R u65 Z447 65)⟩,⟨Z1360,Z5184,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6723 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u55 Z2844 55),Z7143,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z667,Z4745,Z7746,Z667⟩,⟨(R u32 Z1533 32),Z5459,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),(R Z6801 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,(R (R Z7235 u74 74) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4924,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R Z6010 u68 68),Z1765,Z1765⟩,⟨(R u112 Z2376 112),(R Z6904 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z7335 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7500,Z262⟩,⟨(R (R Z1197 u85 85) u119 119),Z5057,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1966,(R Z6402 u85 85),Z1966,Z1966⟩,⟨(R Z2676 u114 114),(R (R Z7041 u74 74) u85 85),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3857,Z7609,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z5225,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2162,(R Z6742 u68 68),Z2162,Z2162⟩,⟨(R u113 Z2936 113),(R Z7178 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z718 u74 74),Z4773,Z7771,(R Z718 u74 74)⟩,⟨(R u32 Z1577 32),Z5565,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R (R Z6821 u68 68) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3131 u57 57),(R Z7263 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z986 u81 81),Z4942,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1813,Z6114,Z1813,Z1813⟩,⟨(R u48 Z2409 48),Z6931,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,Z7364,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z310,Z3715,Z7530,Z310⟩,⟨(R u96 Z1242 96),Z5078,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u55 Z1997 55),Z6534,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2724 113),Z7075,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z586,Z3880,(R Z7652 u85 85),Z586⟩,⟨(R u32 Z1432 32),Z5263,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,(R (R Z6762 u68 68) u74 74),Z2193,Z2193⟩,⟨(R Z2996 u114 114),(R Z7196 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z749,Z4816,Z7817,Z749⟩,⟨Z1624,Z5733,Z1624,Z1624⟩,⟨Z2318,(R Z6849 u68 68),Z2318,Z2318⟩,⟨(R u126 Z3202 126),(R Z7286 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z1024,Z4970,Z1024,Z1024⟩,⟨Z1856,(R Z6198 u74 74),Z1856,Z1856⟩,⟨(R u48 Z2461 48),Z6953,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3464,Z7391,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7399 u85 85),(R u65 Z27 65)⟩,⟨(R Z1038 u68 68),Z4975,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1868 u68 68),(R Z6215 u74 74),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2472 112),Z6962,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z335,Z3758,Z7537,Z335⟩,⟨(R u89 Z1283 89),Z5096,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2016,Z6543,Z2016,Z2016⟩,⟨(R (R Z2756 u50 50) u62 62),Z7085,(R (R Z2756 u50 50) u62 62),(R (R Z2756 u50 50) u62 62)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4056,(R Z7658 u85 85),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1450 96),Z5269,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,(R (R Z6767 u68 68) u85 85),Z2204,Z2204⟩,⟨Z3018,(R Z7202 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z771,Z4825,Z771,Z771⟩,⟨(R u32 Z1642 32),Z5762,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,(R Z6856 u68 68),Z2329,Z2329⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7295 u85 85),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R Z7425 u85 85),(R u65 Z125 65)⟩,⟨Z1105,Z5001,Z1105,Z1105⟩,⟨Z1912,Z6309,Z1912,Z1912⟩,⟨(R u113 Z2516 113),Z6993,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z377,Z3799,Z7559,Z377⟩,⟨(R Z1330 u25 25),Z5143,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2065 112),Z6650,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2796 55),(R Z7116 u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z651,Z4560,Z7733,Z651⟩,⟨(R u89 Z1499 89),Z5353,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2232,(R Z6787 u68 68),Z2232,Z2232⟩,⟨Z3045,(R Z7221 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4900,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1712,(R Z5966 u68 68),Z1712,Z1712⟩,⟨Z2345,(R Z6884 u74 74),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7315,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3632,Z7459,(R u65 Z221 65)⟩,⟨Z1148,Z5030,Z1148,Z1148⟩,⟨Z1951,Z6361,Z1951,Z1951⟩,⟨(R (R Z2651 u50 50) u51 51),Z7017,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z471,Z3831,Z7595,Z471⟩,⟨Z1378,Z5197,Z1378,Z1378⟩,⟨Z2134,(R Z6729 u68 68),Z2134,Z2134⟩,⟨(R (R Z2888 u119 119) u128 128),Z7153,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z676,Z4756,Z7753,Z676⟩,⟨(R u96 Z1556 96),Z5524,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R Z6808 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3086,(R Z7250 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z969,Z4929,Z969,Z969⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6034 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z6910 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R Z7341 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z288,Z3672,(R Z7506 u85 85),Z288⟩,⟨(R u32 Z1210 32),Z5062,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,⟨(R u49 Z2686 49),(R Z7047 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z555,Z3862,Z7617,Z555⟩,⟨Z1406,Z5234,Z1406,Z1406⟩,⟨Z2170,(R (R Z6749 u68 68) u74 74),Z2170,Z2170⟩,⟨(R (R (R Z2967 u50 50) u57 57) u62 62),(R Z7183 u74 74),(R (R (R Z2967 u50 50) u57 57) u62 62),(R (R (R Z2967 u50 50) u57 57) u62 62)⟩⟩,⟨⟨Z724,Z4779,Z7782,Z724⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2301,(R (R Z6827 u68 68) u85 85),Z2301,Z2301⟩,⟨(R u126 Z3141 126),(R Z7269 u74 74),(R u126 Z3141 126),(R u126 Z3141 126)⟩⟩,⟨⟨Z995,Z4947,Z995,Z995⟩,⟨Z1821,Z6146,Z1821,Z1821⟩,⟨(R u112 Z2430 112),Z6938,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,Z7371,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3505,Z7404,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1044,Z4981,Z1044,Z1044⟩,⟨Z1873,(R Z6230 u74 74),Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6969,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z344,Z3762,Z7541,Z344⟩,⟨(R u89 Z1292 89),Z5104,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2025,Z6574,Z2025,Z2025⟩,⟨(R (R Z2760 u50 50) u62 62),Z7089,(R (R Z2760 u50 50) u62 62),(R (R Z2760 u50 50) u62 62)⟩⟩,⟨⟨Z621,Z4084,(R Z7662 u85 85),Z621⟩,⟨(R u96 Z1457 96),Z5286,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2210,(R Z6772 u68 68),Z2210,Z2210⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7207 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z775,Z4850,Z775,Z775⟩,⟨(R u96 Z1646 96),Z5859,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,(R Z6861 u68 68),Z2333,Z2333⟩,⟨(R u55 Z3228 55),Z7301,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R Z7433 u85 85),(R u65 Z129 65)⟩,⟨Z1121,Z5007,Z1121,Z1121⟩,⟨Z1922,Z6314,Z1922,Z1922⟩,⟨(R u113 Z2604 113),Z7000,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z383,Z3816,(R Z7568 u85 85),Z383⟩,⟨(R u89 Z1337 89),Z5149,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2073 112),(R Z6715 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7130,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z656,Z4684,Z7738,Z656⟩,⟨(R Z1516 u85 85),Z5374,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2237,(R Z6793 u68 68),Z2237,Z2237⟩,⟨Z3049,(R Z7226 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4910,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5978 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),Z6893,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7323,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3647,(R Z7489 u85 85),(R u65 Z233 65)⟩,⟨(R u55 Z1163 55),Z5035,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1956,Z6367,Z1956,Z1956⟩,⟨Z2662,Z7026,Z2662,Z2662⟩⟩,⟨⟨Z475,Z3845,Z7599,Z475⟩,⟨(R u89 Z1389 89),Z5203,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2144,(R Z6734 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2921 113),Z7158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z680,Z4761,Z7760,Z680⟩,⟨(R u126 (R u96 Z1560 96) 126),Z5538,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u112 Z2273 112),(R Z6812 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3103 u128 128),(R Z7255 u74 74),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z979,Z4933,Z979,Z979⟩,⟨Z1799,Z6045,Z1799,Z1799⟩,⟨Z2401,(R Z6916 u74 74),Z2401,Z2401⟩,⟨Z3397,Z7355,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3699,Z7522,(R Z295 u66 66)⟩,⟨(R u32 Z1221 32),Z5066,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1980 55),(R Z6462 u85 85),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7054,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z561,Z3867,(R Z7644 u85 85),Z561⟩,⟨(R u32 Z1418 32),Z5252,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2184 u74 74),(R (R Z6754 u68 68) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2976,(R Z7188 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z738,Z4791,Z7795,Z738⟩,⟨(R u96 Z1602 96),Z5681,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,(R Z6841 u68 68),Z2308,Z2308⟩,⟨Z3151,(R Z7273 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z1009,Z4952,Z1009,Z1009⟩,⟨Z1838,(R Z6175 u74 74),Z1838,Z1838⟩,⟨(R u112 Z2434 112),Z6943,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7376,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3514,Z7410,(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4991,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6270,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2483 112),(R Z6974 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z350,Z3767,Z7547,Z350⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5122,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2029 u119 119),Z6594,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u126 Z2768 126),Z7098,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4172,(R Z7668 u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨Z1475,Z5298,Z1475,Z1475⟩,⟨Z2223,(R Z6778 u68 68),Z2223,Z2223⟩,⟨Z3031,(R Z7212 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4860,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5879,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2337,(R Z6867 u68 68),Z2337,Z2337⟩,⟨Z3250,Z7306,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3613,Z7447,(R u2 Z153 2)⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨Z1930,Z6330,Z1930,Z1930⟩,⟨(R u113 Z2617 113),Z7004,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u68 68),Z3821,(R Z7573 u85 85),(R Z405 u68 68)⟩,⟨Z1348,Z5173,Z1348,Z1348⟩,⟨Z2084,(R (R Z6719 u68 68) u85 85),Z2084,Z2084⟩,⟨Z2840,Z7138,Z2840,Z2840⟩⟩,⟨⟨Z664,Z4734,Z7742,Z664⟩,⟨(R u32 Z1522 32),Z5379,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,(R Z6798 u68 68),Z2241,Z2241⟩,⟨Z3054,(R (R Z7231 u74 74) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z941,Z4921,Z941,Z941⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5998 u68 68),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2361 48),(R Z6901 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,Z7331,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3656,Z7494,(R u2 Z259 2)⟩,⟨Z1191,Z5046,Z1191,Z1191⟩,⟨Z1960,Z6377,Z1960,Z1960⟩,⟨Z2673,(R Z7037 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z519,Z3854,Z7605,Z519⟩,⟨(R u89 Z1397 89),Z5218,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2158,(R Z6739 u68 68),Z2158,Z2158⟩,⟨(R u113 Z2930 113),(R Z7174 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z697,Z4765,Z7768,Z697⟩,⟨(R u32 Z1574 32),Z5561,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R Z6817 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3126 u57 57) u62 62),(R Z7259 u74 74),(R (R Z3126 u57 57) u62 62),(R (R Z3126 u57 57) u62 62)⟩⟩,⟨⟨(R Z983 u81 81),Z4939,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1809,(R Z6102 u74 74),Z1809,Z1809⟩,⟨(R u48 Z2405 48),Z6923,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,Z7361,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z300,Z3706,Z7526,Z300⟩,⟨(R u96 Z1236 96),Z5070,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,(R Z6486 u85 85),Z1992,Z1992⟩,⟨(R u49 Z2700 49),Z7066,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z567,Z3871,(R Z7649 u85 85),Z567⟩,⟨(R u32 Z1426 32),Z5260,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2188 u74 74),(R (R Z6758 u68 68) u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 Z2985 126),(R Z7193 u74 74),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z742,Z4806,Z7806,Z742⟩,⟨(R u96 Z1606 96),Z5720,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,(R Z6846 u68 68),Z2314,Z2314⟩,⟨(R u126 Z3191 126),(R Z7282 u74 74),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z1017,Z4967,Z1017,Z1017⟩,⟨Z1845,(R (R Z6186 u74 74) u85 85),Z1845,Z1845⟩,⟨(R u48 Z2456 48),Z6950,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,Z7386,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3521,Z7416,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1099,Z4995,Z1099,Z1099⟩,⟨Z1899,Z6290,Z1899,Z1899⟩,⟨(R u113 Z2511 113),(R Z6979 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3774,Z7552,Z354⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6610,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2776,(R Z7111 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z646,Z4236,(R Z7673 u85 85),Z646⟩,⟨Z1486,Z5309,Z1486,Z1486⟩,⟨Z2228,(R Z6783 u68 68),Z2228,Z2228⟩,⟨Z3037,(R Z7217 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4878,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2341,(R Z6875 u68 68),Z2341,Z2341⟩,⟨(R (R Z3261 u119 119) u128 128),Z7311,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3617,Z7453,(R u2 Z157 2)⟩,⟨(R Z1144 u85 85),Z5018,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1943,Z6349,Z1943,Z1943⟩,⟨Z2646,Z7011,Z2646,Z2646⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3825,Z7590,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨Z2110,(R Z6724 u68 68),Z2110,Z2110⟩,⟨Z2866,Z7145,Z2866,Z2866⟩⟩,⟨⟨Z668,Z4746,Z7747,Z668⟩,⟨(R u96 Z1546 96),Z5468,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R Z6803 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,(R (R Z7236 u74 74) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4925,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6018 u68 68),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6905 u74 74) u85 85),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3339,(R Z7336 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z263,Z3665,(R Z7502 u85 85),Z263⟩,⟨(R (R Z1198 u85 85) u119 119),Z5058,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,Z6409,Z1968,Z1968⟩,⟨(R Z2677 u114 114),(R Z7043 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3858,Z7611,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1401 89),Z5227,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2164,(R Z6745 u68 68),Z2164,Z2164⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7179 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z719 u74 74),Z4774,Z7773,(R Z719 u74 74)⟩,⟨(R u32 Z1578 32),Z5566,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R (R Z6822 u68 68) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u126 Z3132 126),(R Z7264 u74 74),(R u126 Z3132 126),(R u126 Z3132 126)⟩⟩,⟨⟨(R Z988 u81 81),Z4943,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R u48 Z2410 48),Z6932,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z7365,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z320,Z3716,Z7531,Z320⟩,⟨(R u96 Z1244 96),Z5083,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2004,Z6535,Z2004,Z2004⟩,⟨(R (R Z2731 u85 85) u119 119),Z7076,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z588,Z3881,(R Z7653 u85 85),Z588⟩,⟨(R u96 Z1440 96),Z5264,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,(R (R Z6763 u68 68) u74 74),Z2198,Z2198⟩,⟨Z2999,(R Z7197 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z761,Z4818,Z7826,Z761⟩,⟨(R u32 Z1629 32),Z5742,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2319,(R Z6850 u68 68),Z2319,Z2319⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7291 u74 74),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z1028,Z4971,Z1028,Z1028⟩,⟨Z1858,(R Z6202 u74 74),Z1858,Z1858⟩,⟨(R u48 Z2462 48),Z6957,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3465,Z7395,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7401,(R u65 Z28 65)⟩,⟨(R Z1039 u68 68),Z4976,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1869 u68 68),(R Z6222 u74 74),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2473 112),Z6964,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z336,Z3759,Z7538,Z336⟩,⟨(R u89 Z1284 89),Z5097,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2018,Z6546,Z2018,Z2018⟩,⟨(R Z2757 u50 50),Z7086,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z616 u68 68),Z4060,(R Z7659 u85 85),(R Z616 u68 68)⟩,⟨(R u96 Z1451 96),Z5272,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,(R Z6769 u68 68),Z2205,Z2205⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7203 u74 74) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z772,Z4833,Z772,Z772⟩,⟨(R u96 Z1643 96),Z5764,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,(R Z6857 u68 68),Z2330,Z2330⟩,⟨Z3211,Z7297,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R Z7429 u85 85),(R u65 Z126 65)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1918,Z6310,Z1918,Z1918⟩,⟨(R u113 Z2518 113),Z6994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z378,Z3800,Z7560,Z378⟩,⟨(R Z1332 u25 25),Z5144,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u112 Z2067 112),Z6703,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2797 55),(R Z7117 u85 85),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z652,Z4596,Z7734,Z652⟩,⟨(R u89 Z1504 89),Z5357,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2233,(R Z6790 u68 68),Z2233,Z2233⟩,⟨Z3046,(R Z7222 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z920,Z4904,Z920,Z920⟩,⟨(R u2 Z1725 2),(R Z5970 u68 68),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2346,Z6888,Z2346,Z2346⟩,⟨Z3318,Z7318,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,Z7460,(R u65 Z225 65)⟩,⟨Z1159,Z5031,Z1159,Z1159⟩,⟨Z1953,Z6362,Z1953,Z1953⟩,⟨(R (R Z2652 u50 50) u51 51),Z7019,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z472,Z3832,Z7596,Z472⟩,⟨Z1379,Z5198,Z1379,Z1379⟩,⟨Z2135,(R Z6730 u68 68),Z2135,Z2135⟩,⟨(R (R Z2890 u119 119) u128 128),Z7155,(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨Z677,Z4757,Z7754,Z677⟩,⟨(R u96 Z1557 96),Z5531,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),(R Z6809 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3087,(R Z7251 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z970,Z4930,Z970,Z970⟩,⟨Z1796,(R Z6035 u74 74),Z1796,Z1796⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6911 u74 74),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3392,(R Z7342 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z289,Z3675,(R Z7507 u85 85),Z289⟩,⟨(R u32 Z1215 32),Z5063,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,Z6422,Z1974,Z1974⟩,⟨(R u49 Z2687 49),(R Z7048 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z557,Z3863,Z7618,Z557⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨Z2176,(R (R Z6750 u68 68) u74 74),Z2176,Z2176⟩,⟨(R (R (R Z2968 u50 50) u57 57) u62 62),(R Z7185 u74 74),(R (R (R Z2968 u50 50) u57 57) u62 62),(R (R (R Z2968 u50 50) u57 57) u62 62)⟩⟩,⟨⟨Z735,Z4780,Z7785,Z735⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,(R (R Z6828 u68 68) u85 85),Z2305,Z2305⟩,⟨Z3145,(R Z7270 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z997,Z4948,Z997,Z997⟩,⟨Z1822,Z6150,Z1822,Z1822⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3443,Z7372,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3506,Z7405,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1051,Z4983,Z1051,Z1051⟩,⟨Z1879,Z6234,Z1879,Z1879⟩,⟨(R u112 Z2478 112),Z6970,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z347,Z3763,Z7544,Z347⟩,⟨(R u89 Z1293 89),Z5107,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2026 u119 119),Z6577,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u126 Z2762 126),Z7090,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z622,Z4100,(R Z7664 u85 85),Z622⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,(R Z6773 u68 68),Z2217,Z2217⟩,⟨Z3026,(R Z7208 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z777,Z4851,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2334,(R Z6862 u68 68),Z2334,Z2334⟩,⟨(R u55 Z3229 55),Z7302,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7444,(R u65 Z130 65)⟩,⟨Z1133,Z5011,Z1133,Z1133⟩,⟨Z1923,Z6318,Z1923,Z1923⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3817,(R Z7569 u85 85),(R Z401 u68 68)⟩,⟨(R u89 Z1338 89),Z5152,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2074 112),(R Z6716 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7131,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z658,Z4696,Z7739,Z658⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨Z2238,(R (R Z6794 u68 68) u85 85),Z2238,Z2238⟩,⟨Z3050,(R (R Z7228 u74 74) u85 85),Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4911,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1749,(R (R Z5982 u68 68) u85 85),Z1749,Z1749⟩,⟨(R u48 Z2350 48),Z6894,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7324,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3649,Z7491,(R u65 Z238 65)⟩,⟨(R u55 Z1164 55),Z5036,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1957,Z6371,Z1957,Z1957⟩,⟨Z2664,Z7029,Z2664,Z2664⟩⟩,⟨⟨(R u2 Z477 2),Z3847,Z7600,(R u2 Z477 2)⟩,⟨(R u89 Z1390 89),Z5211,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2145,(R Z6735 u68 68),Z2145,Z2145⟩,⟨(R u113 Z2924 113),Z7162,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z692,Z4762,Z7761,Z692⟩,⟨(R u126 (R u96 Z1561 96) 126),Z5541,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u112 Z2274 112),(R Z6813 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3104 u128 128),(R Z7256 u74 74),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z980,Z4934,Z980,Z980⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u48 Z2402 48),Z6917,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3701,Z7523,(R Z296 u66 66)⟩,⟨(R u96 Z1229 96),Z5067,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1989 55),(R Z6466 u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u49 Z2694 49) 55),Z7058,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩⟩,⟨⟨Z562,Z3868,(R Z7645 u85 85),Z562⟩,⟨(R u32 Z1419 32),Z5253,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2185 u74 74),(R (R Z6755 u68 68) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u126 Z2978 126),(R Z7189 u74 74),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z739,Z4793,Z7796,Z739⟩,⟨(R u96 Z1603 96),Z5701,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2310,(R Z6842 u68 68),Z2310,Z2310⟩,⟨Z3157,(R Z7275 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z1014,Z4956,Z1014,Z1014⟩,⟨Z1840,(R Z6177 u74 74),Z1840,Z1840⟩,⟨(R u112 Z2435 112),Z6946,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,Z7377,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3515,Z7413,(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4992,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6274,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),(R Z6975 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z351,Z3769,Z7549,Z351⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5127,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u48 Z2035 48),Z6598,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z2769 126),Z7100,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4192,(R Z7670 u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨Z1476,Z5303,Z1476,Z1476⟩,⟨Z2224,(R Z6779 u68 68),Z2224,Z2224⟩,⟨Z3032,(R Z7213 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4863,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),(R Z5887 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,(R Z6868 u68 68),Z2338,Z2338⟩,⟨(R (R Z3258 u119 119) u128 128),Z7307,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3614,Z7450,(R u2 Z154 2)⟩,⟨Z1140,Z5015,Z1140,Z1140⟩,⟨Z1931,Z6338,Z1931,Z1931⟩,⟨(R Z2626 u119 119),Z7006,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3822,(R Z7576 u85 85),(R u65 Z443 65)⟩,⟨Z1351,Z5178,Z1351,Z1351⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6721 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u55 Z2841 55),Z7139,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z665,Z4737,Z7743,Z665⟩,⟨(R u32 Z1530 32),Z5391,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,(R Z6799 u68 68),Z2242,Z2242⟩,⟨Z3060,(R (R Z7232 u74 74) u85 85),Z3060,Z3060⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4922,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6002 u68 68),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2363 48),(R Z6902 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3334,(R Z7333 u85 85),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3658,Z7495,(R u2 Z260 2)⟩,⟨(R Z1195 u85 85),Z5050,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1962,Z6389,Z1962,Z1962⟩,⟨Z2674,(R Z7039 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z522,Z3855,Z7606,Z522⟩,⟨(R u89 Z1398 89),Z5221,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2159,(R Z6740 u68 68),Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z7175 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z705,Z4767,Z7769,Z705⟩,⟨(R u32 Z1575 32),Z5562,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R (R Z6819 u68 68) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3127 u57 57) u62 62),(R Z7260 u74 74),(R (R Z3127 u57 57) u62 62),(R (R Z3127 u57 57) u62 62)⟩⟩,⟨⟨(R Z984 u81 81),Z4940,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1811,Z6106,Z1811,Z1811⟩,⟨(R u48 Z2406 48),Z6927,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3428,Z7362,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z308,Z3708,Z7528,Z308⟩,⟨(R u96 Z1238 96),Z5072,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u55 Z1993 55),(R Z6490 u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2712 113),Z7068,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z569,Z3872,(R Z7650 u85 85),Z569⟩,⟨(R u32 Z1430 32),Z5261,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R (R Z6759 u68 68) u74 74),Z2189,Z2189⟩,⟨Z2988,(R Z7194 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z747,Z4808,Z7811,Z747⟩,⟨(R u96 Z1607 96),Z5727,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,(R Z6847 u68 68),Z2315,Z2315⟩,⟨(R u126 Z3192 126),(R Z7284 u74 74),(R u126 Z3192 126),(R u126 Z3192 126)⟩⟩,⟨⟨Z1019,Z4968,Z1019,Z1019⟩,⟨Z1846,(R Z6194 u74 74),Z1846,Z1846⟩,⟨(R u48 Z2457 48),Z6951,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7387,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3522,Z7418,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1101,Z4996,Z1101,Z1101⟩,⟨Z1900,Z6294,Z1900,Z1900⟩,⟨(R u113 Z2512 113),(R Z6980 u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3793,Z7554,Z359⟩,⟨Z1324,Z5140,Z1324,Z1324⟩,⟨(R u112 Z2058 112),Z6622,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u126 Z2780 126),(R Z7112 u85 85),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z647,Z4392,(R Z7680 u85 85),Z647⟩,⟨(R Z1488 u25 25),Z5330,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2229,(R Z6784 u68 68),Z2229,Z2229⟩,⟨Z3042,(R Z7218 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4884,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2342,(R Z6876 u68 68),Z2342,Z2342⟩,⟨(R (R Z3262 u119 119) u128 128),Z7312,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z7454,Z158⟩,⟨(R Z1145 u85 85),Z5020,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1946,Z6350,Z1946,Z1946⟩,⟨Z2647,Z7013,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3827,Z7591,(R u65 Z450 65)⟩,⟨Z1369,Z5194,Z1369,Z1369⟩,⟨Z2130,(R Z6725 u68 68),Z2130,Z2130⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨Z669,Z4751,Z7748,Z669⟩,⟨(R u96 Z1547 96),Z5488,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R Z6804 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,(R (R Z7237 u74 74) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4926,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6022 u68 68),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2378 112),(R Z6907 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3341,(R Z7337 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z267,Z3666,(R Z7503 u85 85),Z267⟩,⟨(R Z1199 u119 119),Z5059,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,⟨(R Z2678 u114 114),(R Z7044 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3859,Z7612,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1402 89),Z5229,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2165,(R Z6746 u68 68),Z2165,Z2165⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7180 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z720 u74 74),Z4775,Z7774,(R Z720 u74 74)⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2292,(R (R Z6823 u68 68) u85 85),Z2292,Z2292⟩,⟨(R u126 Z3133 126),(R Z7265 u74 74),(R u126 Z3133 126),(R u126 Z3133 126)⟩⟩,⟨⟨Z989,Z4944,Z989,Z989⟩,⟨Z1815,(R Z6122 u85 85),Z1815,Z1815⟩,⟨(R u48 Z2411 48),Z6933,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,Z7367,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3733,Z7532,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5088,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z6538,Z2007,Z2007⟩,⟨Z2734,Z7079,Z2734,Z2734⟩⟩,⟨⟨Z590,Z3886,(R Z7654 u85 85),Z590⟩,⟨(R u96 Z1444 96),Z5265,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,(R Z6764 u68 68),Z2201,Z2201⟩,⟨Z3005,(R Z7199 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z766,Z4820,Z7847,Z766⟩,⟨(R u32 Z1632 32),Z5743,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2326,(R Z6851 u68 68),Z2326,Z2326⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7292 u74 74),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z1030,Z4972,Z1030,Z1030⟩,⟨Z1865,(R Z6203 u74 74),Z1865,Z1865⟩,⟨(R u48 Z2463 48),Z6958,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3467,Z7396,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40466 ok40466)
