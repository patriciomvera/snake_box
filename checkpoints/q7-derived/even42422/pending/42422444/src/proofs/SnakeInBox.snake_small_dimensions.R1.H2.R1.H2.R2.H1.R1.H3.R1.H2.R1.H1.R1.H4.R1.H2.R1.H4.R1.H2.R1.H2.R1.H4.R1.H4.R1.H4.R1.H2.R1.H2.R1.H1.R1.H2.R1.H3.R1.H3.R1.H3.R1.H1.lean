import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s36783 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9150666020136072118318) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 9224002615577585745928) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 909834881834975254) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1207006484530069517) (lf 1144052856904466556) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288670225) (lf 9371909873022863589454) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 9076707886164538376200) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 9224263834251578359834) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 9371720694350722990108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325083) (lf 725164211931660302) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962176198) (lf 7748515293456293724172) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025498824769596) (lf 107763280150566) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537361549) (lf 9371927866530652176424) (lf 10537361549) (lf 10537361549)) (node (lf 125907840344261) (lf 1157532867514368038) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 8560036925811680657422) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 115462277578826) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 9150512902146787754038) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058123378647646346) (lf 882780298318888968) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150666052578913616040) (lf 1098989367538040854) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7526974222789667537028) (lf 7379472327789397770256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1523892) (lf 9372081014206750490710) (lf 1523892) (lf 1523892)) (node (lf 12470512453668972429395) (lf 6124958620587021942796) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1144050661371592886) (lf 9224470999834437779482) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 2080579607) (lf 9372062967922403770396) (lf 2080579607) (lf 2080579607)) (node (lf 16980091061) (lf 1157559254183215118) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 115458116829196) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 135251071254566) (lf 1056895) (lf 1056895))) (node (node (lf 999903581619609754) (lf 8043618180232095678508) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 179226167279687) (lf 1157552660737228868) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967038159) (lf 9076689875064563744782) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 9076843034835289964626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 19998916654) (lf 8855419042361449857082) (lf 19998916654) (lf 19998916654)) (node (lf 8117504253868195217548) (lf 9002704737087451774984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255348851) (lf 1126035154961088534) (lf 8255348851) (lf 8255348851))) (node (node (lf 96216999387271) (lf 9371864802941729341456) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443220149) (lf 747686057956655112) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1044912086343401484) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302812229816) (lf 9002893903664964468772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454280) (lf 9371927861033094037534) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 135247849332758) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 909805195020648462) (lf 138003542139083) (lf 138003542139083)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 9372062976718496792620) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 1157552661139882058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810641) (lf 134149948997646) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 137455463252086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793297612932) (lf 3342715) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 9372062992111659581512) (lf 3154436111) (lf 3154436111)) (node (lf 122609439662223) (lf 9076545756577952743432) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664461525) (lf 9002758790178584969242) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361882121) (lf 7600878297068635340824) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639129) (lf 747686058225090572) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 7231862344203410636812) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067163835) (lf 115459727441956) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 120409073885339) (lf 8855256902879259574312) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 1157552657918656538) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 9076491716680959082510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 9002920943954426413126) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 9150485876150976970798) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 1157562558757945448) (lf 128107668906183) (lf 128107668906183)) (node (lf 128658297356482) (lf 882795691481792534) (lf 128658297356482) (lf 128658297356482)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 9372080992216517935150) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459019851) (lf 6124958618387998687240) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361844068098120) (lf 1098986069003108374) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112709673787531) (lf 7526956208386795044880) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702697) (lf 9372062995410194464846) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 9002956938666584981512) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 115459056353306) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147990681) (lf 8043564128240474112028) (lf 12147990681) (lf 12147990681)) (node (lf 4094124077) (lf 1157516373229092878) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553951430) (lf 9224254819355742208012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606779068) (lf 108862791794726) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832607389) (lf 9298275998224501112872) (lf 14832607389) (lf 14832607389)) (node (lf 125908377247941) (lf 1157536166049300518) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 9224119712466432475150) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 127556905664586) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 9150666024534118629430) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 1044909887320145928) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751471) (lf 14093533206) (lf 8523751471) (lf 8523751471))) (node (node (lf 7527046286980976582788) (lf 6862972500923845558288) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1387172460931514421) (lf 9298276037806919712880) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119860996235458) (lf 8559928838321111941132) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528440393833) (lf 7453232293481722200100) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836387863) (lf 7600842271570151194654) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 1157562552718147598) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 127552744914956) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 9224480013630762303526) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 8855355984270085161004) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 1157562556342026308) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 9002920913168100835342) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 137453047332946) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020201997) (lf 9372062984415078187066) (lf 3020201997) (lf 3020201997)) (node (lf 5436465167) (lf 7231862342004387381256) (lf 5436465167) (lf 5436465167)) (node (lf 8255332435) (lf 7453223280784909303834) (lf 8255332435) (lf 8255332435))) (node (node (lf 113810124955787) (lf 9372080975723843518480) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639143) (lf 909815644542287880) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771141) (lf 1125976880844029964) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979507) (lf 7748524313849688014884) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 50029859676187) (lf 9371720700947792756776) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 738678859909857306) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 1098956382188781582) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 8855256906177794457646) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1107996569813041226) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 9224470993237368012814) (lf 2105561) (lf 2105561)) (lf 3195205))) (node (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 9371927886321861476428) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378728590) (lf 7748515291257270468616) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135043461982748884) (lf 7748515301152875118618) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79724190736521) (lf 9372062965723380514840) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 909815644810723340) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 9002749775282748817420) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578660539) (lf 127554355527716) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 837756402579759242) (lf 9371783751342576058408) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1614019) (lf 1107974029354909722) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 7305649321597894688782) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 115462009143366) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 7896134300734210031662) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 1157562559563251828) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 1044925280483049494) (lf 16443547845) (lf 16443547845)) (lf 3293515)))) (node (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 8855392017465150701620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410282221707) (lf 7748272096877392019464) (lf 120410282221707) (lf 120410282221707)) (node (lf 128108608430249) (lf 945864778902454294) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321394720901) (lf 7600761199080276983824) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 9150666041026793046100) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 134149546344456) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386258998) (lf 127553684439066) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14295474309) (lf 8043618171436002656284) (lf 14295474309) (lf 14295474309)) (node (lf 8389107757) (lf 1157536164438687758) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 9076689873965052117004) (lf 8120901705) (lf 8120901705)) (node (lf 8523800639) (lf 9076707902657212792870) (lf 8523800639) (lf 8523800639))) (node (node (lf 34636696870927) (lf 7527055302971760164908) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412634141899923931268) (lf 1157559255793827878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087583) (lf 107761669537806) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 134153975529546) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 8855337977568157040698) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 1125974681820774408) (lf 114912724082885) (lf 114912724082885)) (node (lf 201218144714798) (lf 15570108438) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 43433863553039) (lf 8855220860888101011472) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187381) (lf 141302814277665) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 9224011624975863758860) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 113643749955258445950812216) (lf 9002758795676143108132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 9371765731446508404766) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 141300532297750) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 9076897039547911536652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 7896134299634698403884) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 945864784204152902) (lf 127008023109831) (lf 127008023109831)) (node (lf 729169) (lf 115458251046926) (lf 729169) (lf 729169)) (node (lf 3506477) (lf 134155988795496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580074636) (lf 9298086864632337252424) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214671) (lf 8560027915313891016712) (lf 5302214671) (lf 5302214671)) (node (lf 64329148440629) (lf 9002749782979330211866) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6420178585566483398790) (lf 7526983234382605828120) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577388711) (lf 1157552656710696968) (lf 16577388711) (lf 16577388711)) (node (lf 14832804037) (lf 7305604284502109274124) (lf 14832804037) (lf 14832804037)) (node (lf 68727731871803) (lf 9076689887159191650340) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3959676955) (lf 7895990182247599030312) (lf 3959676955) (lf 3959676955)) (node (lf 2105535) (lf 891797393312587802) (lf 2105535) (lf 2105535)) (node (lf 138003676356763) (lf 6125012664882062114830) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211535) (lf 135253084520516) (lf 3211535) (lf 3211535))) (node (node (lf 810742502202318980) (lf 7600896323561772761134) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877828) (lf 1157552661676752978) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9445732885817342951584) (lf 882790193923571734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162439))) (node (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 96768768655502) (lf 9298276018015710412876) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465169) (lf 9076680864566774104072) (lf 5436465169) (lf 5436465169)) (node (lf 1135041811574325428) (lf 9076680874462378754074) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114910844559503) (lf 7526983236581629083676) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 1044923633632083980) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 7453232280287582666764) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 134151425392676) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983952621706) (lf 8855355982071061905448) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 882795697723179044) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 90169483231246) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 9076843028238220197958) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 9298086850338686091310) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 5682227753418909384712) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1125990074983677974) (lf 16577798375) (lf 16577798375)) (lf 3277139)))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 9150485880549023481910) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 9076437670186895654920) (lf 129207314768011) (lf 129207314768011)) (node (lf 9150666052579048063144) (lf 1126008766681628694) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552868493) (lf 6420223621556246741008) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 9372081013107238862932) (lf 16174686353) (lf 16174686353)) (node (lf 63228026216531) (lf 9224479997138087886856) (lf 63228026216531) (lf 63228026216531)) (node (lf 140204310192311) (lf 134150754304026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116558702772356) (lf 9371864809538799108124) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107357) (lf 9529729038) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 9002920912068589207564) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118619838) (lf 127554489745446) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 86441664369572614550798358) (lf 9297942734051098345516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 1157533969039278148) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 7748524301755060109326) (lf 14967070935) (lf 14967070935)) (node (lf 3408169) (lf 9224471026222716846154) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188972293469110281) (lf 3441009) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 163831125229612) (lf 8855364999165921312826) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793849485) (lf 7305604282303086018568) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 16509747222) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1216014783430770703) (lf 8043618164838932889616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482917) (lf 725156514947497992) (lf 1482917) (lf 1482917)) (node (lf 134704738771155) (lf 882782497342144524) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456473) (lf 7453367401470543560740) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210760) (lf 7600977379558972555294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 141302814277654) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 738668406630432782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 7748542345840383574084) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 9371873825534146887724) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 1157559257941311558) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827025) (lf 127552879132686) (lf 1827025) (lf 1827025)) (node (lf 3473723) (lf 9224471042715391262824) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365704188044) (lf 9371909869724328706120) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858267791) (lf 7231871349203642138632) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250681396) (lf 7305658335394219212826) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842271574581174406) (lf 7527046284777389129752) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639529) (lf 725157614727577612) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 9002704739286475030540) (lf 65426915254355) (lf 65426915254355)) (node (lf 67627683373115) (lf 9002920925262728740900) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 102815008792731) (lf 9297942731852075089960) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105533) (lf 909815645750247450) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 7748326143371455447054) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 9224480030123436720196) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682631049348) (lf 9297996778346138517550) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 1157560358258262098) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 10334978070) (lf 1876163) (lf 1876163)) (lf 3293511))) (node (node (node (lf 42333143965709) (lf 1144031966183538774) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 8043744299713359953998) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 108860778528776) (lf 5436416017) (lf 5436416017)) (node (lf 66528440377431) (lf 8560181047596826542106) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 114910844559497) (lf 9371702679952213475356) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254873627) (lf 1157559254048997388) (lf 8254873627) (lf 8254873627)) (node (lf 135804653068499) (lf 9076545758776975998988) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329235005) (lf 9224471005331995918372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164982626875817996) (lf 9150512894450206359592) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178125984563269) (lf 1157552658589745188) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 7231871352502177021966) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 9076897071433748742214) (lf 3522845) (lf 3522845))) (node (node (lf 819750800968704134) (lf 9371909855430677545006) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560226109437932765320) (lf 8559919828922833928200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 11140382742) (lf 16577781927) (lf 16577781927)) (lf 3473749))))) (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9298239972726016966702) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 639585915353808904) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 945863679390810134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1207006484530167821) (lf 5829855753602429288464) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703081) (lf 9150666037728258162766) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 9224281838754483224584) (lf 14027448465) (lf 14027448465)) (node (lf 69826975260759) (lf 111061009776666) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 221207) (lf 6862972507520915324956) (lf 221207) (lf 221207)) (node (lf 16845889723) (lf 1157509776159227918) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568621101266) (lf 107761535320076) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067245757) (lf 9076680881059448520742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832345243) (lf 9150666016837537234984) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 891803996489564198) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 9002956974950468698186) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 9371873831031705026614) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 891787497707847688) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1107996566926999574) (lf 16846250187) (lf 16846250187))) (node (node (lf 7527046280383705464964) (lf 7527046280379342618640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523894) (lf 9372026973210245202010) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 7231763265011608305676) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028512710705334) (lf 9224480007033692536858) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3691192343) (lf 9372080982320913285148) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 1107974028549603342) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 9002956940865608237068) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 137450094542886) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104910) (lf 9297996777246626889772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 17248583748) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587351) (lf 9224263827654508593166) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 9224416987425234813010) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 9371927876426256826426) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9076491713382424199176) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7852679251) (lf 6125057707475405668378) (lf 7852679251) (lf 7852679251))) (node (node (lf 113809185431687) (lf 9371873810140984098832) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 1157516372826439688) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 9395421196) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302006923448) (lf 9076680879959936892964) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 9372026940224896368670) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 135248588226582) (lf 516157) (lf 516157)) (node (lf 121510733373595) (lf 945833992576483342) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 9002956971651933814852) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 9372080991117006307372) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 13557309514) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 135249460641806) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 9224480056511715786868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767399558) (lf 3391869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 385063) (lf 9372081006510169096264) (lf 385063) (lf 385063)) (node (lf 999913480378728646) (lf 9224119709167897591816) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104664461493) (lf 9076545766473557393434) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849072140) (lf 9371765728147973521432) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 882794047046451212) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 7453223273088327909388) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 9002956954059747770404) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 102815008776331) (lf 9150404808059149271080) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105521) (lf 10805788698) (lf 2105521) (lf 2105521)) (node (lf 9224362949183415074970) (lf 9224065669270903930894) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522833) (lf 9076707920249398837318) (lf 3522833) (lf 3522833))) (node (node (lf 161631296618535) (lf 9371846805035894243374) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 17248977012) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 891802890870751254) (lf 16443580645) (lf 16443580645)) (lf 3162443)))) (node (node (node (node (lf 106661890015364) (lf 3440993) (lf 106661890015364) (lf 106661890015364)) (node (lf 57727112224777) (lf 9371765743541136310324) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 7231763262812585050120) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 1107993268392067094) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 95118293049483) (lf 5829873768000938803216) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702673) (lf 9372081009808703979598) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 9076743914961557405704) (lf 16174948553) (lf 16174948553)) (node (lf 13798732086666477846614) (lf 9002956948562189631514) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14295474329) (lf 8855220867485170778140) (lf 14295474329) (lf 14295474329)) (node (lf 4094074925) (lf 882794047180668942) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 7748524300655548481548) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204125884) (lf 8560199068592405823526) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939724) (lf 9372062974519473537064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 1157540564095877158) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 7453367389375915655182) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 9003056054142271029322) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 9372026953419035902006) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 9126985736) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583948847) (lf 1098993765584617494) (lf 7583948847) (lf 7583948847))) (node (node (lf 1171471) (lf 7379481334988652527632) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 9372063014101892137072) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130453186) (lf 78074720927756) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528306077785) (lf 7748380198661611896868) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47832447000599) (lf 8855220868584682405918) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 141297579147286) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195851) (lf 134149814779916) (lf 67626341195851) (lf 67626341195851)) (node (lf 2105597) (lf 7453376426261984362564) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 9150503889449974857772) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 909835981346619425) (lf 127008023060679) (lf 127008023060679)) (node (lf 778329) (lf 9076707889463073259534) (lf 778329) (lf 778329)) (node (lf 3375405) (lf 9076897078030818508882) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068316686594672459788) (lf 9371864833728054919240) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 7305649318299359805448) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 7748371185964799000602) (lf 2007157) (lf 2007157))) (node (node (lf 113811198697611) (lf 5829873772398985314328) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577405111) (lf 1157536164036034568) (lf 16577405111) (lf 16577405111)) (node (lf 14564368581) (lf 6051225687487578062860) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979483) (lf 8560181053094384680996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3959660571) (lf 6862972514117985091624) (lf 3959660571) (lf 3959660571)) (node (lf 1564857) (lf 747686059164614682) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 1107963581577740302) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 9076843027138708570180) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 9150404811357684154414) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 1157560357721391178) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777825) (lf 9224480000436622770190) (lf 1777825) (lf 1777825)) (lf 3227973))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 9150666036628746534988) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378695822) (lf 8560172030501967134728) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982748852) (lf 8560172040397571784730) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 97316511015053) (lf 9372080980121890029592) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 945832893064945676) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 9076536751577721241612) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004481663163) (lf 9003056033251550101540) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 981871590655615114) (lf 7600959370658021179432) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630403) (lf 1157560354500165658) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 7453223274187839537166) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 9076743949046417866822) (lf 3473689) (lf 3473689))) (node (node (lf 96218610196615) (lf 8043708253324154880046) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906181) (lf 1157562559697469558) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 11006148630) (lf 16443547813) (lf 16443547813)) (lf 3342667)))) (node (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 9298239976024551850036) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 8559928836122088685576) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108474212521) (lf 1044943972181000214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787525) (lf 9371648630159615164432) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 9298239993616737894484) (lf 16174686381) (lf 16174686381)) (node (lf 63227757764691) (lf 137448081276936) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775440055) (lf 9003056027753991962650) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295670941) (lf 9371783744745506291740) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 945844441963970574) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9224263826554996965388) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 9224281855247157641254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696838159) (lf 7600842279266732589100) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 1157560355305472038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 9002893891570336563214) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 135253487173706) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 9371864826031473524794) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 6051225685288554807304) (lf 114912724082829) (lf 114912724082829)) (node (lf 201219084238894) (lf 1108013059601661974) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 43433863667727) (lf 9297942718657935556624) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 2105377) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 693631310174011404) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445145505848) (lf 9076545771971115532324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 111061479538710) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 9224470992137856385036) (lf 67626072694811) (lf 67626072694811)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 8855364991469339918380) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 1157540566243360838) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 9002956941965119864846) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 135255500439656) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365905588388) (lf 9371873840927309676616) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 9002749773083725561864) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867093) (lf 9076536759274302636058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600770206283894702214) (lf 6420223625954293252120) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107989974287311014) (lf 17248092168) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443416773) (lf 7748326142271943819276) (lf 16443416773) (lf 16443416773)) (node (lf 69827243696219) (lf 9224263839749136498724) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 6107160603) (lf 8043564134837543878696) (lf 6107160603) (lf 6107160603)) (node (lf 1548473) (lf 891801247240732698) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 7231817309306648477710) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244303) (lf 137452107808836) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682631073957) (lf 8043618181331607306286) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 14094180434) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2900082) (lf 891797393312530454) (lf 2900082) (lf 2900082)) (lf 3211591))) (node (node (node (lf 909811796654784651) (lf 1144021519950659638) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 104465417232526) (lf 9372062994310682837068) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 9224254817156718952456) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040562678857908) (lf 9224254827052323602458) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97316510998665) (lf 7600770212876601507868) (lf 97316510998665) (lf 97316510998665)) (node (lf 8254890043) (lf 1157552656979132428) (lf 8254890043) (lf 8254890043)) (node (lf 135804250415315) (lf 8560036924712169029644) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045110511911098) (lf 135250937036836) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1286173) (lf 9298077839840896450600) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1157533966891794468) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 9002749776382260445198) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 134153707094086) (lf 3440925) (lf 3440925))) (node (node (lf 127004935774343) (lf 9371873826633658515502) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906121) (lf 6124949611188743929864) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 882796790993436694) (lf 15638257863) (lf 15638257863)) (lf 3293523)))) (node (node (node (node (lf 1351813) (lf 3260771) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 9371846809433940754486) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226456770) (lf 9224011622776840503304) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855486620552901755048) (lf 945866977925742614) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112710479093893) (lf 8855193839290336739344) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856885) (lf 9150666042126304673878) (lf 12550856885) (lf 12550856885)) (node (lf 6107619411) (lf 639588114377064460) (lf 6107619411) (lf 6107619411)) (node (lf 135805189939383) (lf 135250265948186) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 116560313417880) (lf 8855364982673246896156) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 10805690382) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 9076707888363561631756) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 9076843010646034153510) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798350) (lf 9371729710346070769708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 909834887673495620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 8560181040999756775438) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 9224480033421971603530) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989885655154697) (lf 3457393) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 163831125229612) (lf 9298086856935755857978) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724033677) (lf 7748326140072920563720) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663295664) (lf 16778215446) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 96216999387275) (lf 7527172381168909221904) (lf 96216999387275) (lf 96216999387275)) (node (lf 16443154597) (lf 1157502079175065608) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 891789696731103244) (lf 14564368595) (lf 14564368595)) (node (lf 136905775456441) (lf 7748515306650433257508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330573028833030774792) (lf 9371864810638310735902) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 1318934) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 747675606019391502) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 9076707919149887209540) (lf 3416479) (lf 3416479))) (node (node (lf 160531650773029) (lf 9298140892434703007788) (lf 160531650773029) (lf 160531650773029)) (node (lf 7896134315035445444742) (lf 1157560357452955718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105567) (lf 9003056021156922195982) (lf 2105567) (lf 2105567)) (node (lf 3506491) (lf 9224480049914646020200) (lf 3506491) (lf 3506491)))) (node (node (node (lf 6198790635083801870468) (lf 3244411) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846773498580074636) (lf 9150666034429723279432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 7453232278088559411208) (lf 122609439695047) (lf 122609439695047)) (node (lf 13724918087124272185396) (lf 7748380193164053757978) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7600842271574514024582) (lf 7379481339386699038744) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639513) (lf 725164211797442572) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 9076491715581447454732) (lf 48934106488855) (lf 48934106488855)) (node (lf 13946306040905085960250) (lf 9076707901557701165092) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 120407194837147) (lf 9371729708147047514152) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515697) (lf 1157536165243994138) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 8559982882616152113166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 7748542346939895201862) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 9371783754641110941742) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 17248878696) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 1107970178647539734) (lf 1925351) (lf 1925351)) (lf 3342663))) (node (node (node (lf 42334217707533) (lf 1135039060579942512) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 8855401038958056620110) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 8560199052099731406856) (lf 7583965201) (lf 7583965201)) (node (lf 66528440377399) (lf 108861986488346) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 7674566190327676371080) (lf 6420241642551826022428) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 1125988426924900364) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116164807) (lf 9224119711366920847372) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 9224480012531250675748) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478164998020239958042) (lf 8855401018067335692328) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178126521434181) (lf 17248321572) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 7305658328797149446158) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 9224471024023693590598) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531660455) (lf 8855419035764380090414) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1107976775717404694) (lf 15503777959) (lf 15503777959)) (lf 3490133))))) (node (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424653697099) (lf 5682236760618164142088) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 1044942872669356054) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 6346364587667236257808) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 8560235080896750436360) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260727) (lf 9002920919765170602010) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 679959) (lf 7527055294175667142684) (lf 679959) (lf 679959)) (node (lf 16845856923) (lf 738678859104550926) (lf 16845856923) (lf 16845856923)) (node (lf 1108004270019068102) (lf 9002893890470824935436) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975708) (lf 9224254833649393369126) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12684861581) (lf 9298239969427482083368) (lf 12684861581) (lf 12684861581)) (node (lf 125908377215173) (lf 1157533967026012198) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 9002758783581515202574) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 9076743951245441122378) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 9371900852629469298742) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 909801896485765128) (lf 1679437) (lf 1679437)) (node (lf 16779141322) (lf 1126010965704917014) (lf 16779141322) (lf 16779141322))) (node (node (lf 7527046286980976582794) (lf 7600833256674315042832) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 9372063002007264231514) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 7453124193896525578252) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050110474928310) (lf 7231871364596804927524) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5838675991) (lf 6420241643651337650206) (lf 5838675991) (lf 5838675991)) (node (lf 4228341791) (lf 1157560353694859278) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 9076743917160580661260) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 9076897053841562697766) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609742) (lf 7527172396562072010796) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118211393167559) (lf 1157559257807093828) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 8560199055398266290190) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 134154512400466) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110510650499207) (lf 3162487) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703013) (lf 9150666026733141884986) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989720716) (lf 9224065665972369047560) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8255365235) (lf 7231862351899992031258) (lf 8255365235) (lf 8255365235))) (node (node (lf 96217938927759) (lf 9372026932528314974224) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 1157532865501102088) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 1098955282677153804) (lf 14295916741) (lf 14295916741)) (node (lf 9445854496202495295672) (lf 9224254832549881741348) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2080612379) (lf 9372080983420424912926) (lf 2080612379) (lf 2080612379)) (node (lf 499761) (lf 141303753916438) (lf 499761) (lf 499761)) (node (lf 138003542139035) (lf 1044913185855029262) (lf 138003542139035) (lf 138003542139035)) (node (lf 3383707) (lf 9076743947946906239044) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 7600878309163263246382) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 17248632906) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 137448483930126) (lf 1810593) (lf 1810593)) (lf 3547567))) (node (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 385039) (lf 8855365009061525962828) (lf 385039) (lf 385039)) (node (lf 8191291231262545068174) (lf 7305793433487435923464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 9224119719063502241818) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 9371864807339775852568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 1157532865769537548) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 7748371178268217606156) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578791643) (lf 9076743930354720194596) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 120409073901723) (lf 9371765736944066543656) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 17248239642) (lf 2105505) (lf 2105505)) (node (lf 9224371956382669815962) (lf 6125057700878335901710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 9224281872839343685702) (lf 3375385) (lf 3375385))) (node (node (lf 161631833489447) (lf 7896125293534955274286) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 17248993398) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 909817289648668694) (lf 15638241477) (lf 15638241477)) (lf 3195211)))) (node (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 8855337974269622157364) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 7305550239107557474312) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361843598065704) (lf 1126007667169984534) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112710479093899) (lf 6420169578360718196752) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 9298140914424935563348) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 9224317867551502254088) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086666477846582) (lf 9076743924857162055706) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 14295670937) (lf 9371729701549977747484) (lf 14295670937) (lf 14295670937)) (node (lf 8389107765) (lf 1157533965415399438) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 108861046964236) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 111061815083046) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 9372080988917983051816) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1157552658723962918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087631) (lf 7748515294555805351950) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 9076843030437243453514) (lf 3162407) (lf 3162407)))) (node (node (node (lf 891803995215036551) (lf 3260783) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 128104984289417) (lf 9372062982216054931510) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052440094493458444) (lf 1098953083653898248) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8523472943) (lf 1108000964973576214) (lf 8523472943) (lf 8523472943))) (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 9372081028500401651824) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 9002650696090946486284) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 8560036937906308562980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691241495) (lf 9371729702649489375262) (lf 3691241495) (lf 3691241495)) (node (lf 8523341871) (lf 90170758299670) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 135249326424076) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 7748524331441874059332) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 9298077842039919706156) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 909835987185123398) (lf 118210990497927) (lf 118210990497927)) (node (lf 761945) (lf 9224281842053018107918) (lf 761945) (lf 761945)) (node (lf 3391789) (lf 9224471030620763357266) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390243469) (lf 8855365006862502707272) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 7453223270889304653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867123) (lf 8560027925209495666714) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 96217938911367) (lf 6346382606463792283672) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819292327) (lf 945844441561317384) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 6125012663782550487052) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979451) (lf 108862657576996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6107144219) (lf 7379481348182792060968) (lf 6107144219) (lf 6107144219)) (node (lf 1564849) (lf 1157516374034399258) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 1125977980355657742) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326217) (lf 9224416979728653418564) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 9371765740242601426990) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1126010968322555978) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 738675003700232214) (lf 2105553) (lf 2105553)) (lf 3293509))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 855780697969049742) (lf 9298239989218691383372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 107761266884616) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982617780) (lf 107762474844186) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114908697059469) (lf 6346391615862070296604) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 945844441829752844) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 9224110704167666089996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663447770) (lf 9076843009546522525732) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 981886983952629915) (lf 7896107275837910876200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663171) (lf 1125988427864424474) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 7748371179367729233934) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 9224317901636362715206) (lf 3490073) (lf 3490073))) (node (node (lf 127005338443943) (lf 8855364992568851546158) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502109321) (lf 5239505895649074839560) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1098968476816801814) (lf 15369543845) (lf 15369543845)) (lf 3391821)))) (node (node (node (node (lf 1155205) (lf 3162467) (lf 1155205) (lf 1155205)) (node (lf 97318121824421) (lf 9372026952319524274228) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416439435) (lf 78074452492296) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789159081) (lf 13288128534) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 9372026969911710318676) (lf 11879653521) (lf 11879653521)) (node (lf 6107603027) (lf 9076897037348888281096) (lf 6107603027) (lf 6107603027)) (node (lf 136905775308983) (lf 9076843004048964386842) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670917) (lf 7527172387765978988572) (lf 14295670917) (lf 14295670917)) (node (lf 12685107381) (lf 1157540562485264398) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 7748542315054057996300) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 115459861659686) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52228882882575) (lf 8043564137036567134252) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172895966150788) (lf 1125991177113255974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 9076680867865308987406) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 137452510462026) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 7896134307331279798330) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 6125012661583527231496) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 1126027458379579414) (lf 1974385) (lf 1974385))) (node (node (lf 1215997190170869775) (lf 9371729694952907980816) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1548469) (lf 141303619682337) (lf 1548469) (lf 1548469)) (node (lf 12544308438262711230532) (lf 738667307118805004) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 9224119724561060380708) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1253401) (lf 9371783745845017919518) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 141300800765974) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 9224479999337111142412) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 9076689904751377694788) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 9150512896649229615148) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 1157552660871446598) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827037) (lf 9076743918260092289038) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 137454523727976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768634421388) (lf 8855401035659521736776) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300615) (lf 9076536749378697986056) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 9224110711864247484442) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 6420241640352802766872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 1157559253780561928) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 8559982881516640485388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243696187) (lf 7748542328248197529636) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 50031738740763) (lf 8855220874082240544808) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 891797397272313882) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 7305604285601620901902) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 9076897070334237114436) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284316102788) (lf 8855274920576303972398) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 17248698450) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 945840589646282774) (lf 1892581) (lf 1892581)) (lf 3227975))) (node (node (node (lf 1155085) (lf 981891933633462330) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 9372081008709192351820) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 7453376393276635529224) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 7453376403172240179226) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 8043492070646436053020) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341787) (lf 17248124940) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415303) (lf 91268860657676) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052309766652090) (lf 137449960325156) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 51129237069837) (lf 9371864816135868874792) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 909817295487451172) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 9076536752677232869390) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 135253218738246) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 8855401021365870575662) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 7231754255613330292744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 909818389160312854) (lf 15638257831) (lf 15638257831)) (lf 3391829)))) (node (node (node (node (lf 1613957) (lf 3309923) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 9371864823832450269238) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043708269824413548682) (lf 693629111150755848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150634525732254580904) (lf 1044946171204288534) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552966797) (lf 6420241635954756255760) (lf 112711552966797) (lf 112711552966797)) (node (lf 12483739828) (lf 9372026971011221946454) (lf 12483739828) (lf 12483739828)) (node (lf 7718232147) (lf 5682236762817187397644) (lf 7718232147) (lf 7718232147)) (node (lf 1144050661371723990) (lf 137449289236506) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 116560313385092) (lf 9371927859933582409756) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058221) (lf 9530515470) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 9224281840953506480140) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708849987774) (lf 9224416963235979001894) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076303) (lf 9371765739143089799212) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 1157536168062566468) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587355) (lf 108861181181966) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 127557442535506) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728896521) (lf 3482023) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 19998818348) (lf 9371873833230728282170) (lf 19998818348) (lf 19998818348)) (node (lf 121509793800333) (lf 8559982879317617229832) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011328954544) (lf 1108019656671526934) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113809185431691) (lf 9150485859658302554128) (lf 113809185431691) (lf 113809185431691)) (node (lf 2007221) (lf 1157503178686709768) (lf 2007221) (lf 2007221)) (node (lf 121510330785989) (lf 909804095509020684) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641238745) (lf 8560172045895129923620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393353) (lf 8855364983772758523934) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 2105366) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 882783596853772302) (lf 138003542139091) (lf 138003542139091)) (node (lf 3449251) (lf 9224281871739832057924) (lf 3449251) (lf 3449251))) (node (node (lf 160532187643941) (lf 9371927868729675431980) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486430125394151096454) (lf 1157562556476244038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1826977) (lf 9076842997451894620174) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 135256305746036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3277179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 9298239987019668127816) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 7748380183268449107976) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 8560036932408750424090) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 7895990173451506008088) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 1157509776025010188) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 9224065668171392303116) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204713140411) (lf 9224281854147646013476) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102814874558603) (lf 9371756729744811786280) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515681) (lf 945844442769276954) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 84671925010446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 8560199086184591867974) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 7600959373956556062766) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 1157559260223012968) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 1125984577425457174) (lf 1892547) (lf 1892547)) (lf 3424585))) (node (node (node (lf 42334217805837) (lf 1144046259834699888) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 9150548944137946316878) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 111059801817096) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 9002902905366661087258) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 6862963500321660567580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 1157562552583929868) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 7305793435686459179020) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 7453367402570055188518) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 9150548923247225389096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521466949) (lf 1125990077601628196) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 7453232281387094294542) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 9224480031222948347974) (lf 3473695) (lf 3473695))) (node (node (lf 1035923583082487942) (lf 9298140893534214635566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769480) (lf 9002641686692668473352) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1108013067185733798) (lf 1125991174495322134) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359063))))) (node (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 9372062977818008420398) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459003467) (lf 6051171642093026263048) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 13153894422) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95117487743115) (lf 6420151563962208682000) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 9372026966613175435342) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 115457848393736) (lf 16174948557) (lf 16174948557)) (node (lf 65428660084791) (lf 8560235090792355086362) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 679963) (lf 7600842270470639566876) (lf 679963) (lf 679963)) (node (lf 1126004373065261210) (lf 747686058359308302) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101254) (lf 9076680866765797359628) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153060609606975676) (lf 7453376409769309945894) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14832345229) (lf 9372026945722454507560) (lf 14832345229) (lf 14832345229)) (node (lf 117111478853765) (lf 909818394999078950) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353181) (lf 9076545759876487626766) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 9224317903835385970762) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 9371909859828724056118) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 945830694041600008) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751503) (lf 1044950569250865174) (lf 8523751503) (lf 8523751503))) (node (node (lf 7527046286980775231620) (lf 9371720687753653223440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11363716799950966136868) (lf 9372081016405773746266) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 117661972979906) (lf 7748272099076415275020) (lf 117661972979906) (lf 117661972979906)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 7527046288075924013086) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 1125988427059118094) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 9224317869750525509644) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 9224471006431507546150) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 7600977387255553949740) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 1157560357318737988) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 135254024044626) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001325703) (lf 3211639) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009381) (lf 9372026955618059157562) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 7305649328194964455450) (lf 7986896979) (lf 7986896979))) (node (node (lf 113811198713999) (lf 9372062961325334003728) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 1157533965012746248) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416787) (lf 1107962482066112524) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 7453376408669798318116) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 8855211866882985787432) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 141304022384662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 9529638926) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 9224317900536851087428) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 7896026214343152943150) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 1157559258209747018) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 9076897040647423164430) (lf 1777873) (lf 1777873)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 9371900864724097204300) (lf 3154436111) (lf 3154436111)) (node (lf 936862535504150670) (lf 7453367386077380771848) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134705544077493) (lf 7305793443383040573466) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82209907429036952849055752) (lf 9372026936926361485336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 891801246301208588) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 90169349013516) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578791611) (lf 9224317882944665042980) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120409073868939) (lf 8855274917277769089064) (lf 120409073868939) (lf 120409073868939)) (node (lf 9445588753034933305504) (lf 1157559254988521498) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 7231862345302922264590) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 8560235114981610897478) (lf 3408153) (lf 3408153))) (node (node (lf 161631833538599) (lf 9298077843139431333934) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 17249026170) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 945846087204503574) (lf 15638241445) (lf 15638241445)) (lf 3244363)))) (node (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 9371864822732938641460) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113813212455051) (lf 7453124191697502322696) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835915977) (lf 909835981346619414) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835723) (lf 7379400270195359711248) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 9371927890719907987540) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 127552476479496) (lf 16174948497) (lf 16174948497)) (node (lf 13798705064518622036022) (lf 9224317877447106904090) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 12147990661) (lf 9371765730346996776988) (lf 12147990661) (lf 12147990661)) (node (lf 4094009373) (lf 909815644944941070) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 9002902897670079692812) (lf 8120901717) (lf 8120901717)) (node (lf 8523833463) (lf 9002920926362240368678) (lf 8523833463) (lf 8523833463))) (node (node (lf 17044242358287) (lf 6862972516317008347180) (lf 17044242358287) (lf 17044242358287)) (node (lf 7822338331541218279556) (lf 17248337958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604059) (lf 8560172033800502018062) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 9224416983027188301898) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 9372080996614564446262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493409292) (lf 1107960283042856968) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 201219084517422) (lf 1126015363751493654) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 43432789811215) (lf 7600842263873569800208) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515701) (lf 9372081032898448162936) (lf 1515701) (lf 1515701)) (node (lf 64327135158341) (lf 9076437672385918910476) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 91270471270436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838725143) (lf 7527091324072197799966) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 141298384551958) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 137448349712396) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 8560181070686570725444) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 9371864818334892130348) (lf 1319071) (lf 1319071)) (node (lf 127007083520135) (lf 1157536168196784198) (lf 127007083520135) (lf 127007083520135)) (node (lf 761937) (lf 8560235084195285319694) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 9224480037820018114642) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460010125) (lf 9150512912042392404040) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 7748371176069194350600) (lf 6375989323) (lf 6375989323)) (node (lf 66528306159701) (lf 90170288537626) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113810124955783) (lf 7526974227183351070744) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577454263) (lf 1157540562082611208) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 7231817308207136849932) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732068411) (lf 9002902910864219226148) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 50031738724379) (lf 7600842277067709333544) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 882794047985975322) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 6051225688587089690638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 134153572876356) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 7379535394676855488558) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1157562556744679498) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 747682203089190934) (lf 1712289) (lf 1712289)) (lf 3342661))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 104465417232550) (lf 9372026965513663807564) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965263) (lf 9002893888271801679880) (lf 7583965263) (lf 7583965263)) (node (lf 1117027413064843444) (lf 9002893898167406329882) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 97316511015049) (lf 6862900449926877265948) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 945832896219463692) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 7231871351402665394188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663447738) (lf 9224416962136467374116) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 981886983818403978) (lf 9371846801737359360040) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1728707) (lf 1157562553523453978) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 8560027918612425900046) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 9150512897748741242926) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 630578716099051528) (lf 128106595131529) (lf 128106595131529)) (node (lf 1099005867796758692) (lf 1107975676205760534) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3490125)))) (node (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 8855337975369133785142) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509461643) (lf 9002650693891923230728) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150666052579048063176) (lf 1107994367903711254) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9372062998708729348180) (lf 16174686377) (lf 16174686377)) (node (lf 7718215763) (lf 9224470989938833129480) (lf 7718215763) (lf 7718215763)) (node (lf 140204310323415) (lf 9224416956638909235226) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 98966516727940) (lf 7600977378459460927516) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107373) (lf 1157552657113350158) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 111060070252556) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619870) (lf 9224317884044176670758) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 52231030431767) (lf 8855220876281263800364) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630279) (lf 1157562554328760358) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 9224254820455253835790) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 9076897073632771997770) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959808045) (lf 8043708259921224646714) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 7231817306008113594376) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161131920359472) (lf 16375513110) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1216014783430656015) (lf 9371765723749927010320) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443220149) (lf 141303753916449) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 747674506507763724) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 7305793448880598712356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028833030774806) (lf 9150485867354883948574) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325179) (lf 141301337702422) (lf 17114325179) (lf 17114325179)) (node (lf 104575551798932480008470554) (lf 693632409685639182) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3318163) (lf 9224263857341322543172) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 9298086849239174463532) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 17248600134) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827033) (lf 9224317870850037137422) (lf 1827033) (lf 1827033)) (node (lf 3506485) (lf 9076897090125446414440) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 103365905588364) (lf 9150548940839411433544) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 9224110701968642834440) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 7231871359099246788634) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842271574581174410) (lf 6715389545532692463640) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639541) (lf 1157560353292206088) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 8560199067492894195748) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6107389979) (lf 9150368779262130241576) (lf 6107389979) (lf 6107389979)) (node (lf 1548449) (lf 1157533966220705818) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 7453178238191565750286) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326223) (lf 9224471022924181962820) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682362613892) (lf 9150422825756193669166) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 1157559258746617938) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 1044919782924828694) (lf 1925349) (lf 1925349)) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 1144026468625399884) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465350049934) (lf 9150539936938691559502) (lf 104465350049934) (lf 104465350049934)) (node (lf 7583965257) (lf 7748524298456525225992) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511283) (lf 7748524308352129875994) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 114910844559501) (lf 9371657643955939688476) (lf 114910844559501) (lf 114910844559501)) (node (lf 8254906427) (lf 1098966829160628236) (lf 8254906427) (lf 8254906427)) (node (lf 122609976631495) (lf 9002758782482003574796) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 9076897052742051069988) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962124) (lf 8855364989270316662824) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857270853) (lf 945846092506480676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 9224110705267177717774) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 137452242026566) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 9150548926545760272430) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 7748263089678137262088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 1044926379994693654) (lf 16577781959) (lf 16577781959)) (lf 3424597)))) (node (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 7896134305132256542774) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 738665108095549448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579047833768) (lf 13556596758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6346382602072256233604) (lf 6862963493724590800912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1491124) (lf 9372062999808240975958) (lf 1491124) (lf 1491124)) (node (lf 7718264915) (lf 6051171644292049518604) (lf 7718264915) (lf 7718264915)) (node (lf 1144050661371723958) (lf 9076897047244492931098) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116560313417860) (lf 9372026939125384740892) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058205) (lf 17248141326) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 8560235083095773691916) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 134151559610406) (lf 2105473) (lf 2105473))) (node (node (lf 855771900802187406) (lf 7527109346167288709164) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 179225630408775) (lf 945863684692525124) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070879) (lf 9002902898769591320590) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 9003056058540317540434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989886728962057) (lf 3506545) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 19998916652) (lf 9371909862027747311674) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769924) (lf 84671522357256) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986913395) (lf 1126034055449444374) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365063) (lf 7600977371862391160848) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187381) (lf 141296371154952) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206611) (lf 945832893064855564) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641238713) (lf 107763145932836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563877001) (lf 9371873817837565493278) (lf 14563877001) (lf 14563877001)) (node (lf 12819226783) (lf 141303619682326) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 891790796242731022) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 8560235113882099269700) (lf 3482023) (lf 3482023))) (node (node (lf 160532187676709) (lf 9372026947921477763116) (lf 160532187676709) (lf 160532187676709)) (node (lf 8486466154191170060422) (lf 1157540566511796298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810649) (lf 9224416950041839468558) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 137455329034356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454313395251101828) (lf 3309947) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 401455) (lf 9372026963314640552008) (lf 401455) (lf 401455)) (node (lf 122609439694991) (lf 91268592222216) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 91269800181786) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 7527091320773662916632) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 738678858970333196) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470535) (lf 6125057699778824273932) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067163867) (lf 8560235096289913225252) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407060603019) (lf 7379517376979811090472) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105529) (lf 1157540563290570778) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 9002704740385986658318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 111063962566726) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 8855337970971087274030) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455614601) (lf 1157560359734657128) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 747687700647411734) (lf 1925315) (lf 1925315)) (lf 3457353))) (node (node (node (lf 1206988891270283277) (lf 1135043458626453624) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 7583703085) (lf 9298122896727891165262) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 9002920909869565952008) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 9076689881661633511450) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 7379472334386467536924) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845873339) (lf 141296773808142) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 7453367388276404027404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 8560172046994641551398) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10478164998020239958028) (lf 9371909852132142661672) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 1157562554194542628) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 7748380186566983991310) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 8560235117180634153034) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981128999046) (lf 9371927869829187059758) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443753096) (lf 9076428662987640897544) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 891820483057057814) (lf 1908841) (lf 1908841)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p36783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c0df513d8f9e1e2c0df513ba10a079289cc7890f9b20143e651378c22178289ac5fb0bc144ce0558272a2631ca43968a2d0e5e28ac3008a1b0c06259402c90bf023921163e38857108944be0258051001544b659c84eb176940e62eb9038a2571c04433873d0f6a0aa2894c4d30cd1449e0a786d116dd449651185951261448e15c81d8a24315cc0bf511f8ba61f1c42b8814a23b2bd41248b7a939b27343158a22a2370c1415151198c8a174a88bc263171d44562258bbca22717ac81c511197aa443e0828b3ca21b0c140b4510b80d2002a817c42b205d44262e685c9003200341ff48a38856092406f88a28e8f215c3a351078e561ca437685570e6d41de3cb9077074144161b18351005600a4136510380da002a880c57b02be062a87fc33502c6068a87ec28f038208ba86ac7250a1a162c2d943278a1a1c9416a83270d020d1c35990d50f810f061b583c0a1d7121487550fb8b7611aa87cc3510b76068a0aec15d001543de2f28394a1eb01a405148078b661c4c4368806a1d306c42bd90e8a1e71ecc15550f183620c641988366a1df179c0eb50ed850e095a875c37f07ed43a62cd85d0a1bb0da423f859b21ce43742e8840b0a3a0e52572cae315ca0d9a31ec72f0c79439e2ba8577072943963df83469fbf174c7ef823ca1bb11fc86e85d0a1c701c423450e1845e08d42fa8200a1bf0da41c950a9a1521a7a86ec3d708c9436e1b583a90015436631285e0a1af01a404f50d58e7a2142869c5b30ee2219440450d190ca1eb2867c6e30ac143360d88585013a062a865c8650fe9203e3a0880f0b651fbe40887ee90db21bc43650c9846600ac1fe50c78a461b0a862c5bf07fd430e2f28392a1830c0c16682a2a17f0a3c18e81c104a12dfe5be8b7f06cd42f60d990af0b920d9a85dc17f05561dcc42987b4a1730c741478366a16f17b421f419f835e067a823c117216a411a84fc369213d42d629090aea1670ae408b502d880a40b411f50b1836614940a050af83660502856c333060d42ae0d78335033d1d463a888590fc942a62ee85f90bee00b4005485f900a217a829c5d320a6078a853c0b90ea61f52851c3132145429605c87910ea721243a943b986d60ee2851c7230ae60d1c0bf87bf10ca1dc2850c347107620f43e1509f898a12a284ec865106d426e1b483d90771426615c82bd19d1425e2f585e0a12b40b4203509385860762848c72f0e561ca454586291509423e1b1835104dd41be837839e9fe320143ec47358e6a3fc2846c25d0481422e1308240a1130084069508783c606f4842d0430f19420e0339048a0d31cbc39690688e731ce43d45081881241fe8168240a0fb407c1cf507b8e721e5a83cc797074641de39c87daa0eb21643a8507380220752838c72f0e5a185c30c83c304060e7c0f1906f8fb220143ca4ba787860f1c1e68ba715ae004c1c8506d8026002a835c36f078e0f345d3906715ad28a6397872d0c0a181c51450698c0a181c54d506780263ff281ad0350ba5401e42487e68e6f1cac39490070dda1cdc833478b8e721e2a833cbd5020e2d92832c36d003210dc1ca5063837e4186821879ea0bf045400547f3900a1fca82ec07b15e91fc641787f0a0b70f6430b505984c608f282bc1e120ab174c829c78f10b2205a828c2070379413e13381e68e6f401c39587290aa61cdc377504d88962eea825c3c7073d412600c800aa08f006c08f5045898619a2821c8570f0541068148406a07f3f743f3503d8e5a1cac2638668808b011407f503b81d200844e4c06701a91cde4e482f10a521cda809c689140d3f3e3408a888e6f1cdc40c87350f463f4a39bd0130bee3f4c3d387370fd22f147e78bb6a0271754809903917ca3fe45f150398e5a1cac81bc2bb0cd540d640e9033a0561022809cbc51fa61e9c39b87e90812112c5db85f316f6404c1038bdaa06320647fc49c986a2076c1b1826f05e214a44e48bc4a05f101c80d837893933f4c4e4902d8f4e40ae40287e89393098c4e48408a0531fa42e987371039404e0ed835106c609bc397872906be08c41318fd312aa256c3d386270e6e2f143f48408a0231cc43e3837a93071cbc39687291316260c3148956a00f1cac3948623200e1bc480885c30b76157429481db06a20d8c13785db04c6272420487e50e661e3c80982a29393076c397872906be0d442258bb7202e2f9459e82d3058e272431389cca04f019c014800aa04b112c811c40920430e8c80fcff30fc94076203837d20371f8c80cc8570f8d405e396872909f61a7280ac20303c5404e16281e6a0232d6c0818b34a00f0bc42ed87290e5a3f6c34f900704c63f4c3d087a30e661cd43c7881917ca079c1638ff9167d403e1318fd3201b1e84399878f03c5402e397872913f627fc3138408a0130b1c0f250078bae4016396872b20070af43355001801a177c7ffc0671ffb00840054ffb80ce002a7fcc63f0ba53fde2e983a31feb205c7f9c8590fa53fc63d1823e9fdf174c7ef82409fdb21243d14fdb858a0bc47ed4feb8e6a3fa640c85d29fcf1ccc3c781e69fcb140434e4fe39fa63f862e98fdf8f463f7642488189fb7098c7eccfd303ce3f5e3d08fd590b21e3a7e9c26304813f4613181e69f9f112c2044fcd85a23f2e2fc869e9f93098c5c54fc786c60d7c0f482309f8b17342e483a507e9) (ReplayFast.packedGroup 6 0xe841ec8bb894371bbc5f04a0b8ba640fc20249cda22609424cec06d12cb009c005493186f244e40dd490f81ce1fb63f6875c91c71cb43948a730e5629d432a8653141e299c089810d123223940d48573062605fc28982db027622de3b888650ecd21ce39f883a8ce71b1c394872b14ea170c2dd835906a20c1c2b08a330da229a2310c36306b2094a30fc173048601dc0548af48a1b17c42fa8ad715860b1c55f43778c42175430f41cf958e2b141e38ad0832f20f43ef413986c60d7c118823300223ff2060c72f0e5a1ca438f8a2b145a030450d84770a22180428688e303560b6c0e7899d04fe18dc41c873d0ed204ec09c80750e52143447180c1143617341b28363005e00cc08088b682731ca43978a2b0182286c23b872d145a18043958a2f039e267438f827f0c6e20ec39f880d0f8620e439e8769106e1cec3b8813917c61954505850d11c60b6c0d583770a22044c09b8197121d073e394872f14561cb451680c1143618043958a2f06c60d64339865514162f6c129872f0e5a073c0e086208fdb1cf43b4813a8ce704e45f1450d82720ddc394872d145a1cac5178be30caa0434505442d8456075209cc3770e521cbc515872d145a030450d860108ee1cac517871f0c9604e42f1866b085a267413f83110c6e20dc39d88630e0215cc089890e885b04e42f1872d0e561cbc06086170cd617d4310864b06ee1ca41b1835f06b243f40e0802f04b6450403a87290e5e28ac3968a2d0182286c300851108ee1c7c16d86b510a21cf421681ab0eba243c04a88b7050a039a216c7290e5e28ac3968a2d0182286c30085110e5628bc38f914686ef1cac3948a2f0e5a28b451286530a1a04e6394872f1456030450d872d145a18045ed40c18e521cb4516872b145e17342e48139005e0304512865317c603148a883fe818b1cb439585e90cd10306394872f14560ddc50e84730e5628bc2b88139005e1cb4516871f0b9a17245138371018a0ff42ff842d018222dc1428637106e1cec3f6842f00f2243c08984d3141619545f140c18e521cbc5158139005e17341b2836301fe030406189cc885b173409c802f0b9203141fe85ff144e0dc4394872f14560ddc50e84730e5628bc2b888730e3e0d941b18fc500ea10bc3f6873b106e18dc14288b7210603fa062ca27070e0dc4394872f14561cac5178377143a2acc2398571027200bc3968a2d0e3e0d8c1af835107b219cc5ed860312ca08cc2fd82011f8a01d4498842f085a1fb439d875b101216cc06288b7050a44cc07140c58e5217341b2836301fe031c06291249f8b1ca41bb8a1d027200bc2e6836506c63f12513c72906ee287409c802f0b9a0d941b18a271f8b04048ad88b6944f289c498c72906ca01a403390f916ca2c7c498818f1679289e00a8139005e17242e683f70ce61ca4439800a8ce71ca409c802f0b760d941b1835f06b20d4401483ad034a42f459e8a27126204a44714377827200bc39488730b9a17242e1836506c60d7c1ac835106ee2594339837f21d610fc222806b002a002c01480ff217a22dc01888e28ce71cac3948a2f0e5a28b451286530e5e28ac1bb89650c062f6c286cbe3089f178c2864377827200bc396872b0b9a17241b1835f089e2f8c1bb85ff07fe08d41bf8381058619ca1bbc44f17c617342e18bdb0c2614341bf837708891436396872b0cd10dde1018425027200bc1e185cd0b92170c256837f21d62e8c21f837700d61f1c3e487310e661e343a4850d0e5221cc511c0150015143609c83c30e5200a401583a9007a2c7c5c78a230162077a227c139005e1ca43968a2d0e5628bc43985cd0b92170c1b2836306be194c32a8a2514160dfc8758113087e111400a806b001600a401580ff21fa027a216c7290e5a28b4439850d144e0eb4005413995a61ca43978a2b0e5a28b48a5860312ca17fc3958a2f0e3e453c8a9805900ae238c45b81ab0a2611ec8988a1d0ae2456c03a80e70eb61d743af873b0e7a1cfc3f68769101a10bc21681390b660dc42278a231f8a289c35084e917c9456e394836306b22bd403d8257133944c6394872f14561cb4516914b0c06259402b88b700b2238c028804b22a6453c43985cd0b860d941ac915b088a110c1bf8af52262267403b890f22bf062c8aec0710015456e394872f145611ec3968a2d0a2606ac439807501ce1d6c3ae875f0e761cf439f87710ed21f0c4068139032e243c046800a832f1cac3948a2f0e3e16ec1b283510ae60c4c2d9817d068e065c0a181a1126145462f18668a2971ca43968a2d0e5e28ac3958a2f0e3e2b4c5ed83e507de453c8a888390e7a21448a9914b144a194c28786b4a2971ca43968a2d15a6454c5ed83e507de2e8c5db83c3095a452c28691598742455e1bd9155a0321f428a9c2d905b6259402c88e2a2972b4c5ed83e507de1ca43978a2b229e454441c873d10a21da4559872d145a1cac517871f0d6a1acc32a914b141604e48a051518e521cbc515871f0b9a170c2dd863708e611bc23d8a1d144622dc22280e908d5453e141828512ca015c45b514d8b920d7c857514b8cea1ca42e485bb17b60f945db850709d6289a5dfc535177d4526142847b0c6d451e18985730d6a1c048a2c84f10ca218a8a1cfe1047d450608688e2a197194c287856f0d6a12cc865884ea27b44f41be513f8e62)) (q (ReplayFast.packedGroup 6 0x1ca45558a890c56281a0bfc31302fd073e47281cf17320f345d050398c2e012c30c4a6985720472515c72f0e5229a43008a2a94d31cbc3948a6914bd24663018918a06f16cc0718fc51019400e2e1836506b2457c08c4fc58e7e1d7a401c5c90b760d941af8351215e00840d247438e86200a41ac83510de1dea5eec0bd00151cc63c18731102b20542e9495d803a0e524a4c01d21ed0b5e16b872b0e5a0af43364845827622dc0bf47ad90b2211a16bc2d70bb2401216bc7ad05ae17ec26384ad018a238c2e485bb057a0a7c16282d10a062f941df8ba317aa2cf432383c309ce1a44422837a85af192c0ca872d0e561ca438f836306be444c15e90050c42178c1188bdb171e2dec103898b131a25744a4857106160b5c8954ac580d243e23d6c0c50b9a17243d686f907e91eb606282bd098e1cb439485c90b761eb42ea85e317462edc5ed83c71fca2b1256bc5eb0cd523960e783cf11c92b162dd85c909fe1ca452c8ac3976e2f542718be4956b17242e683f70e5e1cb439585e306ee40dc43b4a73802a29be035800a949704044624a2b8c0e261a513c5eb03ad23a61de80151ff611a2471c7290b9a17241b1835f018a28ac52583ff11c600ac1198bdb17462b4c5c78209079e25ba471c007018a28ac5258a2702120d8c1af88e3046a08cc0f99039212d238e2e685c907fe1ca446088e311d22f6c534c60312dd0426396872b021604243364a67806a2b42525c44f144d28ae011802514561754519c72d0e561ca42e485bb06be0d4415e829f0cda0b4c2638fe4945728ac5134a2d8e5a1cac3948aaf0d022a82515c72d0e5619ac0898668944f000451382bd023d289e000872d0e5217242dd835f06a2131c15e81171276453401285010f5a175434e897585a60a7a49dc36306be0d641a88023217923a630081cf174223961e48bb491c71cbc39685c90b9a0fdc1bb872914c223a44c58037039d2306397872d06ee1ca455588e7130e297c303803715a1113e2f1872d0e56113c089866a90ef1cbc39685cd0b920d8c1af822f07ee17d430b40c589a6031241dc655061a0aa435a87b310ca213a41cc3ef07211f0e1be85ada27206f20cac5ad032a283c03a88e28df3178c80241c38e5e1cb42fa82250c3106560e18a0f144e1ca443b8ffb0329070e51581c3004e06520e1cad303862dec394836306be25d20cac5ad0bfe1cbc3948a6f0b9a0d8c1b280ff11820a1438f847b0c6e20ec39f880d0f8620e439e8851163e2acc3968a730e5629d42dd835f06b20d4459e90bd034a239449d851305b606540c986b50b661be41a34a2b941e01d42d688e38e5a1cac01788e317c6178c8014975845e2e3c10289748ec71d0c3b14a27802a283e1b181c30e520d6412d911d135d24660188ad08b5b070c31085ac8f6b00340054673831e2c5a2d6c1c30e521cb4539872f14de0d8c1af89af17b618043018a4b12ea08d4017805700a24474397872914de230423d872b14ea26bc559831104fe1c7c03a80a311c6039c03580690eb619cc39d88630df50aae7fa85d2854f009c0fe41c385721cb43948a730e5e29bc15389750c06070c00b872b14ea283c0eb86550bd6179c5ee42a7838601d40db87290e5a29cc3958a750e5e29bc38f82a71496144423b8601055626bc0e08a0f0caa0c3416b86b50b5a213a3d6c72d0e5619aa155c27f0622092c31b909d0f590a9e0e18075036e1ca43958a750e5e29bc155802f00ae23040d6828508f6039c3ad873b0f5a0a9c50781c1135e0c4412542a78e520aac02c88e500ae23043968a730e5629d432a82a68557070c00b87290e5a29cc3958a75055619543298a0f14ce070408987338b9a0d941b180a9014e019c07f42ab8386005c03a81b70e5a1ca4539872b14ea17341b283630556230407f80670e66246405385730626070450782d7035242ea399c1c3002e02545f186af8bd6424a155c2ab05862f8a155c72f0e5229bc23d8285035a070c03a81b70e5a29cc3958a750e3e283c18682d7054e239415587b30f6a1cec39e875b0f7e1dcc07183470d5e448448c46af81561cb4395872906ca060408590f90cda24ec0c88b668b5b1cec87942a78e5a1ca4539851305ae1cac53a830d0e5e29bc23d8285035a070c03a81b70e3e16ec1b2835105561ecc39d875b0ece1efc0718137068e02ac0c981a51275070e0db872d0e5229cc3978a6f054e18043018a4b12ea16b446086af035a1ccc0e181c1038a283c396872914e60b5c3958a75061a1cbc537860312ea1804525887705561ecc39d8767144e00bc02c88e50a2604ea513c5ff0b9a17241ff839509a62f8a512c5cd0b920d8c1af804b2191287601582328e671abc5f185eb0586006c0ec46af8e521cb4539872f14de0a9c3008a4b0c0625d42d688c10e5629d432a8653141e299c0e081c7135e187c08989188b5b17341b2836300ae0402153c729054e0ae450743278bce1cbc39685f504361862153c72d0e560a945ed85e70cd61ca43958a750e5a29cc16b830d0caa0a945ed85e7036e1c7c15387b30f6a1cec39e884f10ce1ad435785ad0a221bf452586450036174c0eb8611102e1ccc3e9878f102a1cc43e3872d0e5229cc3958a750caa2ad41868bdb0bce1cbc53785cd06ca0d8c30c8617040608ac10d83c302022e4446081e303ca0a141bc8327174a) (q (ReplayFast.packedGroup 6 0xc446241b9802a1db404a87290e5a1cbc555805311ce0b6c28980750e562ab443e85cd0b8617fc19382bd0ade002c034806b04f62a5408981b9123e17941898621087e2114017873284f71cac394872f155a1cb4555871f0b8616ec32990cb16ce2f1c24885310aba2a8a0dcc72d0e5e1db42fa8617038606e41ec87290b9a0d8c1b28015012a21f415e800b00ce03fc462856f10aa250c555805311ce0b6c28981ab00ea1cac556871f0b92170c08984d5123e0c4c0bf87710e761d9c09b8129153a0e942518a87154611c486941b98e521cbc2e6836306ca005404a887d057a002c03380ff118a01ac2b7885512861cb4555805311ce144c0d580750e562ab438f85bb037211945438595015e16cc59088090ca61cec13d8a948ed71dac41e879c908b06ac422456f8e561ca43978aad0ae615bc48f81131529281639687290d3d2526396872b2089243e2e6836506c6031c07f4855812a1cbc394887d1076288a428c91f0ae605fc45b813690770d940338ac48edb0254397872910fa0054005883b0eda2e3a41dc72b0e521cbc55685c30b760d641a8806700d201ac5848737060e15845948a470da22a8a3ccc5e50c2d1db6397872906c60d44055826104da2812227c29b14290d160f58274861b0014000872f0e521cb42dd836506c60d7c1a8802900560694119822f128617cc2f387990c2e2a7486d8129150e02bc57f4191800a000439787290b760d941a890db00522a1c55e81a5015e250a04ac7290e5a1cbc555805311ce0b6c28980750e562ab443e835f06b206441a28313061a0c4448f8a15137e060408990cd012a065446284750eda00bc019803114be261c51290fd03822524309802b10ed0646394872d0e5e2aac02988e705b6144c03a872b155a1c7c1b281910b5e15cc2b78571123e2a540ca81810226027404b8a15137e231432a827d050243e44a1844f0d6a17fc3b680330062297c51289868edb06ac487444f8356214442a873d0e821d743e0876d01c60d1c0c9813685031cac394872f155a1cb45558113142a195447385c90052008401390eb11c6297c227803315a90646394872d0e5e2aac02988e705b6144c38f81910052008401388e30bfe20ec35986b50cea192c13c828090771ca4396872f1556014c47382db0a2606ac03a872b155a1c7c2e485bb06ca0d4442788550e761d043b8876d02fe04dc48f81810342250c0948a9d0a021244865883b16572a540898a1491c717342e4836306be08cc1fe88c084f31cbc39485c90b760d7c1a8850705a62a7409580c083231ca4397805311ce17342e485c30b760d941a881a51286064413c8129153a1e642328501150e1efc47184a3098a2a8c21f819508062f12471c00100a61cac394872f155a1cb45558a950232194c0c08b67031e2c823dfc5cd0b860b5c81e85e9087d09e6394872d0e5e2aac02988e705b6144c0d580750e562ab438f85c30b762cd409b82810ece192c39d877110c605fc37e891f0d8e06042b08b2b0a6a2a8a0c8c7290e5e16ec1a88365034a250c3968aab00a6239c16d851303561cac556871f04f210dc3df8a9d02522bfc09b87670ed21cec39e8bd70f82247c0c0809d012e2cac4df88c5032209f41a347fb8e821fea3dfc5bb0e521cbc02988e706a20d940d289430f32173487d87290e5e0d8c1a88a8704e628140598b1e8f331cbc39485cd06ca0d8c1d98025075a2a1c07f8a5f118a00cc0578abc84f31ca439785bb06a20d940d28943000a014c473887d0e5a0d8c1af88e3050204a454e8799083a107c13c85d70bb6009401583ad1182185c11947998b9a0cae2dd83b308d50a06394872d0e5e2aac02988e705b6144c0d580750e562ab459f81370ca619543b38a95142a1cec13dc1130ee205fc48f42798e521cbc2dd835106ca06944a1872b155a1cb455585c90a02128c2aa8a950ca62d9c590818f167d083e2f3861683731ca439785cd06c60d9407f88c50b9216ec238847908ea2a1c52f819508ca10dc1fb410b8e561ca43978aad0e5a2aac3298655152a043450a405386c60d7c1ac8351217a003403a872f0e521cac556887d0e5a2aac029800b008e012440180410042261c1bb8a2b1286231416c8ab116722c5c1408193031e428c5b08181123d021e2af86c70df9014e1b2872b0e521cbc556872d155616ec1a88067034a250c029891f0216042454a865317c5014e0d38067005e01d439587290e5e2ab43968aab0e3e0d8c1a88573062605fc3b8873b0f321efc04389bf00a6261c16c827b068e0cac1948325140a0304523826d03b60a6c10781b91429014e394872f00b2014c52f88c504fa43da043c72b0e521cbc5568573034e01d40bf87710e761d6c033802f06c60d641a88087011e23140ca847501ce09e41408a05130e09b410c8252a1ef1cbc394847903521d6c2e4835f01ce00bc01990f3a15e239a869c1a902921644869817c96071cbc39485cd0b860d941b18359088210440378071081e2a8c07e818b21f22a1c462891f128602bc0a48b0297af17342e1877102fe01d42224bb997722cfc39787290b9216ec5eb85012193139454e50bb85b61ac409d885510221db284ecb81207e0f1c849c263171940fe1318b849703098c5c0496580de2592533c60514cd2e865da844b17812e664f189f3073227e2472c72f0e5a) (ReplayFast.packedGroup 6 0x1c4221410b8e521cb43978aab010e247c08580e10212239c0d58095005e1c7c28990bb0cea17242dd835f06a2008c1698507037103860858be2812b042c029809504f22be204ac0e100a6170c395872d0b9a064404a866c83231ca43978087123e014c2e182810212038443e85cd02260e4c0c8900308850646394872f11ce17341b1836500a60404462830d130e2304018819087271cbc39480530b86021c48f8113152a15bc140872d1556042447382db0a260384085887d0e3e17342e4844506e217a425a83930fea0ff439d85ff109e1ad2140c72d0e56043c088866c84f30384394872f0b9a0d8c1b280530202231408585c315aa037c5908279003a111213cc7290e5e17341b1836500a60404462810b15aa170c1ac8087123e062c036914d11ce00c44c380e110fa0d7c0058027050229a411740e18e521cbc2e6836306ca014c08088c5021617241af82d715aa03844c3803121e5042e394872f010e247c3958aad0e5a2aac329865516550386394872f0b9a0d8c1b2805302022314070872b155a1cb455590bf142a195423a40e1832a014c397872920ba26fa043c0530e521cbc2e6836506c6038408088c5010e065403c8af4810f173402980870b86110a070c72b0e521cbc55683130ae61cb4555802f04f22a54227810b11ce144c070417b8022002a085c44f0e561ca43978aad062615cc0d4871f021605ea227c08700a61cbc39485cd0b8616ec1b28351028606844a181470292291c551855d089e239c08587bf098a2be45d28bc7088210ac0ca4279810e1cac394872f155a0c4c2b9872d15561c7c2e185bb06ca0d44329850f04f2050c0d0894302922a8c2b0855d0d8e124437e88670e7a1fdc25942798e521cb43978aab0e562ab432983130ae606a438f817b82f604563bb874110d61c02070c1a905b604ec45b817a810f1ca4396872f1556038454a850f0e562ab43298115010e01c40a183130ae606a40b9887d0e3e003c0bd800b02321dc402380490e76261c515884f05b21ad2070c115010e1cbc39480e1154615540388b3d00a617342e485c304f2135422282d684f31cbc394887d0b9216ec1b283510026002c0108025034a14044a18a9d0252239c08584d3177104563978729010e050c13c8115152909e6394872d0e5e2aac1b1835106b20d7c85e88e705b6144c2e6836500a60404462872b155a0c4c2b981a90e3e1724329847102f61cec3b98767109e1cf409d86b50fee00cc2ff84b514be0dc41ff41158e521cbc1b1835106b20d7c59e90bd11ce17341b280530202231404380e115461554038887d0b9216ec08a800b0b1a16ac0188987144a0c34308850104f22a7409489428b571ca439785cd06c60d940298101118a172455d819100f243ac507458d8e521cbc1b1835106b20d7c85e88e70b9a0d940298101118a17242dd8a5f118200cc1868acf0a02432456341158e521cbc1b1835106b20d7c59e90bd11ce17341b280530202231404380e11546155408a8a5f00660414567458b8f8e0df208ac72d0e5617342e485c3070e0ffc26a81150bc619aa070c08700e21cac394872f155a0c4c0b9887d0e5a2aac38f85c90b760d941b1835f06b20d4429480e10b5616342c8858b150e250c54e81a5019e1174283867502de002c13d800f217a239c47182db0bfe17c4359869f109e0a6c39d8a150f66195415440e18a52021c038817302d6050c2008b3d0e561ca43978aad062615cc0d4805310fa0d8c1ac817b0ede1d1440085370922095c4df80e10bb609e4005801b223909e62dd835106ca0694397872d0e5217244018029004e239c280869d04f103862dd835106ca021c038817302d60694029872f0e5221f42e685c30842108c22280cf018b0074005408780a61cbc39485bb06ca0d440d08943010e2a8c0a4859115ba031447387290e5a1cbc55582db0a261cac55683130ae606a4029871f0b9a0d941b1817b0ee21cec3b38809027616cc01780e114950316394872f06a216ec1b281a11286052402985cd0b86042c5b382d7018a1112043c72b0e521cbc55683130ae606a402985cd0b861e7435888e7021605ec5b3877705ae1d04435808708891ac659e87290e5e0d442dd8365034204844a1444f8e521cbc1a885bb167a0d940d089430e562ab43968aab0e3e17242e1851305b604a40938a9d0182128c281855f0cea1b1c3588655089d1ac618985730dfa4514358485186b20d4431183068f3b040c59e4087862615cc38f85c30b76192c2f48949010d1db603e8af48e6701bc00544718e521cbc2e6836306ca014c08088c50fea1dc43958aad0ae606a43968aab0b86194c287817f096a01e41b88445141d06e654e868101810256269844480a71cac394872f155a1cb4555807500a6239c0d5851305b611c442887290e5e005404a887d00161cac394872f155a1cb455581b9142a1954046847585ae2f8a238c72f0e52014c4738855128604a454e872b155a1cb455581b9142a195400a876d012a21f42e485bb04f6140c005806b0f7e2f8a13dc72d0e523f320dcc1b9002a0254394872d0e5e2aac02988e705b6144c0d580750e562ab443e82b90ade002c033827b02761d9c3b4873b0e7a1dc43ae817f123e022c042808d137e23140ca827d08ea039a13dc72f0e5217341b2836306be00bc11a80ff130e)))) (q (q (ReplayFast.packedGroup 6 0x14c5318477155e14441cb860107a61f84408883f0e561ca404380530e3e18844e1827f0c6d025e395872914c60d942e685c906c60d7c01780ff119200cc0a088ea810f04ec394872b0b9a0d8c1b2809701fe23240d6830f072e17242dd835f06a205040d288eb128a00cc0188a63131a021c1d28a8b062202bc57f8127145e07a413640878e561ca43968aaf0a260b6c043835f06a22a840948593167e04dc3b2886f0ffa13bc33a86a9145a2ce4517832705a504ee1b1809706a209cc55e87290e560b5a04bc1b70e561ca43968aaf00a600bc10783a9012e015c02a898d11d6180c16c82130356144c3b5813a812f021c39587290e5a2abc029836306a20a04301898d0432025c5c883451641025e394872b041e1cb455780530502180c4c6805911d6086446481ad012e0ea4017836306a21ab4355813b0ed2214c3ae80e504ea0b5e1328a0884270b641094281861e083c1f2828106c60d4416b82190bf609cc0fe42d7962e1cac394836306a21652107c01b061e0a0439587290e5a2abc029836306a2298c300820f162e0b5c02f82190b2b2e341a2c26706890b5e1b285cd06c603f4187820f00a61cac394872d155e298c300801b0502220400582d71671083e397872d0be6083a25ac5f7202d0c3e1b183510b9a16ec23582730621026621b806b0141025e017872b0e521cb4557805306ca17341b185b10b5e11ec23988c914ea03f402b80550132025c03a898d11d6270c49182d9061e21121d4c0530e561ca41418285131a015c46442818b760d441408023004a17341b1846b04ea0c42140c72b0e520ea453183650b9a17242dd836306be0d4407f88c9050200ac0a081a511d625140198abd015a0d1613a8a088503014c39587290e5a2abc1d48a630c0217342dd8345162e2ed41408bc108ca113454543458b9a0d8c1d4872f0e5a16ec1a8837708d60d14188c72b0e522a2c188805285031ca439585cd06c60d9407f88c900a61cb455783a914c618040008881162e2b4414081cf01be17b41c8843715e50ea61d4872b0e5212d4545458d90221d82022c3650b9a0d8c02244b580020014395872900a61cb42e485bb06c60d443158a0904ea24ec0fa8023005623ac51790a909690ea62e685bb075211aa2b5c28508f6038a29bc72d0e5217c434e44b58a0e15ba188c62b14110b5e3958729107601a403389450ce62d820bfc531154d021e3958729110217342e182d7010e40142ea85d70bd212d4539843e810f021c395872906ca17341b1835f00021abc188802b0052009411780ff119205fc2f1858c86231cac39485cd0b9240142ea85e90bc60fd453181cf004628ca0cdca2f011f1a842b74087811e021a04ec00f0015023e16b872b0e52220400a808f013a002a0bcc5e302ef17c42f0409d85ae05dc394872b0132232404e8923002a01d41b1835903361004029847b035a1cac394872d155e17242dd893b100625141888a8b08162a9c2b58591029205e43b7877910de1f1440088130a6e43542488aa107661402188c0530e561ca41b183510c5609bc504419b822e0b0c129417780a61ca439582d70132232423d8285013a248c047801500ea22041b285bb06a21be4188814314461c040cd8343151605dc0d28944868717342dd846883370d942e4835f004200a40a08ab509a604620bbc1ad015e165407187590ebe21bc41e877b0eea066c1a181768e031cac394872d155e014c1b285cd0b760d8c1af835102fe0a040118021046211940d2898d1516251430180af162d1be6396872b0b9a170c161843f09a619b2188c72b0e521be455383650b760d4418881a112891be62e185bb0f7e1572188c05308f60a140d6872b0e5217342dd856b029205e45ad877110ca1d6c0718451015611a4545428180a61cac39485cd0b920d8c1af823507fa26345338a6282ff1cac394872d155e014c1b285c906c60d7c0158025046205044c6891911d5045616b86b5002a01d41b586fd02fe01ac0468089022a1be43578bdb0e561ca43968aaf00a60d8c1af86030c022634531823500b20af408b41158c96014c39687290e3e0d8c1af811512422404449827f062206b423d828110c621a439d873f0eb620dc3d780e72292092c01785ff0c0606dc11a88f8822b192c38f81a9062604520bfc36b14461ad208ac573022a05fa37ec06914451ad6396872b05ae1ad42f491288df70dac00983db07211ad62e686b38b861112358c5e9129115be3958729145a15bc550461190d620443bb45ab8be60ffa2c6c72f0e5a17cc30c456f82562d1225ac5cd0b8617842f4844488eb17ec5c74147828e2474489815511ed051e0a389350292290a238c2bd0541113e3158a3c872705545b7430d8c56266a070c0e103290a06395872912461c7c2e185bb0e021bec2b486c70ac2247213cc60305b2428431b414f80a61cb43948a490c0625a20a3c14f028e25020dcc5e90bc1042e394810b1219064617c823e82171cac3948a0913fe449c4ed4109829e2dba070c72906c60d6457a8257012b0254449807d114d025603c807b1201021e1b183591399014e39787290b9a170c1b2836306b221f40298087123e062c04a800f01c2042416b810b004a002c0368b0301fa0f6c02e410b86b2014c2e183650e521cbc043891f01c20b5c04a800f031621f42e6810b0016) (ReplayFast.packedGroup 6 0x164e3ca88050eaa02dc05c859302aa1b5c5b745938c3e24221c9c365015643e41c98261132a24944c7815516c90e4e3958b970b262d320bfc0c901561cac394836306a216541398393096205fc39d826517ce27cc4f886cb13d514e6380840482ff0324055836306ca17341c9806901fa12c41a8840104e6165439583592202059c29c817f0e761cf45f386730e7f08dc36689f08e7b1cbc4d9862913251cee22880c88a730e4c03485388e031fa440287a70dff099411e4393819216542ed872b0e520e4c37786ed0df30bc429486b388a210243f488050f4e1abe132824087270d8c055835104e60d64183839308a219ce13289d0872710042e185bb0ac20d9405590f90e561ca4132845109de27cc4f889eb061b1b341c940c9861a165458f806d00de051c5c487370191051e2e685bb0bf6118a064cb1f00de019c2e685c306b201b4186859516b60d940c580c90e5216ec1a883070ac22f3c0a384630e1e17dc5e5459385f2164c36589a28b2b000c2e685bb08020d0c033806d017a118c2fd85390b2a1cdc5c745958802170c1ac8365031605fc2e684430b760d4418385610ce618b42ca8b650d5b14d45f346ab8d9a2f9a339c4010b8616ec2b0872b16ca2f9c29a85928c5b2d9417c8be6861b0c3458f806f1789113e5ad8bcf05f2170c2dd85610e56113c3878bcb0bf22e2413185af93a61b2c4ec444f8e52014c227810a8adf0f1c1bc430d8bb61cbc39587290b9a170c200856f163e019c03684430b5e1cdc37786ed05e214a41868195080e1fa440287a7048218b43148a64861b170c1ac836503160d8c1a8830d04ba09bc84085fb0cc3112c5db430d8e5e100418686610ce642043138af500fa242a339c72f0c5a18a43b6891a8cc317542e6800306ca0d8c0bf911d02022e3c2d8c21903a90c36397823f0f4e20143f48409061a189c3168996861b1ca418680528b5f0d640368351060e10042e185bb0ac21cbc3948be716ca0be429a8a371482189c52145959222187c45c459393421b344dd456f8a72019c58f453986c60d6412b4537a12a08fa084c1090a5b18b4315805282131cbc085862713aa242c36b81088a2722b445f80b3112d14363878bca89df1cbc394893f127a18a449444b18bb61cac39486ef02ce1bb223bc5d31fea0e7a1fdc9dd00cb294c3148a4c80c70194000806287f319842f043d18c6210141d4d02b10610d162ce871c8623272c80989f683c31e3c414884703c218bc301868c861f04f408e414186de05c425585a50349011e023814085b70fe42e383fa85af12142bb85d0850306cc0d2427f891a03f2109c3130dfd083e00985e51071073e2da85b9088506ae28b85a108fe17420b1c00f0b8a16d419a81a1034a058c7fe419b833214e43a187808277006c87740e586de131c254408f80d61072043c08f010e1cbc396872b0e5217342e4836306be0d4407280210052009c1fb8a63039e0ddc117826f0bce282430b8b81207e17c41e482d30a1a28ba072c0e5002a021c033819a81cb039400785c30b9a023c09d8441010e01bc072802103371cac3948881001504ee04380e500421cac394888106ca170c1b1835914ea095c4e18af5223a01f400889232206062a072c72b0e520d942e6836306b2040446480e504ae1ca43958a7520ba270a072c5cd0d66023e394872b0b86021c00e808f00da0d641b28067031617341b1888101ca01bc09d810102ff17342e1844301c104ee2f283ef08860e42047c72b0e522204047800a826f41dc0f2408f86ca0d7c04385c90042050401380e502521794397872d0b760d8c1a8808f05a617c430c8537045e140415c84c50239023e394872b06ca0d7c04385c90042050447580e502521cb4517808f0e5a1ca42e485bb0a0e17c434f40e58e561ca43968aaf1102014c2e685c90276039409b86010c06298c4c6912f07f904de072813b0e561ca4440801d0016021c395872906ca17342e4836306be00840138ad107fa08cc0a08a63131a00dc47540e58276021c055872b0e521cb4557805306ca17342e485c306b2019c036818b124606a409b86010c06298c4c683fd00ae00bc1d48059119223ac23d82db0a261fb407241378e561ca42e1808700ce0d641b2806d0316000c1b18af302fe131408f82b9026e2de20bfc08700de2f040368b610e561ca42e185bb17a215740bf417588860e3a09dc371010e1cac394872d155e2204029871f06ca170c2dd8359072e00a40cd8a6308ee180428883d115621f743ef8853107a202c3fc813b2106002c579806d00de2d840c58bc1124605d42d9852d154e157424884c509622a6209dc013003e04ea0cdc3db0e521cac04380290276007c44083650b860d64841800b00da062c1af82b9208d04ee043872b0e521cb4557888100a60d8c1af8359046a26343018b7921062bcc09bc2510492270a094c72f0e5a17cc04bc3d90f31021e58f830f06ca17241af8097010e0f940a0872b0e5223ac394872b0b9a0d8c1b2830f012e021c1f280ff119216ec1af8351034a251405680af14122a2c1d28aa10a6e04a42b78abf145e00c416981e91319049e00a811c810f025c043830f0e561ca43968aaf00a60d942dd836306be0d445ed8603131a08d402b8059119223ac0d28945015a02bc5048a8b1f8e0e940cd4097812e1cb4187872b0e52)) (q (ReplayFast.packedGroup 6 0x1ea400580cf022605aa3d4c42507162e0484e83788f4728044aa879d8c0e277a3c0c08b0bba176c2e685bb08d6108c2aa8b15020a2bfa3b6c35106be0b4c1b1835104de042409985c90b76141c88b8311168a1db40bdc5dd0aaa12aa0a7c72d0e52014c54f860312fd04261ac8351060e04240bd878116ca0be43ce870f029e07c4151479d8bf20be4397872d164a1e7415181f703e2275c4ea860312951e762fd85ff0e5e1cb415181f1029e18a452289670c0e164c518479993ee254430189f48f032dbc0818b4682f704242ff835906a20c1c04585dd0e5e1cb41b1835f04de2f9c15182c50f02445c0bd478185f20e4c5a6877b84c61c020bdc9d713aa180c300894b139e012e1188233009605ea3bcc52d0e5e1ca451c862914791da60d080da82130d641a883070e5217242dd81090bea17ec2fc8be116c22f7c5da870f05f2141c59c84eb147d16be3d486db0f7a2182084c35906a20c1c397872d0e520d8c13781090be217dc5f08b6121262e345da82f904821da44ed89d50f420b1431388590d421f4c2d7410986a20d64183835f02111dde397872913a21dd64ed862713a91dce0828b2e8ee3206c2e9476f968a1db60828bd88e8b1cbc39687451452285c3018a188ed70b1c59c476997c22d8417c8fd88e8b1cbc396896112c618044af473fa0aa0792099c13317891a0617882a28267022c2ee85cd0b760d8c1a881330be217e42fb826f08c62c7c34081390b261d143b28ba108962e1439f82f104821e8442c878f03ce078c1628207053e0ae45b9473f8e5e1cac39f86270ecf27543668a028ecb1cac39489f313e21d8636686cb21011a062f885f90bee2c7c04585dd0e5e1cb484981390b2614b4340875d8c5225dc5418607149911d64bb89790c0225aa0a3c72d0e5228ac4c54133963e04cc0a3847517ca1d740fb82a305e209043d18849103244645f3475f8e1e18ca3aec1470bf617d439485c90b76141c18881f10b261d1438789f30e7e2e823a2cbe1222a1d0a188c72d0e520c423a1c72f0e5a27bc4f6860113b911d62fd85f50e5a1ca42e485bb0a0e11d45f285930a5a1c3c54480531502294c300912c8e7f28ac47246818e5a1ca45158a8888eb16ec2e485070e5e1ca45f58bbd222a2d1c2758411950218a453d413381922c7c39687290b9a17242dd836306be0d44137873f082217cc231850705a61d0c0998311862211d433f867d138d11d6394872d0622030434089f882670d7c1a882d30b761724283872b0e5241345a289c513e627c44f486cb026611d44f5816512511d0e2dd85c90a0e1ca43a1903f04c614b43878b2f09d62a02208c36306a209bc39f911717b610441b1835104de022c2ee872d0e521c3c0298a070c0604e44ad441186c60d44137873f222e17f4014808b0bba0d7c208847505e209043d388050fd2402c2978bd909520b4c82f829e88231d143f387e91092201440c87a7082209023adc7e50c661d6642c88288e8b14a439e844708111d0e1318b928e7f1cb439485cd0b762e5c5f582630e7e17cc2318bbd222a27bc4f9867f0cfa1d0683c81e68e7f2e5c1318beb0baa1cb4395836306be0d641a88be108ea0bc412087a310921e1c40c8ff917d219ac88982a520a22dfa39ec08b01b6059423a473b8c0225f2380d05503cd1b4640f85d28d9f216430fc8170ba516be26b83a28b2b2aa44c2860714b9164e04585dd0b9a17241fa906707f91436121902c89631b5c368808688eb0d7c1a881088823174c1c9c6d50d9e021a0bfd11917bd03260bf80c8861b109482040c98b8616ec2b0835906a20c1c39580c9179e2d6c17c830d17820e4c2d780e087270d8c1a8826f03da17e4286814e861b0d8c1a885f50be209bc1868bca81932f9c2e185bb0ac20d641a8830706c603242fd85f704de0384085c70f17c903265f385c30b7615841ac8351060e173423180c90482042c3d188491032174c394836306a2191482685f904de274c36989da861b1c3c070417f8b8616ec2b0835906a20c1c2e68be70192098c296810b08ea118a085c72b0e5228dc51e86cb1475042616982a281930be45b2408b8bb61cbc395872906ca17342e185bb06c60d641a88003019202ac139808b0dde1bb425890ff061a01ac20a841101fa062c12b861e811705fc045807117890386394808713fe1b444ed408b86c60324055835104e6000c1b285cd0b8616ec1ac830701160c3403580fd03160424235840f082a17ec070839304ca165406485bb0b9a02ac045830d021211ac2fd806b06c60d44139840f082a0d64183836501fa170c0c580e107262e3c132844700060a8c1628593209d04262e1835906ca01ac0c580ab06c6173407e8351060e09cc001872f0e561c0420882650212042c22788af120e274439f807715f91c062e1835906ca062c05583630b9a03f41a890f904e61cbc30fc0e104ca113c33988af0c3e241a339c627116202bc495444f932e189c4c94343933e23f403c889e861b05fc5e2408b819202ac1b18359011619cc1a1408b8e020d641a8830706ca032405590f906c609cc39585c3011601ac0c5844f0216042427789f113d60c344e8410982161cbc084862713f5113e13280c881170d641a8830706c60324055827302fe01cc045844e8e03170c2dd836306b21584339c06b04ad1656481861f1151) (q (ReplayFast.packedGroup 6 0x27b233cc3a700ca04242fd82650fce135c055835106c609d4396872906220b1482787970f7a207c40c881b140e19e42e9481b8e5e1cb433e862714012066396872913e619f44f748178e5a1ca45c68b93172e1c3c404c053140e180c4ad43a780ca04242fd82650fce135c055835106c609d42fb85f30bb61cac3948447074e10445c68bdf06220b140f387970f1e1ef442c88330f4218cc845870f05e2286a3f3c1090bf60d8c2f9808b0bba0d7c3d787e68ffb156439b47e780ca042413285f70b9216ec2818065015617ec1a8836304ea17dc2f985db0e561ca44fc8799171a2f7c38787fd17c11ebe118823300221cee012800a82131ebc2fc8ac306c61ebc1a88065015609cc2e485bb0bf213fc2e6846b02121cec0f8852d08a60c445dd473b8b76176c2ee85cd00ca02ac3d7846b011617242fc84ff06c60d4413981090e7a107c2fa87f90e760ff43f388038046002a400c8b5015e24b23fcc453176907de0fb8a808fcf17342e4838307e91046396841088eb1cbc39684748f5f17242dd850100ca1fe413280ab06a20d8c13a85bb0b9a11ac2f885db0e5a1cac39486a1058a1f9c3d781e70f2e1e3c3de8859103e1e8440086ef1006114c5de85931765200e397872d0e561ca44f689f313de27c44e886cd177a2f8430087a890030194178908a8f5f1ebc5c247fd829e1bba208c4110f66255c300894c8ff317242dd84ff00ca02ac1b1835104da099456185bb0b9a0194055846b0fcf1cbc39489e913ea189c4fc473b8e5a1cec3f347f787461fd67f987a08e7b11442298bae8e771cb439e90690e751fb649b89e1015a22f23f3c73d14ae180c4b647e18e6206fa3b5c70f0182051c3b58b8c8fbf1f7c5df8b5e8fbf14cc2978b5a8fbb1cb43948053154a180c4c047d9874618c43e3c79d0fa91f1600f81d487f71cbc39483fa8f7f1cac3948a7f15021b2c53c47a9a0de079a3d1c1e10fa91e76424882a8f07215c3c181ba8e03191438787008f033f543e447738c8a1c3c36d476fa23e0df23aec53520691d1629a84088e031b6c7f5885a8b2719242e944118e5e1cb43d141e1909220ac319417b951227bc3148a8282131cbc394841113d1019639485db0e56042437780650bf20c1439b8b090be217e42fb817b0e52176c39586ef060a1cdc5a685f903c105ee39485db0e561bbc1828737170a2e34376852905e2022c2ee872f0e5a17342dd855308c62e2409c85930896051c3ae908080cb04240bd8065163d1b3e396872900a62a7c3008a5883ef287c33f8a7c80cb17ec2e485bb00ca13fc01385f50e5a164c367876f0e0207dc0f681470e8a1a243c047018bf61c040f8879d0ee62ecc2738b308f3b051c3cc86290e791dce27184eb166d1cf6397873c8e03177404587008edf1ca42ed872b0dde0c142fa8bd1020e2d82367c7290bb61cac377830516d601940838bd880cb1ca42ed872b0dde0c142fd85f50dda14a417885cd0b76154c231859300ca1b3c12e81f703da1da40a387450d0a3fba3b4cbc117424202367c0270ed101962e685bb0e52176c39586ed0aa6118c29486ef05e2022c3978bcb17be41345dd906b00ca42022cac62714f905ee39485db0e560424377836306a205ec1378595060a1cdc5a68b9303c21ca42ed872b0dde0c1439b85f3171a1bb4294808b0bba17543968553171204e43b784470d9e102414d87e70cd621248188b908edf00a43b4c08b06ca16ec1a887688d9f1ca42ed872b0dda14a437782f10e5e1cb422383a7076242043a281470c521a243b945958bb61ca439586ef0dda14a417883050e6e2d345c286cf0b2a2e22367c44b222e42022cac55303c3041c5c5417b8e52176c39581090dde2c240a7c3050e6d04ce397872d0e561652084c1330b9216ec08481e10bea17ec2fc86cf058a07dc0f8850702f6053c2c98be70ede16ec2e485070e522ed45ef8b390c8a1c3c275805313f21a44315884d0edb3fc41d1473d92f641a452a414f8b7617242838b29162e2c945868aff0e1e13ac0a746cf83c217e42fd85f5021204cc36785930e7a07b43b6817b17ce1e743b7c76f028e1c3c5ec8b4509ca2eea0a3c72d0e52014c51581470c0a29823b7c14f0e1e1dba3cecb39020a2f423c0c67f12fa41a452b47738cfe2a6a3b6c5c90b76141a39ec5dd0116009c380c00b053e0d8c1af81f9038e003c87046cf83c217e42fd81090266022c2ee85db0e5217342e485bb06c60d445948273164a11ac586870f0846155458a84ff09c60c442968a8083c30424099836306a209bc38085f30bee1cf45948b1716122c943b682630c8a1c3c16286cf03c11cf62fb808b0bba176c22e80290e7a108a3b6c5f70be61cb43948b1716122c94131870f0622014c50383ab0c02278a380c36306a209bc0848133011617743b685f10f0204e42c9879d058a1a6c0bd877317ce2f6c3d48b851766192438047a98f321cbc39487af0f52111c1cc8b990c4e277a3d7cb2f09ca2e2a3d4c1e70f2a1e5c40287bd0fb220cc1cf86310c0218144c147998e5e1cb43cc47739f92098c3b9479d8be2164c2ee808b02720d8c1a8826f0bb61cbc39687290b9216ec350829f09ae14042aa8423084212a45f387a90f5e2f6c3d9879d14011ece301860513c11ebe395872912b6256436589528f53111c04585dd207e0e8c3e888570f8e) (ReplayFast.packedGroup 6 0x11a187c00f061d084e391821283530b9485c417d835205f2389c7210e25039e0d680e681c706b407146378e4e18da3bfc8110efd1d363de874c8e9f20143a7474b900a1d2a3ffc8530ffd208e417884290432164411474990b21d2240ec8571081204e42b88208ba720742e945b3902616ca406c80d0b65202e40585b290770da48414199834e0662140c5a505010d16394834490731cb4863427f836a09fa04cc0190131023e1b6808e906f0c5c876456b835a15aa415c727229120a61b4895c903f0da48734819836244023e0c36921851e6e2969090820306d408040fb836a03ea07fc1b501fd0e461b4839081fb06d407e418b8362062a20fc36d083d06960d781a4834306bc0d0463b8e5e18ea1c7c369071d0e561b48394894f0dbc25344a586de12921c6c36907190efe1b583be87770dac1dd43bd86d60ef2254c36f0951106e1b6841a88470db4211441d86da1072210c36d08411c2e395870a8d8b1cb4362471d8e521c72361c72d0d851b0639686c0834706bc0d1471b8e521c6a38cc7290e311c5e39487168e131cac38447078e561c1a382c72b0e09083e1b4820e868f0114502421184220d1c3e088530f35205e01483c08ffb019c07480a28ff3081c0f2446d89c614bc81144678ba63f74415427788da16e4233427184e20d3413b47e9895a0dea0e1c327008a1cbc3968619038621da3d7c18f125105fe0bf852d06211e5e7f987848ef31cc40dd4769a0521024294876909570dbc25541f78dda14a481a417f82fe1cb439481f68eef1cb439480531512180452946db8db6217c3f4473d8e7a112c588476b8e561ca453f8a350d9a2a023b4c4d71fed1d5e8aa83a08eab407c204458b8fa2215c2c54743a2ae0e7a355d15506f119fe02285e08cfb037c05b4679801a442a339c0450e5a1ca42e485bb1fc90ebe257837a870b011439687290d3e1a7413ac2c509ae1d020f9c0b903e31ef43ab4109a14a079a064c8050ea9022e27583a280cb17342e4838507e9012e3bc8776808b011404585dd06c60d7c02585f503e607c4005829f038e003c11a404b808a022c2ee836306be012c2f987ae8097042403280ab011617742ed85cd0b7611ac025873d0cf21f9c40c404b80ca09942dd85cd015611ac1a8836304ea0424022808b0bba176c1af83af0fce19cc06485ff00961d0a339c5db0e561ca418286ee875f019413285bb0b9a02ac235872b06a20d8c13a89f10e5227cc1ac83af060e1aac4e843af8212176c39587290dde1bb48838679075d0e1e49f80ad118505fe396872902fe3f3c060417f8cfa1a245104045808a17ec2dd85cd00ca02ac23585f50bb61cac394881702fe1bbc376867905e214a439e847504ca1da20bfc045102e0d8c1a88065015609cc2fd85bb0b9a11ac2fc85f50e5205fc20887f917be2f8438789f282ff09940324045870e0d8c1a88065015609b408485db008a17cc2fb8265171a2f7c883876b17c20b140f387970f7a207c0bf4045870e042403280ab011617742ed872b0e5217342dd846b008a1f9c06485570dd903262dd85cd00ca02ac235872906c60d4413682650e7a27cc39589f10ce617c4064867e8ce719cc5c6467f97961d945f540c98b76173403280ab08d60d7c1a8867505a619fa022c06504ca16ec2e680ab08d60d8c1a8826d0e561ca41ac80c90cf2011418385f105460b1440c89f313e227443fe86cd17d52066032881908a62ef240cc35906a20c1c40c82f908a62d5a40cc26506c60d44055826d0eeb1cbc39487748ffb1cac39489f313e2274440c86cd172e1d045de40c980ca099408485db0e561ca439e80c90dde1bb488383af85e214a48408b88870f17fc1b1835100ca02ac1368109011617742e685c9075e09941c343af82120d8c1a88065015609b404585dd0bb617342dd83af08d609943fe8828875f17fc1b1835100ca02ac136826500890e1e20883af0756002c2538387001e0ffa40dc3650b9a0d8c07f800d01f9205e2fd85f5011617742e685c907ea0ff43e9c02320d91e3e354868e88eb1cbc23a878f0c0e180c526478f8e5e1cb45418605149d19ce032873d0212176c883872d0e5217f45da8be117821b2c20487e510b21f4c3c783a3209e135c16286a0808b16ec2e68065015611ac1b290f9008a10443fc8b61102e13ba022c5bb0b9a0194055846b06ca43e404585dd0b920fd41fe801300160114339882912522d8440bc18f167119ce1b28065015643e4397872908a619cc5ab8b31031e24b2404c20903c91dae2f98311075610443b58be08ffb1cf43f3c555084519fe4e2872d0e5227cc33f89ee8cf304242ed85938e561ca42a986ec874f20bc4254383905e2172084c0650156176c395872906c60d4408485fb0bee09d43f384d704ca0e0c10183a706222e4c5ec81e30f2e1e3c3de8859103e1e8484582f10dde164c5f543a7821217dc2fd835f06a20b4a1c1c065021217ec13287e701560d441b182750bee17cc04585dd0bb60e9c404867917be20a42288bcb08461ff41c14679821217cc2fd85f700ca02ac1a8836304ea1f9c13283a70cf220263968729171a2e4c414881b10110e0e1d38065021217ec13280ab06a20d8c13a85f70be6022c2ee85db0b9a170c40b867917be10441d7882908a22f2c20f800b22120e0c22248298e5e1cb44a789ef0c06))))) (q (q (q (ReplayFast.packedGroup 6 0xe7a2d7c5af04810e0e1c187a48cff0dac33f478f8c7e1e3a5b3c26703c52ce61b58b388943190c25784a096c300941df4b39804a0272433c26303c514b67f69007048214b4204481b90ce08fa400c1bb0f122ce43c347678e5e1cac3b341cd839a0a8239dc36b0b9a0d8c07e80ff103601a439d43878e520e1c40089f2870f1ca4296838696bf447c1bd4b5b89ae2cfc348417b93c61cbc396872902f52d5e4f1872d0b9a16ec2348b0913dd2d36320877a9407189c5014b478c821aa43878b458d1a2cfe1d38770967340ac7f68409096208fa59bc02b045d2cd689d81ba9663187c410860c965f035406c8b2b80da06823c1c2490f052ca62258b25a0fa1012584c26504c62c22590c0271075113e3978729089d2c5e131864120a52c5629482f10de12c4610c8778961b1b24365903496071b347f749e38a5a1cbc39687291402189c50349b997822ebc1e38b9c93372ef45d483c717c1113e4d9844f133526ce296872f0e5226cc31489b893bf0db433f4779804607f21fdc72f0e520fec29689df0c4e278a355c2490ef115c6013813888e70f1c239452ba2aa0e7a239c6ab073d10be2b8871f0d9614ac0298473085e203c288850f06f52bfe17186c295fb001400180fd01f60a540304af983160c7c08e4af38b022b7618c818a95ab15d42b04ad18bae176c1f083bf0a32185a567c3670592088c0ff4ac7851a18ea562c02b04012afe138827300560a240ff4abd8a3a14541dc4abb8786186a55ac01b03a92ac6150829f155f0bc41628fd8955b036c0698aab85160402553c4e307452a962718940954317640054a9d8896101239ac7350fa92a6666680671aa12a561319052942f12b450b4a8b85720a82543c4d7150712b42534a818aae12aa53fc43f014929ee0818df294cb29942544a7986de442a53ac36f220529ce0d080da94d30c741438366943f1bd43778579143d299e294840694cb199437946598d521962531c2b311c50a4e149863a908f3fa42e990071fe2211a52fc3a70f25293e2fa8a4e94b3354c1e48c0494af0f2461e4a5589c60e82529c4810779293e10d81fc949b090c460417385760a7a041c1730105292e00b8ffa8dc30a843708670948f098c1328a471ad2009c7534a47805600a46b24a4584c6079c481824092b7256c3f54a4380ce288a520c5d5077928fe39c8832947b17cc1de4a3b881228e629484ab09ae25024a2c3ef128928de0818de28153040c6f040a58152000c0524a338952129c27889ca94631bcc377833d068928be0818d3c945b040c7334a2b8dea1bb418d870a9453399c510c1031bfd287e190870a94370b8c3604a198812285e29484a8942b12fc2544a0f9c9628260818de6908f11344234a058e6a1e1a4ffc9f71d0d27ee1ed83bd088e10140098425071d27de0818e26908f211c1cf49e18ba61f344f0415582aa02e24fac4eb1bcd27b67f485d3200e1f3420389eb8a52278625484ad06f927761ee83e1139612ac25484f7097e17420cdc5910335276e2f283d9072127662ab84a893af130425449d5898a129c254838f09e20f544e5484b8786212a4e9c4c5094e0e3c254859907da141a4e8c409139f135c4d1480d85da1b020cbc197101927362d184aa939714f42a485d0938f145c25349c58de61c2c1a4871c938715fc25449bf897a12a24ddc4c3094d268e29484aa92033fa42e990070f9a240224ac49506f92686075809e933f04146e6499787860ef24c9c5d3089a1db24c7c1071c892636243863a930f0c144224985820e391a4c0c4810c7525f600e8390916b3fa480388b492f73fc41d04979820a34e24bbc1051bc525b628c850292d7041469f4969820a37fa4b3c21f03f9258e360837692c3178c2f0495f81921e9a430cfe910c220524aec02b1255256e39c823c92b3004c1ed90de92af0f541de49538be60f641de49519fd23fb482c494f840a06ea4a5c2ab128125261328fde928b004c3e0494388fa0e42495c5f31255250622583a2927f112c1cd493d820a378249dc261126f0b1c0f349359fae08f23bfc2fb03321dfc3dd492b87b20efa491c2ab0741248630d861705da247e28c86c0923b0da42f285e09237003c0304919a0361012489c28f045d24367f4826112173fb411e4909840a414a481c2f1058a0a8a480c37d092a101a47ec261047923e6074805e91ef0f341d048eb879e30e2473c21903a1239622690210809238e17f82a09193122407f48c58a4e0472461c1051bad2306178823e917b08540fe48b9887a0e5245bc33b034922d624d84089163037c04048af8a522112456c3c9074122a615e88489097212c1de48a7820a308a44fc20b0375224e162911a9103080c0dd487d820e393243bc23f037e21be178884090c33fb4821886090d701a48244869840207fc12e8203047a219e83081ba90cb1e243d3886090c71ce4430c1bb047a217e101825d03f92176034801906d2002a0dcc3690371216e35488598c3e1eb43474857820e21560828dce90a70b14427c2b9053d21360838e429097111c2024849860a0a82423c405078610941c8484580d206040b7484385ba0b4a420c2a5054120f682182a1105f0a940df48118a6240ca402c44d07450a0e0c08015023d066e0d3819a84f30a0c13c417586d205d23f3c06d21c51ef602290708e4701c43f3404785d6) (ReplayFast.packedGroup 6 0x17b42f383d117b60dd42efc6a9177d0dd62f68ba302822f142e685c3216e17ac5f185e717b60dd42158af5002e0f4423a85bb102a204c30483c3079e2e645698469004a23e21e8cbdb178a17342e485bb08c60fd41e843758e5e1cb42ef8a6b12e21934329860706e9177e397872d0e5629b44b9860314e116ce0348181014d162e1b1835f004a2cda1c4c37d084a029a1b2c0870e5e1cac50189f08657080c12e87788283050459e425ba0aa413a0a0c141020a2f520a0cb3d06ca096c22385d70aaa0cac0a084ab0952109422e84d7095a0e245db8ba30b160e8a2c9c02114e9163e102813688172cf41b2c10316c905062eb8141065701c42aa8420828317342e1825b081612a41c484450956103c2ec83650b760d440d2814102d6026c195815c831f063c2b4c24112be02e212dc5d70b2617641ac83510e460c1c1a885d70bb20d8c1ac85690bda144412d911d003a163c005806f089f09cc227458f86a20d641b1835f0b86175c2ec87230ad214440c585ed04b6447400e84c5023242f4011908f089d15a62c785688b2b024c080458f8bae164c2ec87230c5915a62dd83510bae176439181a10b9a170c1b1804b04de09cc013806f01a6107c2228093001514460358437083d13fe5db8ba307922b4a23ac63f0c862ed21e5c72d0e5626cc4da823d1fda3fa432689b687371094592430d8c823fa48208fed0962090209cc4d70735038e8028bc501c62f8c09c85c90b9a17fc18683f5200a2f8c5e280e3008a1cb439485bb09ae1a745f286a90c7e187c410860d0cc2080c2318474861b40145e280e317c604e426b830d065b1314253430d8ce62b0a09ccbb7008a1cb439481390c7e2f9434f827b058a445c5c786610f5104e64918bb681c704e407185cd0b760d8c1a88463061a09ec137817a861b0f2c2e681390b760c34022832d06de178423180e309fe135c25586eb05460f0c1b1835102f609bc0f483d18cc211d21e5c5cd027216ec022832d06de178423180e30bfe170c1b18351175e0f340bd8acb07960f4227fc5cd027216ec23180e30e5a17245db844b0a0e29f21e5c2732002110a196c13901c60f0c397872d0b9a17242dd867309fe118c5618a9b0b2a1b3a186c1390cfe17fc4cd8369176504e633f813917cd053e01583be82730dac1e180450e5a1cac394836306a22f1409c802b077e0ef4223814f04ba0c3425a85e117ca09cc196863f17c619a433591130d62128c5bd8ba30de20f3c14d8ad310d2400488e432d8e561ca436885d30e7240ac1208b1508110c360158045077e17242dd83ca829f2f1409c802b078601141de8447077e080416284d70e5a1cac39485c90b7609ec5f28503029e1bc414d866b17c606b631f885a829f1cb43958529094640d4334863f17c504e607183c3171e1cdc1b585ff0e5a0d8c1a8826f222e04cc3d9898316ae01b409c41338e5e1cb41b1835104de445c50040e38cfe1cac394830d0a52038c5f38b8f029e1bc2071c32d0c02014c186858f0a22181c1e185ff008a1cbc38f85cd0b760d8c1af835900560ef42ef86c9046a094c09981fd128e15a4487911d113601d40d6847904fa16cc3b180e3015611a2364c67f17ce1cac18685290e521bc417886c9065a0f0c022802b077a097422386010482203e3d087778eb218c2364c5df065a0f0c022802b077a0c34294872b0e5217342dd836306a211a436487770de2000c00b810101a20c140d04777865a00ac022820106d60c34294872b0e521b24378836306b20a6c00581d900ce095a364c36b1765177e2ef83c3065a0dac0158045077a17342dd800f00ba1b2407484688d930d8c2e68bdd01f9177e1e1832d005601141df830d0a52177c396872b0cd609ec43d45df8b9216ec08684a9079709ec281432d8e5a0114394832d12aa1a72196c67f078617fc196899b17d61b2435484d317d10cb6395830d0a521ca43768bb70bbe0cb430080530cee174c81583cb16190f461e189b90eee2b2a1e5c425153a2f12196c5cd0b76118c3008053061a163c288867f0e5e1cac38f8ab717962eec82683cb174e2a14212856907a2203c19688710e2516c600885b0861b0c3430080530cee0114396872917ca1a745de8955878617242dd8bb7078e2e8c36484c50a010c365e286070c020f0c2ff80450e5e0c342e9902b0812111c36583bd0052441458f826512a921ee5f186a917c90c365db830d16191b2e022836306be0ef40128a1c8d9317342e190df071a0064221467f8cfe1b1c022872f0e561b2443d90d88d932f1433f80530d921b2c366887f8a5a3fa233fcbc5078619fc43f4b0d87860f1c1e68ba315a61dde00983908cff1b1c2e685bb0c4a19fc3308463161a1dda5dfcbe5177b12d4888468b8e1e1a2a5dcc6490c8a2ed65ea84b517c92e660228b9902f5278e02284471732278a43fc6010e5a1cac43f86c71767011486c4ba9903a20525d2c4d321bd2626395872913112e86007805e973b081c0f149898dda1bbc29482f1210104ce1e1872d0e5604cc302860113112e6688283bc972f19042e94b938c7e174a5c8c46907790dd688f8374971b42140f14b8b837e2e261628b85854a0a7a4adc95b08091ed601287b4970301141b1835104e609bc01381fe96ff090c3f04b7984923f7a5b9c3c708ed2dbe0c780b896d7092411e47a59fe2)) (q (ReplayFast.packedGroup 6 0x1862060c6450ba50196022872d0e521a7202cc53505f2420202bcba308562bd2028c0510182172409986130b9a17b41ff821906a201641fa81c9039617ac2e1835f023a135425a897480a304cc0608613144a0e040a085d7008a1cac39485cd0b92170c2dd836306be0d641a882350462014402b805904a6042c23183f500ca045488e81c521ea09cc100811d053609ec37789d30a022b0c5db856117ce1cf43df41158b92173409980c10c26042c1fa85e9028216ec231835906c6094c5e28be30cc20f2a085c35906c6094c09980c106be184c11a805700a228941c081410bb2042c87a911d220607da085c141178a030409986130b8605042dd87290e56175c08586ed0aba12d437782f10a52080c1e1835f06c608d41ed85ef06b2094c512852d104a3fa45ed860d17ca19dc08a410b86c604cc060835f0c2608c413d85c30b7605042b08359018204cc309835f06c608d41ed85ef04a628941c080450b9a172408581c508d20f04072850282171ad40858be6826705040998bc483ef17342dd836306a211a422741c5801a1ff20cac40520561e22099c1c50bce0d8c1ac8253018207142f381950bc617940a0872b0b9a16ec1b18351026607dc2318a510f3613fc1b2822504dd07de0438ba317c6050439585c90b8616ec23a83d117ce1c3c5f284b509aa2f542ad84af0a5e2a320cac045088e19842c583bc826705040608203038a179c2e685c30bca10fc2f18be3174607dc099837516f6065403a85ff0bb21cb4394835906a20fec88b8265044a2c7c013830d14c2270427f823708ea29241e886fd060d0fee1ba84271566030410185d713122f9c40082450c6e20fc2c687ef07f619540de87890f9a40ac217840887f71cb4394836306a2281c54482730156031c2b588c686eb175c31486270ec20dd2099c0c1040605042e681c50bca179c5bd85e317c61764022872f0e5a16ec1868a5b0266089427f858b11d10c363268655054f1cc40de41958e5e1cb43958195061a29b41538a6a861b175c3148627061a0dd64c48be6854f195432987c283ef2dec396872b223a2bd40dd842b0f1226b44d587cd0ca60df20e2c1410182011439785cd0b860d8c1af81c50bd217ac21f82350462008c3108b7b174607dc88e8af510d210ac7e38195132218a44d441f797b617342dd836306a200343fe860308d209cc1fd41c597b62f8c15380c103ee07242e681410b8642dc0e581c50bda080c5d183750c0e0f1c3008603176e2bd44f1860b8856282a303c0450e5a1ca459886a917ca1a7426b85d31fe224fc5de8bb68c0717342dd83c7079e2edc56986cb0ffa11a21bac60306ea182a301c60717461cbc2e485c30d52194c32a8be5141a28441e386028c0f2e8c397872d0e5617242e18a131552297432b86a9078e2a4c5f28603976e12d426a42a78bae0a9c5f186410c862f9c5ea9107171d0a9e1538be283ef2f8c060836306be08c40fb82a78c7e0a9a0fbcb7b0c0e4474060836306be08c411a80230bde176403a86fd0ba640ac060836306be08c411a802316ca180c3658661081207dc3564603828201142e685bb088e118c204860313f5181e40a904311020302301c7290e56175c29486ed0282176457a8be7098a1bf43ef4381828217342e18381087d07de394872b0bae07da1e8c7290e56175c37782f10dda14a443f40c18282175c2e685bb06c60d445e280c108c61984065898917ce1d941378147054f09ec5f241478ebe191423340cb808a09741329117054e2c7a060c5d70e5a1cac39480cb177a2f940a38be70dda1bbc1e884750cee191c33d862d17c62f5406084a3053619b21e8c6731fd1051e5de8be5019605045e287290b92170c2dd86c70e1e021c0a383d10c06156c3ee8bdb0bca178c26a8be30ca62a3a301cbbd17ca05045e283d10e020bc4322881520321cbc39684a7095a0a8c15082c50cce2f8c5a384c517b62e8c1bb83c306f50f46294852f09562f520a3cbbd17ca19143b883a70e1e011426b8691058a2cf41638b8f170200ac0fe40cb81962dec1e885e50bd22f6c5f184751fd2051c5df86730c05051e39687291316051c10583db15a50f460658b7b008a1cb439485cd0b920f442f18bdb177a2f94303862d0ee23fa41d3867317ce1c3c346898b028e0b1410383ff171e00940ff467382822f142eb872b0e521bb4377852905e214b2316c141178a175c022872b0e52191c3228bd517ce441c37686ef171e14a4178802b03fa0f04304c25d088e4202303cbe502822f142eb80450e5a1cac39484d70bbe2f9c37686ef0a520bc443f864717aa128c883866d171e0a6c302c02b03fd177e3228b3f0d150f460658ba3008a1cbc39687290b92170c2f78be306ee0f445f2869d096a0e9426a8bd5095e2a4453b8627152d0f461e1847502822f142ec804506a220543b89019074e0dec1bc84ad095e10ac5ea8af5094e005426b83ad074a1a3c005817b058a019c55f40cb828217b42f585e717462f8c5ed83d108ea032c25684af17aa12d42538be509ae1dc41d388530f1d032e2f685eb0bce05041e88be308ea032c2ef88148c071c3c5f345df8bda40445d1437590262052065c5ed0bd6006c2f38bdb02820f441ba85df174617642e685bb07860f3c3028b9915a6260c23480250196002a2efc5df17c50dd62f58be30282) (q (ReplayFast.packedGroup 6 0x86400880230bce17d452781d70b6207fc19c82dd03891ab605b87530faa0e7a347c7070e1616d42bc871d0de91a2e2bc87088cff0cf438d467b890a431422246738e1219c2063c28b018e03f22aec5990ab9198624481008cab10ac1bc4653885624641be464d879e0de231ec4ab0952145428343fb80560fea316c48b0c7918a600882190c41189e2be80508c43075418e81d68c27086c2fa81d5000207fa303c02b0781180e2d882190baa07fa300c47d08d1174600888e68b9b146436245c98b4e1c6a2e1c3c906f116ee3ce875e8b5b17ec562440b881618322c5c59b0b4212aa2b8c553095515ae11287788abb145c070452d88a2102227fc3a7105913be21a83d700a1135616f846e896b0cec2d281a4896311442048751017111d619a81a488df0a3c18b804c88cf086c2fa861c88cb06d40d980230022086402d444f803606c40d990b2885f005408c4417884a0df2209c01d023110460d881b30231102e7f8882687f717ec1de43d18a2a0f2e2d08050875b154c2104393866a167c0b281a0870f1a5450d43858a321b0a1c0c4c70a050dd618b82a086cf036406a85a506762caa1b1c36300f201f4450436391fe01ec447435f8c2644da1a8c185068f005408b43278a4e1b12188c55309510bce2c084a885af15dc2be84a884f7029c050829101fd08c62df8187045713040e3c11f02320b9c857404380862b3a0e2c04314d1070602189d48357010c4ee41a9808628ca0bdc0431395038602182d68197010c0d5408780864372032c04321d1015e02181a880a7010c878405180861742026c3670087015c02186230389012e3fa839e808b1094223841e8087015c1b685cd0b760d8c1a88043008a097488b826501962c7c03780270016036c06a81a1009a1bf4080404580862f9c559822b0e521c7c1b1835100960bc417b82f305f20a8c5b282c5008a09bc5c7817b04620c4436689f308de09e482b4045858a2f9c115804504f62f943878051004e014c5ad83c080a7014c59e8be515661cb4394871f0b9216ec5db850709d61dac54f89f908de07a413c897e80a31ca42dd836306a22c7c13981a513e60e1c229873b176d012e028805706da01142f0804317ce16ec1b1835104821e843cf8fd50eb21eb4821806504f62f94387875f167a021c58f8273034a114c0258387176e1cec428408797ce09ec5f2870f045601140138087058a1a4426b84eb07822eda043c02700ae0db4037800b008a0a7c0ff82a5038e080c0de8b7a80cb2e3c59e81e7058a0b1c1a38be48087111c5f3822b00ca010c04391171fbd021e8898be30e5a1ca4193827b17b62f9438786a913822d1c0a382c50196070414f404380ca444c5f1805700a20db402285e1082e104c206844717ce090c021808701c20c9c13d8bdb17ca2d1c0a382c504ba099406582010ae22c7a070c22b222e03841acc4670c6503865f3822b1605021e57a805700a20db402285e1081a111c396872b0e5217341b180870e1e2f9434e869f04f6135c162908f171e445c3a089e7176e01ec22e80fd1165019602b805106da01142f0841317ce1cac1b1835904a60194043870f17ca09ec847911713fa2664258835e80cb015c028836d008a17841ac836304a6104c5f3837500ca0d7c847911705e21b34070435f80ae01441b680450bc2111c5f3822b1fc201945c791172116051c58f8be508ba0e145db4065a23a015c223836306be09ec5f2814704ca032c58f845d2002009c032823486eb2f9c11591430e5212c436689bc86cb28140df404380ae0db402885cd06c601ac00b80a3011e075400580c3008603fa188c79b06c90c36152913e84631d9c029422b97ce0144022822b04f6423c39687290d3e0e4c320872b17722f8c5c79117176e19ac1c2829b0ee908ae3228be483ef12b415281eb8b5a0dea0e5c447073d072621b820e838b01444ef41c38b2e0cbc403417f815e02b44ad414181d2017202bc05717ce443c5ea840b0e561ca42ab83050de104ce10481e280af1b1c02b804506d6014486c4129801a29e208ac2f90481038e312891c80af015c0ed80e280af17342dd846300ad01960288327038620ec88e405780ae01440324057971e2f143308bc500a21cbc022872d0c2e0f0c19381c306d20d641b1825300ae16ec1a88bb7073e1f547f690070812045488e886b1076068c5b2827302a613ba08ac9b30479042e7ea904e80af042c08a80291612042c5c78057022a0094085835906c6094c000805106be04a411982b903ad04a602b8243047a1e847ea8051008a1cbc39690150c31045608580e3978a01440718bdb176e19840288b8f222e1ef2085c35906c6015c129805100560c9c032c0e317b5015e02880570056038c08a80450e5e1cb439485c90b762f6c30c81ef03d6019434f850680cb17342dd84650e5a1ca4350817f17c9015e02b84d7022a0d8c1a8826d06be01941698b0906222f9202bc057022a0144022872f0e5a04a4071810b20722f6a094c36306a209b4012858b02162c2420883ad0f31015e08a836306a209b40008005178a0144022872f0e5a17342e1835f03aa04cc01280ff0466185c09483ad087e028c02b8b8f04c62792099c05100020754071813304562f6a099c02d022b0004028802700520084071912302170144022872f0e5a0d8c1af8bdb045e) (ReplayFast.packedGroup 6 0xbd41204acf959e176400a800b0046369c60a83c9156d2b3e6ce85d900d600540058023159e30524c5c2d103f50dce50e8b031b3a262c25684a90a52129c26b85d31fe240ac1d08373080e369a4c5c4ad13152c366b18b09820635324c5c4a90aaa262a581cd9d00ca35c41528d831356305457ac76f102a109482181bf04862bd4034898a95eb00340538d47020606046ae4acf87922d7a37bc6f70cb1028e07a80a29597061c0534abf888e181a52dc71d0dd927562e38506887310cc21c40ff88b613dc2d5406594b6287407f837100c90a061988280830b17540c24281866616b20c2c4f10e56129a07fca1d14b60a0425581851b3a351c1b885ef094e12ec00a8a9f054229f414f82c913aa258c6e184eb157e01a4540812901fd061625384bb0956005454f8aa90bae01ac2a985470aaa0144219841f090602840c282a1053e0b34183428189ae005454f8aa90bae2b2c25d84a3159e0a046ce8d47157f174c7f88103157e0e8a140c01500d206040b7816b022e0cd41404ad38a6a4102567c06b0797108c43883ca9597049c254851b0b3229f42834ac586660802561c02303fd2afe6ab844b1aa904a60118128956f112c3a14ab3878e13ac8ac4aa9802a13040c3811e80cb01942f74a9f83662a7a032c01500ca13c427b802b0baa0a8414f82c9070e27540fe8a9307f61cec1ee82312162014454fc1b1022d2a4e1d28a93153d275610f822500a62752032c02b0baa129c303887b09561304395859b00ca01440d98116953f0e944c08376953713c41f0814e952f1f3c1be496385ae10fc2e38485090e258a07fc33101fe0d541838161014e0a440504a93851a0dda548c5790e0903fe3928053009a0c5c05280ff0b8216e42b04a8f8792304a546c5d50d461a7c28d85a30a012a261c38376950b08940304a7d85a20a7a53bc1071a9d29c6131893694db040c6a34a6b9aa2040c69d4a6984c62e72530cc1514bb081454a4a5b9b063fa47f682a105e23f4a528cd4f1493040c69c4a3f85f23f4a519c331060d19fe33f86a2944b0f241bd4a1d93a636c2509c9791ad928462ba857d084128366a58a0782063582501c37b20361022500c2c703ca297c3c749fd938236ca1e8c3d1084127ee1e383a093f30dec8aa8a5493e70f248ac49e78206353a4f2c4470e75278e2a983ad07a30f4421149df8a3e129a4eec57500a12756857811693a704146a349cb804a0f941df49c1820a35224dec107020a34da4dcc4fb094d26de0de86570c1926d646082a0936704146a049ad878e2d7a4d5c3c9040a07aa21cc43900a126a669f899b820635524ccc55d0845262e6a38989820635724c1c1031a8525fe85790b10a360ee24bac117216a047a4b9c2cb053d25c60828d4c8e7b098c55840438bea010a392c3310e790e0628d83808387069c0e142798e4a09e226ac5eb09a913be1ea84ee8463005411846598c7e19620e0c01d03811cc616f8730828300340a041578be2055a4afc5e9003a2e923d9c06f0f6516ce00a85b2905b01ac41643ad8c460eb2301c0230c05184e2f3861288cf179c23340478366011a109c5730425246619b891890ff0cec43f465f8a3e197a3dec06f0f79181e2fd86068e7717cc39d414f8bf6053a358c4650d610c9e1778326870f14641c34955879e0dea4a3c57f0e1124fe1b5913492670b7414f48f588a6099c3a045658c8a23d22b1c5650b6a158a498c4eb0741246637489118b3a1c6a487c2490fc123fe27d84aa91f328fc31948f58e1e1a42477c4c3095123a62de85cf08d1202e1ab8361089e094a29cc44f1691055e2f186b70c2d05362288538829706bc0d8816d16c605340ab814a829b052c0d781b110160534477480b82a6052e474814b035e06c40a888f48fff0a8c34c84aa89db202c3ff84ec91d306bc49981b1028a2442473c2d10545231e17e82a0917309240dd48b38bba2286010910291370f1c491488f84ca18c20adc15b110315ec0c5487f8b4a068232fc2e90cbe1b12267c4c9099e014243dc3bf08fe0f021ced157073921c6210847d084521ae009838e90d315dc221482190421e1242dc3db16c121462aa84aa907f006445c482d886e10722d5c5b70b720f042d583ba904b188c51544d58662076426a8a2687a311f416b84ab07a212a2403c303059e0a8a400c00d1ffd1ff62f8891c8fdf17cc1ec85e50c351f7e0df908503cd1f7612e875e8f7f06d40d790888f371e6c5d847bd836a06bc3d9c02908ba034a3cdc55516a51e661028b8d129d1dd684281ba8ed70f2410289308ecf005405047658d6e19aa3b1c5e30d6e18723b0c2ff0ddd1bae17081fe818f120c06342dd85ca0b740ff413b879e1aa41bd86eb0c19036615c813a81af035c00280d88e7b0bf4026473b87ca00941de4737853e096618a82a284ab09541aa82588e630d6c1a982dd04ae0742397c06100b6145c24680508a13114c82545058a1216dc28243f586d20dac2dc85b707e908ce16f828903d208ca0d1c1a321560a8a0d1c33b096a068c2cf84aa8e5b176c10081ff053e0a8c199828905ca0adc026472b8a3a14541df47298bf600ac2b185610b3613dc1e047238b6a1704234424f849a093c026471f867a168c34c871c8dd71f3441346cf80de117420f46cb8bf600ac1fd83c10a2e0ffa364c5f50c351ad62fc85e08d63)))) (q (q (ReplayFast.packedGroup 6 0x143c32b82a90f6e1fec259903d892e187a565c06b05b2014421c8aca917b09a445e503b85960abc14f4bd58bc6131c25484a717aa16644628506822f045c08e8581031540e62ba859d00a10fc6102908681f303e411683f100c50f2e50883caa04f120456341d3857617ac0e9502385a217e435248438546210c15050218fca407e3ac875ea037141428185170779405e0b4833b86760a8a2d4c0d10b52035280ac02703f1161e2c3818a85330a6407e501380020aec14f901189aa0a82805c4a7000217a47fd500586720a3402640c38142120c061827a87a3176c1e843cb8a2a0f2a801c5750a2a16640284ffb9ff6437a462c8c50cdd400621584069fff06040504ffd830205aa7fdc3950aba12a27fcc59d0955189e86f83910a2a189a529c3dd14a6185a7fbc43707213fd6067817097b30604053458f8792163a55dc5f117b1150e03485428e43178c55d40858a2a02120e1c7210385031e2fd80c6977f0db45df44658046119235ec5f30d79278e31189e2950b008c54247658bc61d925f5c5e317d50f8e2fb83e2828300840a046ef80e21bba595c0711655272e2f989ca9fd70034074802100bd3f9e1b680290e653f960c081689fbf02e429482f1031a05c27eec36b204d095e147832304ad3f66222841c9f9f081c59a496d92da178c549c5f5152525b62fa873b13960f9411285a112da1872561c5f5044a2b0a063c02b018d3f3685785bf03153f2600881d6957717c439d83e517b12666037845d00522662063c73b07ca089400780c692cb0db44b2481788ba205a318c6311fe63f541cf8abb03c51bbe31186ee9657188c5954fc7878e081c09b4ee987861a9c30e4d578a2a1a8a60ac4871829314630e8c15852e18ea5f5c6b70cd114ce2998f64818f07f4063805e97d3168c38b4be78e1e16ba55dc203157518c631a86308217042c3e44be5885633d258fc2a5163e19ba5f1c8330c652f8657f866e97bf3a8c3238bba97bb2ef43238e4097b7168c38d46bd87c21af430b4999877a26641e045c98b921a725ecc6b702ae187414b898097af187c7ea8a708c531dc41d3856488cb11943144bd58d6e19ba4ccc7bd08ba26643674bd18d6e1a725e7c753016d2f2e7c386451f09150e21c80510a861072314c629162208642d881ff03ae0a1c19c82dd00992f1e19b871c8b07160c2224bc58ce219a4174838486e7188c1b94bc187860eea5dfc6230bc12ef671686451c5d2eee74686451d1d203e131880f1fa5010e0218c9a977338c42f38dea976f1f9412e8fe68fd30f0c3f44bb58b7210fa432c84b10c92ece6dc85e31b812ec6028817b097e12925d7cf6f0bc63dca5d3c46108b201425d2c78910971f34815884b06f12e8e22890348ddf156421046638cc61bba57ac0e901410dce1b9854d0a822bd213fc20704c609fa549ca9313950dce211837308410f8e27a83e3077d06260c4811a8b931a8c19e85c897330b8c3624b8d866a06823aac44d0eaa201258ecb1d0bd217947d84b81971a2e025bdcb7b1c612e3e78c85e31e3d2e362f385eb1f612e0677885e31dd12d4e5a98f9c96f7178c71b4b65820a387a5b1cf890bc63e420e5c1cb20752d8667385ed1a052d6e2f48d028b5316a40d04b579d22178c74c4b538bc63e9259fc20711711dd6103827f8eea2e72030c05b04fe018259ec5eb19cd2cde853839e831f114c132818e96571564211452b879214aa592c4b909491f6613284530fb12c7e353860c963b3d3c2f18f489633037405b452b8a56170a58ac3c718a129fe0fe820105be08d24dbc20b136d26a61e4839e92c7081c1058c5c8d1f0b44351442f89ca0e8a19fc33f034108463478a3080cb35cc3218d6c80870194108842f008626a20c3c59b15a9010e1b882b50bde00ac2ea85d9002a002c035896300860b34168829b030d258e1b085c50b9e06c40da831d14fd061e01585d9002a002c03586fd0baa0b742eb804d043e07f44b1868f038a0a2c51880a5030e044c39484a8808700ac0ff82a3043e0a040214aa189ae181a4d4caa100d226a2549c02b0e7608943bc81ff070e2a4a567c3c309ae053a550c02b0bb2288a217c211085e0192547c207040a304a217c2a506e217bc5478aa1095a12a4294842f1ae22c54223873b159d2c5681a8da69607060408c442f894e13c427b84a90bae01ac29d87b514b22bd40d8842e95eb01ac21c805108aa107a550c2a51ae2360c57a8aa0959f2a846c14a8f854a35c46c18a8f1543305410282a6951f36c40068025154201a44de47b58bb21ed207ac0f508d126a64de8db091930814608437388b610e2053c09f1192029a18ec31d04a50846032821106e5021600280150a36145c08c808500b921860c0856088230ba4362421190c2175400282dd00060dc42f78a1d042212b425384a90b320a946b88815208606f410181fd03fe0e1c19c82b508220b440268507051a145c1bb4861943a084425684a70bb20054005802314b204640c089a9143a08442568015094e1764005802314b204640c084d710c1296617382f490c30dc42e98ff107420f2452c810318050bd628d90ae85b306c40da809e848b0f1c54742119b3a0dc42f785ff03b60a942ea8dc1159e00140348d71102a1b4458e8b191aba410c80c881d0e7221840de837b0cb60914123820307920b640fe821104ba) (ReplayFast.packedGroup 6 0x40c05b90a50242037c082844f06ba41dc038894d159a0924869826d11a916b658d8361069e09cc39a409584ba05fc0b480b3012a16b239ac075214a02b22d6c0751676041408190a5089e02b42d6835d96920924502835c8c1305fc59d8103020a2c042d6d07716250d8e1e48362812b09740bf81690b7a173c1a7871b08d609941318b27160e16b41688b230e1e113c03a81b503620d5c1b08251160a025412489ae82ff05a405985cb036a06bc2e7806f0f7a05fc12e80d701a2111c013802107ee098c5c18ac107920d8c1cf82430e6905fe30487bd16760414081879b02fd1826120879f20861e9c3e68b3b036206cc0828103089e0d7483b894d049206fc1528a9f0236003c2568a2515990d761ab834f060e2d241508249105d05fe1ab834f0296234c1834169816605a43b38ad902fe182457381b5035e42f4574806d11a6428c2948ae10f7e097406b80d1088e0084204835d20f91efe5738b3b2102090422387a10f7e3fcc7ea835d03ce04c41d04609836a06bc3de8029217a2ba403688d301a6034429486088ecf06d40d888f282d302cc0b487390d5d05a60b485398ece05fe59d810502062bb483b8ada82d31fac05581b50362202c85e80a515f62ba42968ae90f9e16f40da81af0362173c0d985290a5e05ac5768003000a12a4256837b0786017455c835d12aa2bc42f98b90816716f42e282f1029605a481f87df0166113c56f40b385e202cc29c907721921f7c497880b15ca10ac0bf8af7889e2c120bfc1af0362051657b814515ee2cec0d881b3024205fc585c077119d2bde59d81b5035e06cc44b812111112b962278b74925f113c5b847df85e2052c05981690b7a171481f853920ee432440582a106c20d3c3ef8ae316162e6c1248ae5054a242e89f87e28fbf41dc2de85c5207e0a9429487df15d22bec56c82bd15ee1f9e3208ba28fbf41dc2948249037e1e248159001161e16f42e2903f0b9e1f9c2af453985e2052c0b485bd0b8a40fc2b0806f082a0bc41508b3b02060a9456d8b010a72157e1ab8361036e092412881bf015a1e1c12e890a82d30bc415082a50546052c2de81af036217140b485610ece113c497855f05a22d2c5b68adb16d2092432287e08abf06bc0d882f102d2157c227892f0b8a16f40a587df0ac12df683188fc9697040c59d47df85e20a8c2278767035e06c40b482c505420a943ef492f96fa0be45a447df96761f7c081824915b51f7e1318b3b02062d2c3ef8b488abf2d2c17c8b948167052c2de81af036217142af80b30ab5237e59d81af03662344497812111bd234659d81af036604b409188d0a1a7003c401434384920d0a572c27315c91d9e0da81b100d61d9a1b2c2f106c905164788077124d01fe0a2807ea0ef06bc0d89076a19306bc0d8806d02d141de2aa807102d52d76082810316b92f260818b4e96ef051c5e44b5984ce051a4c8c29b153d25362278b76927308140de4905a0ee079a469c1af0362432244ec249205922661248fce8067253444c803311a5144e06f8249113902c65ac908a815f09241b240ad836a06bc0d880af0a2602b44c88077120902b605680b112712b9629484070812111c05749a58fca1fac7ea89158e7222ee827890321150b6640582d886c706d40d88363122a22ec03b89a491e7202c0524413836206cc2628412914b17d448e48918a5205aa446c3d90f8102ce0388168815f06d40d78891015e223403e889501662272446c1b5035e06c444680b3111502be0d781b100f602bc03c88ec9123224403c88f2912306d40d888a500fa22421aec35d06ae0d841a78ab915ce0f2457250cd8b7a06bc0d885c500120dbc865c55b02d52f9e3228be6a19301b40b550c784ca051a862c45104ca1d7a0fdc21b0bea07ea29bc4250a6d430e1828557029542fe47e8b599fae413a599cb5902062cca443c037006a221a479c1af0362241c05688f2a17b16f41ab85c5069e0c1c2b0814aa1773fb437f50b984c21dd285bc44d073d2cb65968b48a16b114c1d147c3854a1f0a596c103165942ce15e829ea1530414576473386da1cca852c36106ae113c12850a38b7a06d40d785cf004e118c06950a1894e14a4256901ca13b418447e509584c61e62849c2630896256a848c4cb09a20142399c0210e65423e19b8306a1130ab414f50878b42140a842c4d30bd219ba841c2bb0bd619ba838c3c722b10cee215901c866b0cd419d506d8a52039212cc2d104b229f24c5c5f9131541ae25584a90a2a168428349c38bf20b4482b470b8b3212a2383c7070e1614f44e141ef800207bc0e8506980de036a2e6c38514fa197c15d85cd094d0e16361838513bd41762298632a0af07fc1448200a0ab08741348778939b0c6c183471d8e3a0d144e6504d85ce0a7a825c51b0a42129a7e5cfcb2046104628c8410a0930a5408050479afa112c6bd442d8bce10b2822c5150afe014281fc06900d61582299d03f1cea14cc7ad503fa0223db429a8e76a02314c42978e80944f0db48ae43d387320f4a3fdca270e151ede19882d2813b008404e4299891e0a6232bc2bb202115b6148829503a1143e2fd846489670a6c25584a9022605b40b7806d09690c2e251816102360bd617082f485ab0b8485742a9840e0f1c239839f0e861f443ed8ff30ada410c409907b037a18340f2830b05aa)) (q (ReplayFast.packedGroup 6 0x19c41b4801d12be0474150811f05de0c6c2c388d902b9183e307883880971bfc229804a95b318fc3548b30959b1144215840494630a6c51846058bf61812565c3cd08ed2b2600e839121be11f42a1414f829e0f0c01f4ac19cea01ac6684a57879230fa475c8eb078e295a475c8eb1cf1170e45691550b852ae62a9909e955b44ec0de4a9f8082027a4f6c42b13d911d60b5847502dd296650185d2948311343b44821879e082c0de88210c192816228814694073fc43e683a113c7135c541837a88ef112c23b49dd831a05aa022cff10f9a0e7c02283788187000406149c784ca3fba1e5c555079612aa076c0ed014126be29f89d6934f3fcc4a049999752196a4c8c4c51371094612884aa929b13144ec49439c4613ec7074757878e1d5c2b7493595f204621e5c5d70aaa01c41e540c38302030a331c5d70536198a497c4a70a76032a493c4ab07970f2c25449219f8a039a2b9c15921550c4e18186f5067a0a8a0bec573062605f2139c34906aa09ca48ec0250df60f6c520428b851603f248bc41b083a175c001839485db1794446905b0fde0004176891f125523ce198835691e30a7c19882a0806f00dc0b948ed898e129a30ac2970c2918b61f587c08c2b185431648e98e6a393a46fc2ef0a4e42ba46cc0492161235e2be848500a1235629382ef0d81234e76688d184923432467c4f9095523361328d7e91970c54199804c917f19242979034912f296408c4895896e0142445c5d70bb62482444c44b04c64202442c64705562952441c93503cd135626184d4905f120c824480b89fa0f023efc63f1fdd1f1625186708f7f312c58a8c488f7b0f74028479b8a3a271a3b3c24919e91d167428e8b0a5e3a8239ac24919ad1cbe00e84c50abd1cb62ab911b096621222d5c59b0b551c962fd860710f6166c02840878b3615d425b843900a2021c4a146ef8792113450146b58b3e1694255465788a2408420445af8c8a1c3c17c82630b5d088610e82210099189e23e83e70721061e253818709551826261855e8b9f0f94012805e86c3006c1b045cb97be19245dd45c58c4626622afc55f094d078e83c81e28b7b0a8c14f8281062a013209cc139094d00de01b86568b5b00dc809455f806e3fea2aec0370c4d150e01b90908a7300dc82244ef806e40121e5c0370795135601b900a87a300dc1e844cf806e40e2237c0372005113e01b8542888300dc5d84439806e2e9a1b9c03706e510be01b89e2885b00dc21c4413806e133a127c037049d0eb601b8724871700dc3974363806e15721b0c03709a90d7601b872c86af00dc237434f806e13ba0e2c0370389070601b81c0835700dc0d541a9806e06a20bdc03702f5038601b80e0819700dc0654087806e021a02bc03700ad014601b8050809b00dc02642d9895e4072136ca1f0541094601b85d50782166c43d84a7030a27720dac43104a2000c20f41b3806e06cc128895302d200140da425187aa10c420f8391000a29020dad003084506ce001838b083d06c6036819d155900de59d8105006e2f4a0d7c3690bd21ad20bfc01d144d05a62f9909a829717b43e240b380261cca056c5f3123901ee155842e80f3112c3a24037882601e401b880b0b9616f42e785c500f6111204ac011085901ee00a8aca80f301ec2e285cf006e110403c801505b2019c0d981b1023212b40da880b21ae109459d837d0f96040c8038b0100fb1144202407b836217142e78037088200540da880b21ae2cca03cc07915c60054405807915c62cec0da81b121ae2f2203cc5c50b9e00dc03a8095088101de26382bd0ce100de59d8077179200dc03b8b3b218602ca03bcb3b00fa01d401b80770dde0d5c1b081b3015a0eb42a98003029601e42278a9f165a094414d824900f6048446b40ad806e01dc3778b5d167501f629c8077836a06c45a5807700fa23cc56d407d80ee00dc40590c3036a06c405290a9167501de59d880b00f601f4090807680fb10ac5e1407b80f602b203bc1b10366233c0da81b311b201dc444407b836a06bc0d8807b11e201dc44b407b836a06bc0d8807d00f6222a091c00f0e6501e659d81b5035e06c40d9812d024623444418079119500de0da81b1006e05a44798ae282d300dc4058b3b036a06cc2278b71049202b4090817f110902ce0828b9e815b06d40d781b1124e23b403c8894812b2cec0828103173e41dc5a74037816606d40d78169012a202c85e90cd006e02b45e68b0f00da09b488180d301a20974120879f2086003c2238ac904ba113c5ba8249037e253c1528b8714fa2dda136c5cb0b9e00a40108bad07ee0d8c56440ada17a202c215834f06ba101413687eb015a1ce4846435d836a06bc223835d11a6035c294825d20fe40021aec24915ed0d3e59d81af03662364090892684db06d40d888bf134e01dc48b40ada17a06d40d788e9219201b406880011322237a01bc095101605a405985bd0b9e02ac01b825d08d202b20a2c249140a22e201bc80b00ea06d40d881b3048209b43d3879f088e1f348218145089e2dd4124855f11720a9454f811b001e12b4564837b01be00dc4424145835e06c4215814484db2cec0d881b3048215a43d0812120ea02dc0bf807b161505fe0d881b3119a01e446c409582d201d40598b3b06c20d3c0d9836d02fe025412087a120ea16b422386090ad2) (q (ReplayFast.packedGroup 6 0x22ae27381ac8dd73e943208fa885d70bac375427384e629fa443c43d071d00ce30e8c150c2d00c60198887115600c446d4d7b84ca35ea44bc897023d244629d80508cd71adc14586a3067a244228fc66b0ce2147c57f4ad38c822b4a840c5f720ff00ac83eca7d172b0b445ca5017840a2ab20e7c577039e1582392cca7049235b20f4c28903d208ba2bac5750e561c920ebc1d7054123ce00d85e705722a2c06c829f11e607627fbc01d098a1f02187c2bf061d197610581bc8823197420848c5899a231205dc06b01752b161e38ac48d1f0b7c34740c380d2030a57bc45115ed06c62dc81b09f970b447e54abb8bc62aea428c3db10a10bbe26982ee8e4b00ac3924adf8602405a2e6caf90b99165624285948e27165c389475f802a1d7a1a0c6430681189e0138ade8a1f004428743618bca189a161c2c306c122f601388bc97770af48424afd80323fda232c01108c923ce16f88f295c30c6c5dd4a5b8aee2b8246bc51d11ad15ae2fa856a87c700941f146298c8a18a2062c369018915361898a5a80bb1ccc1b6800b00ba01ac57e45018be61532237c50108dd41e628c805081f7123407d4c5198a2185a83bcd71049232aa07ec0fd00b941962408468a0c7145c24680509af7098c6bc44f584c635ea1c5c4f500a103f6028851b01fa03ec14a838a84df0d54137505b840e1ae2822c2050d73092435c43d38a160f4a81ec17b09552f1e2d18bc6a0730ccc0e250218aee1664028501f8b36118a635cbcd18d6081c62c501388a6431a806c5f709f60ee24bdc97b0181402e5a7854b00a11a8653e82d10bf22e5232fc29f0956129c35086a50be2197a802c5990a0e16fc2b04897912e129a158c2b1056e0132778c00d1fb92b768018ee115ba3bc43208ef50e5a393c5b6c1031bd52b768018ee111da131c07282bd05420a7c09382f51bd6003c081811f02c2393a093c2bd054223b426380e50236049c5b6857b15b9400e0828dea9ff7188c2a9841a82ab11440aa852c9fb3116c22a80510a3e20e27e2c6af04ca407c3d04fad88a234ea742c04d049e089c0e84973856225ca3d2c3cd0f4a030273ac51f0c591f263e7878b0f923f546bfc1e51aaf2e240de4c4984c2403447e4bdf805617ec0fe482d8a9e20b23afc18121ad1af62aa8071083a116c22a84a9095611d428a858100a11ae64338fd720b10bb62f983d90bca185c35e86b90a3e0bb2143c2870ebd2b2627582c711e90d3e22d8455003a150c564834f072915361ec854c97a71b4c3194bd18dae18ca562c39f0e863fcc81e433f81a60cfc06a46098bd21822003c0070bba0cc45624bcd98923af41048ea4979324c47f880c09787359c1028c0a8b2b013c2ca4bbb8dc61a2a389c32f0e2514062dc85c70a012ec6311841a934f269c3f24bad8862014205dc6230a223fdc832847f01752cce5998a8a9753081c55646a1854624643504ba78002000c2cd859f01b50a5e35b85d70bb6055c30e8297045d2e7e324881497370a7c5cac2dd05452e461e5872e970f01c42a385b90b6a3f625c1c5470b7216d425585a11fb106d622a81b496ef05cc57f908296630f1c49848cb8d461a7c19b8bda85bb415c10082dd11950a0618a802b0bf60a0482b8b3096eb17943974b71856a238a1a3c181068d2db6251816102352da61ad891f0bb6175c44582970c392d76037842e969f12ac2548b4b89ee2d2625e8050967700742f68b338572075e0eb829e96630b7402647c58dc61f12596c2d122352c9e46f866e8abf130c00c85e90abd2c8e38e86ec963712d40b84b158baa19ba405c5f710152c4e23f848d01a52c3e2e984530ed9278e1e389e313f52c2e22b841e8a9b17941df83bd0c4e17942a64b07877e421c1de4b0580562b6e2f28ada8abb121c2ae4b0186de2bee010800f22052ad6832843700d6175c20f4a8d89ae0cb2428c02510b621441de4a55857a270e150829f05e20b14058424d86462be415c82a1053e25d419881d70632014c2ea868f03a207f412690ec93430af453e4327864e2a323e3c5990ac11b9e12781ee8dbb0f1c52a422980ce26820eac04d049e08a40ea468f85a60854026434586823eb43228faa868319243238fc283db07b47ab86491e8507b632086431e8d07360e683410baa07b455a4341839a0d0457c83450e362f6c38c85b705a21a3c30981730d890d161a281f5109d0d16545834115f6073437386dd0512270c0ff8a3100360742191c2b914f90a1e3e383a2839b0d0457c8287009a0c8c1278837038a073414e82d103d20d1438c86210bae1bca57dc2ff009a09bc57cc2c921112bde3ad852c811308940444af1800a000c86f838f0baa103c1de4aeda076008c53e85f905a2270c15188cb04012ba60008ae78bee13ec572c4ab094e2b8e1e0887b0b3615d439580508b0f0c640b0858686e701ac1b94ae18b3611f402845238a461b022a6c5a10ab9104e2f280131396251437d873b0a2a15f42d0862700a1021e1ec85f30bca13ec1df83b90002223404384aa86af01ac21741d7866207640eb82df06ad0dfe28f8d56851717c45e840bb8c46104c1bf854d084102262fa877900460da41f78013041e017c2448803017602241454adf84d207e256dc92b12a60f64428c5a1159120e625484a70a7613cc02846938b4a2142307c2e30d26183a177c5e90cde) (ReplayFast.packedGroup 6 0x34a42f28d0316f6348425384ad198606540ef86411a5e2a045d7437f96f634846618d0d09ae0dfc696858f0c5234ba34cc3cb175d163e2c785a30a0e145408189d919ad163e0ca864b0d4626e21bfcd290bca340c26b858f17f62dec6908cc3032a0dfc34c8b6309522d3435d4b638c96128c4dc8b4d1a5d26e62eb88e30dd91aee69786a38aae2eba18ac2c516c633d46868d290bca340c6618b7b058e3484696831509ae0dfc5fd88ad040a43843ed437f9a522dec690831509ae330c0ca800f06fe34bc3208b0f0ba632ac7f887331282345a1bfd11b175d03e602684c101f2014218ac5e51a060a7c15183150baa129c25586a30cbe12b4086837f0d760cdc4dc84cf009a03e45fd4b6396c633d27e9cfd514d12e5e320881496c70b1415182f114d23f5c7e94b3d9a52179468149e582ba34aa4e4ccc3058e27245b08b5b1a0618fc2f286d11a5241ec3fc49c9998605741048d2b073a34a431f81df0da212b483d84a9201214a4102903513ca2fea0efccc303be2f5c69641df9986040c66b820916f634841ce86d120f61ce44e48d0d0cda00a40128cab17f6098484582051206077a4e4c73920f62dec69089b911762fec5808caa93730f24104839d040a1f241bd4209a1b6082468683c702ba34ac5018cc30206335c3968b971a5d08260ae820917f634ac01289b91a5a2dec6908cc304a20b1c26b81ac937308245fd80250cda436a429c15d1a5612b425789b91a4108260ae8d2b04120f3c42987950f1a3fc43e6881312aa0ebc30684ad1a421aa425389e31a5a13ec686485382ba0dc42ff85ef10a620220aeccc302ba131c5b1415d82ba2fec59e82a515c22d8a0aec9c91a1a00942ec90dd001e0af408f82a102ba2eca86ec4c721b72d8c66150d5895a4562570c4a90bc60a84570838493932dec690839713912f6610390e10f921f6c4f14bb399ae040c6614baf8206335a5c7c207058e2ab25c0c2b121352dee0828cc2967b192c661819516b60f3c59e8b63820a348259ecb3d0cba1e143a4820b007e04d40934b5b96b634aa5abc5f10cd52d4e151871f0de12c761a482ff0e3a1bc2471c7070642238a177c2bd05dd043e001830510921564087816e916313ac31448a189ae18a244ec2b5118d219622987f70d5d20f6322825a8f87098c44147998bb22282377c2a309660a8234ac55311fd19b627d8250873b34a4195c5e719cd06561958bb30cda2ebc86e8b63089a065486a8b1d0d2a2e3c5bd8103020a2d5c5a981810252005444b90db095a0f2437789cf07391a561958bb304c219b45d7869503ce0b1486e8b63089a0a8c1788569025a2dea34ad0dd16c60cac5d9866d175e11343ca8fd51fe240ac30f83a30812127426b852909562d4a336c19521aa0cac5d98b810f86109434a80250056436c5c782610cda2d5c2d982430f311f0e5c08865171e1a5401290db040a2dec0008005107a090c0ca90d506562c74336810516ae2d4c0c08bd9112e0d6c25687c312e9219601586958d2a065486a85d90df920f686e8b6317022c742ea883d171e00ac432483da1ba2d8c1958bb3163a2e042ea88fd0f4e1e7c4259043004a253c86d419586562ecc86e8b63163a2e042158195049220f45d7802521b622c43a790f0907b2e0412490dd16c62c74215832b1766113444e840505e220f43f14195832a2e3c1958bb304c2439a0cad0dd16c62c74215832b17662e0487490eb175e11340ca88b8a1d72e0458e90dd16c643ac874c5d5040607f412e90e7a1ba2d8c58e842b06562ecc5c085d504922dac4ad87a7089a212c5d7432b970217548738b8f004e0cac3c487a721d2435445c885f90be2daa874d0e7171e009c2ec8a42865743745b190e7171e009c58e85d9065610ac52190d486571f3419590db21ba2d8c8738b8f004e2c742ea884b06f20f245d7432ba1ce2e3c5c085d91002435487485d50f121e9c45c832b16d543ce12e8b6aa1cf176487390db1002435487490f18f4e1e245c08877849221da877c86f047d43a686e8b630bb2200486a8b1d08561f34815837d095a101c294849509522d4a873d0e7175e00a45c0820521ba2d8c58e90eb21aa3f745c08b1d21ba2d8c10290e921d717545d2c42b174a22e2874c01521a9439e5c0820521c22c741e487db0f9e22b41bd86d109ae12b424984a716a5438e006853680ff092406f894f04c21e143c490750e9e01fc05a50dda1ba1a52870d07b0f1635fa86ec3cb16a604145bd50db9922178c64750d59a56178c6944bd9802a2f6234acb570cdb040c5bd42dd804e0b721c2c4a7053e19b41718695070927262f585e3057a039447689c9024e0a7c150859920962b8428386950cd9433600c843b071d1bde15286f7146143262ea8b9aa187146c81050bd80820b527cacdc51eee11347ca42e585be0b9414f41e985be07a2855c6450da1105e2568416852b0d3414a504d85c241327f2c0c30df929be0348fe48a6f0db4537409f813e0284121853695332a6403680691941272626284c70bdd05664e480d700022e340ac80a0a153175483f4b458d5218fc5a249338056415c49985bca14b17ec42850a388a6022a84dc8e3053e4246164804ca113112c045508788be0142116c22d009912e625c84f30949421617c8fc4982b188c0dc4a7f87ae13c41df48db8412219a14ac2950b51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267c72549bf89561a8c25345858896098c4df45838bd21cba210c42110e2160a046c585011a062a875c04d043e0b4a86ed043172d41e62cc9078a10f14bc444411d91be0472837c44b0c152e6627884388f8709243e14a918b4e1c5a4dfc3cd20de04ca3f6c3df00a11c1625789988d4b1c1454889be8d3b1a745cc86a4836b0f5422a81b521ce1fb262ecc5d190a081c6274a33863628ca41cc8390a8e12a2137c33304de0c1a4a3c31b128d39d62f484c31376032c1c647ed8bae0e421cac38f072a11fc3f6497f88ae421a48ec91d21ba116c4bf43ab803a1314196838f07b60eaa4bfc01d08aa0e942a1838e8757007473a84c509ee0e3c1ea83a507562d3c028857b12fd43a613282631af9439e0008003083e176c1de48cd84c6233227ac06f04ca13d235ec0710aaa1af420e46cf8d9e11746ab85db1afd21ae29d89be897b12f44888051179a12aa395c3d70df6009443585d50e55437637d85d510b52d2e25e8b4b207a402c0c383b89ceb12dc1eb838d071e00040c24d579cea1b3a58ace231c3a1aa47104673962a1b0c1a982e90ce52c5658a8d570cd13f6619a81a095870b145614e758bb6205a6abc3210e112d262fb8fd90b912b864958ce7000239d248bc5151691106e27884f7086a2b8420d85d7122d2b86278845516962b8248bc4f709e210d420d85db122e0f546ab8956922f13dc27884351696244448b441b836a244420d50db9a42092477050a1803214da846c3dd00de24440288fd785ae10727a1c0170a6d1af622e86bc9aff01bc014833f20c60ef26abc001072134c62f48bc50af223ba443c019097a221a4e2c3d521be0e3400089c494570f54012895910d617544e2c47d12ad13f65158bc713890176012801300b90e2e27e838a99cf17cc1ec85e518a12aae1f48050817717a400c80ba94e70cfc0808aab069a29ca5d6c2c7016110d621a8bac98d70bc43574bdd89f62f1a5e6c5990b42106a585c06f16152ebe4df805097430c8451849a7934e2a723bfc4fb214223fa2c8c2611106413c058810906121e54192902b081216443bf45758bf6129c2ba84aa8f0717cc43d8783077d2e562fc88ff09f615d425343d180e215541e849b598d62f344da820b1dfd2e36248864917b92d8e0838e7296c319245adc1051c192d360828dd0967b040c706497f823e25fc08c4b11820a3772570c4a91223151c4884ad9820639b252fc2c7126e297c3484acf80a211142cc841a94cf04140838dd0943f380c0818e6892c7258c0de49b5840a2f324bfc2e712fd1e0e1f08050842f1e0c3cf4215842a085c026486384921e2c4314387820638ba171c38705c6148c1df4035849210ac01a8b6a83772b6456781ac81030df489e87cb054a3fb44da40358f4e1e7c3a787cd208602041bc8035037518460df913d0f1212b48158a670951084e0028b9482fb084c308817c8cc7175c33182a2867b175c18182a305420cf4331c663143d2846271880493cb18fc3238f42925f18fc1a247ed8bae162c23187ed125e12a23f6ca110a3a01422b9c6b5171915b6103864513910e762638ae0845b0b94116432b820632fa0e8c68f03a10c8e0818cb8841319043228d3080a709441ce8b6119ce082467a8a0304a22d841ce820919ea014c0158ce7049b006c126405384a20cac5b0837119ce0e741048cf51a1a330c4f283c7020a348450182db0b9a2be4191801b049a0ae45458d2d004e0a7c4ba86a9195607d42b980530ada1fb2501c5d516220ae454588370ba115d6015857493f3355c3fc49b7820a32e20f9c12f03e504ee4099043079e082c4db813a93c7175401283df077a120c5d049c9902a1b44821907b1afd246e38f86f491430b4c82682df123522562a3853b112a129a128cbb303be17fc0db89e50c9617bc0ae85d904a232ac014801d2205094645089e503be05742ea885319ea00ac85489331a5a330c16281ad09ae139c1288d209143279432086431a5e1cb46904853840e1a66130905283bf330c0ef8d17020a1a6469041df967a22845bd8d21198606540ae89c91a5a214c0ef864113c634ba4e4c8a116f634844e4815c9143330c0ae88a1020a34844f1c72d175d062615a84c1031122866978cf5215234b466185d512660b1401581051a4222841284915858e18a23cbc6410f271b443c7d07b12291aee32e858f8f2e23da0aec15d21b507ae25789f882bb0574695812b03d634b2205c3c714b10c561e38a03172507ae31f81eb1a1a330c275831517f60aac45643158c7e330c007810319ae0f2c3cc8d17148232aa0f5c12b062a2d6c6618d0d1a0634b42f284eb1a521aa40f58bfb0046432416281ac83d7082c1e6840b11ed04ae686831503d61a840118a7d054a2d6c66181b71a062fec2f28d29041619741e687850f123fcc3a487ad20560e8401f812b0b1d07ae18a8aed03d51a8e2518919204507ae18a8a7d05a20a8c17882a50d4634345fd83c906f607ac3e582031fda42344c546a382ba0dc418a81b7095a12a42f782d10d42096456182a30002225c0b08880862b33d418a8d0c86ff041465d431586fe0c543fc87951fe21f3486d89e321b60dfc18a87f90f260e9c3ca902b1fe206dc5ad858f8c9617fc2f7909f098a14a425384d711ee0e843c78bfb078634b443584f3084a408421884071a2d0dfe18a8cf506fe) (ReplayFast.packedGroup 6 0x1fce7418e9110aa39ea267c2c5224104ae883812b0e8a393c4288e891d0613ec47f885b2122129c29482c5096e1a742ce84cf15aa0f54374900d0542111c1528409202e1f947ea87f88e8b44943a247c98c92190c7504501805214023b2c44b00f51d165cf812a8943358c5f58c4487c7232c151412b89421f24095899f162219241f144a18f922d343e4812b220e267c741849109421fcc80887650e8a12bc321876f0807174c24d84030ed91fce3b287f3020a0ea46e947f39d023a84321839889433a0c588864914ba20dc80243998ba61f343f983af206a0e6425047c99cda3a24571812b220e1f2472749d1987a356c4008cd48f933a441038e9d1d060ffc4e88e7b0c820f1c74c87c906f612b425384d722223f1a571ce8902562b8c8834beb900233724e8c36f1cf6174c52e89ed1fe240ac61f8cd71002357422689d110092b8e5718e4e83bb07740de4ae39d062b8c74e86410eca3a62571c36f14ba187c7f489ed1faa3fb461f8cd711762faa558d04320a127c64008d5a92e70b143a049079d02190473e48e99d1e0ea473b48c59d1e1904745476588e20af48598765059e2732335c4fb0cd623fa1ffc4fb0956129c0c38ad515c6403455e85b9004a0ffa23bc3c708ed0f8e40a90431186081c8288b890e7d04ae892812a852f098c225863082573a240958e831c9e0a5c1f18e6b1cce21561038263089629a40f1879509ae40ac255852908110f8e741812b1c9e0a5c1f1452b840e29a43c6900f20860bc4420905087c73a4473d82a98896098c1548774852f3a0c8838e4f15d213ec42a83e3004a21ec81e412b9d120a5c8838e831c9e2314095897282fb112c295412b9cda39ec741844b04c60dbc36388e315620a941f88c3f11d210ac095880104ee09c46ae89f1134a05f420489070a52044c25448e986de424c54e88e9134a2fae4008d5c92e739ec4718263089618c43d087e504821024178852916a612aa462ce83220e13ec4e58ae91c9e21567368c3f04c6081401a886719ae1e54255902b1fba14a42968d5c852f0a5c744461d8c3a122c31d4297a20e0dbc2f1885502ee25cc5ea82968c631d643184297852e1e6c1fb85b917d521562f1836f02ee13ec14586e509551b0e42a8e5a861f0fbc2f4801d09a604745dd82bd118a0c3c36148518bd2214408e5005820a30725d7c425041d0fbe4af83ef023906161d584c510a2216c0128a2b030a13dc8108bae901b0bb43f7c4c5200a427a176c3ab098a427c16b84a709ee158204bc7ef012e0bb440647c7898626ec4778d310f8d44c6162913086cb0b141b251518c7e3a628a7c2c71f9d2f1625484a70dbe2f12885d12f1d19418610286aa973f2dd47444b55a0c241625a8c4a90fe3129c3c8c52909ae4092369c9c50351138688589ba88db399c2368e5689b342246e8446d9ce21e4473941978922172c2e9902b0ee21fc45cf90190a5e17fc8a786d3032e0f4e225846c832f2d545a88e7d080e102425083af084e10a427084d9032e0f4a8a7d0b308e20cc4183835305a54536271894aa247335445d8ef11ab523e6215884a8da72e7c82186d2906f1cec22388be8da720dc89143a984c6112c36b86d30daa1b6431983a908111b4e22582631112090436988f88daf098c7f790350dae0d628a5c36f100227b46665149840e33528a3ccd71bb2200427588051ab945162549005a00a129a3fcc7f91879450673b861f1fe644fe8448dd49a6f34dc6598801183944ee3bd86451d02098c22581e08b77098c22585bb03cd44e63228bd71b9944de0608ff106de1914809844b1aa2182c4d48ccd100230d289ac63f0c8a3a823c8c2630896051a2ddc5bb0f2144ce1638dcca2630a945d44c399aaa30e44008cd0a25f04146ed512d820a374a892c1051bb1441e8838e9a83c3079c3a087910d060782883ce5f225a44921dfc029220e0efa896c2631bb224dc3c88fed048244ae17884709c93391472384e30c8e42cc72881eb1c9230ca2b7c2070f9215ba1b2c29f05460a941b251298956135c4d35127840e0dac42986ab1aa6333c0148a42a24b397c74c863f17ae3762340c6811fdd448e102873ea2430a9480b511fa192178288ec3cd11092c7e8608b8090271b4440a8b5f0f16204c2568b1f037918165ef860504ba0b14550c1470c52111c55051198182445e7f890cf89c622b25c2c0151fb92cee59d8a8a949f0814368873f0f160b145c2865c823b00745dd82bd09a604720f5c3c903d507960f28837971224e20e9c21b057600dc2d681d30542005c41b8a4e9667006c599509189560a8c48c865e8d470b4435182a28f6f0a7c3db82a0a0730b34848470b802200da309c4d707861e6c8ac8507095a1c2a301c2190046180c81c81f883f707ec81c861286bb0a8c26a85e909860d7435088a5219d44562bd8560a19f12a45e285990af2433a889c5ed0e5d2fae2638beb095215e436f856097ab0af40078bd4a2230b14859510f8baa1cba885c4fb09ee13c42f484c31a622714028510992aa1e04099510797320ef2882c207139144061ee863906ed43fe15289c291430a7c1508331114143f60bd8b4e8f47250422587a29c93187c7f983a30896114c72481231a9d011602285d2a1f714f450a4af18a522e8a555c3db15e22ce21f6c3ed155543e63978e44a1ef1784372869ca1e3)) (q (ReplayFast.packedGroup 6 0x1f6c3f586d11282126429646878fde17d422589ef0c8e35644668ac90d0d27be2e986d11fe22a943c78d588fdf17cc2f885f51cb239fc73b8d550c8e1e4a1b3ce8301560d9c2f885f50fde25ce7318851a04e396a3f7ce830be23a6c055836708961fbc13181e18d0a07823f7c44b0bba29742e9860b1fe22a9461d880119a50d9e2f985f10bea177472c8e7f1cee191c52e836712a11e8e19480850be617c42fa8e831c86394c7258e471c92098c271844b12e51a1e2c886858d0e1a143d1451993da30e2194ce83010a17cc3f7827710a2146451c8bd5065123d631f825a8653068c2fa82710be2112c1948b5109761da404689a704ca24a44f7812d025e23d43d186771cc528e62f98e7a90a317cc2fa8e571cce20a46a943298bea09c42f883291cc6398431f87688653112c0d184910d8e2d44256876904c624a44d3878f10a2164454b85670652066a4d3cd610c7e357a414c78f10a21f6c51c47ef810a17cc2f885f50bba3a0c4148801134e1fbc72b8e711ba2333c60ec2c70f851fbe2f98bd50fdd2f1632984ad16a1269e7228e531c8e332c6e6842b134d2c1612489508fdf1774400802f015617c42fa87ef08961da452b842b0492194c30890930ca2398252bccd90c7e336a3f7c5f30be2177461c87ef13d922ae3e1824906c920a6741851901091fbe73f863f1cf914662f985191cf51d1622586de8e572f1473846df879223c22c7cc430c7e310228cce6d0896295c47842ed87f62c1c2d085c708d1053e27581ac825744d474f86411d4502363608a1b05d20a7a042c5191d060bb404281051ba62d346ee40859d060bb4042814f02560234747858f0ce223122c7c8eb1ab2009c83e4519810a41fc095439b8bd2134c4af882907860e6a1aec529213d0bb68928e89029e021409582d114fa42445ba82a306ba3f2c374909e837700ac3a2408d96ea0cca042c08d010a06ec8978e83225a04141e98ddc83770214046814f03761fbc74641bb810a3a0c046814f0b1e44d43f79140810b02340a7808505da442a042c12b029e1464248858f160a00ac4cf80c512660b140dd83db10b6021458341bb918606ec62088ab183906ee10581bb1d31163e0468671029d1466046814f05da3a22042c5bf0b8e1cac0428442811b44940a78e83011a41b428c8e888a93163c44f45198a32152474d45198bd214640dc45499d322e4c7f890108a33130c4dd88ef0a921b7c28385190cd141b673d808d8256053c744802b003a13140e080c516e206140468896a0af2da44c04967804e09a44b350278c8e4532810c451117d375e112856b15260f9439d85e3204e186a5e8c8632155053e892814f1d112ade854893e93e31904520480593e23a5a1b3c24918710cce16886a104b20a8c011830706960d3419982351315053e0a7812b172a0b443508e7b21220a8c01384d705e221946ae414f9d12053c1b388051ce23a545e88e7f078e39fc7419145095a2ada5e8ce711d4604ac7418bd10c82375c74f4bd19ca63a8c4378cdb002a3f746b088eb8da21ce430f875904ca1abc5d1845117a120161b3814f1d06201473986450ba63fc4559812b005639ac2ba8b9b09ae0b140d68dd71cdd20161b3814f20423a0c8a284ad100a23ac32289ad1cf540860a78367025600ac5cd8575058a135c82b81ad0c523a846ebc39d20412ace26c8e6693e327b42e98ff106de3a041e389ad216e12b425084a709ae23da475cddd15663a02402c36f1bae39e474b84eb22b2191406088eb13da3fc466a880513e1415e26b86291d2d0d9e1b38e9a9bab0b242ba90c116e201340788b818a7a275a1b3c14f1d0604ac1b38b811cd92f1631f8e6e970339ec2dec44b139a3a421b3c02b17360b142ba84d70b7a0d9c1cec2bd073916f674881ad1d310d9e1b785e1098e2f12078c4f709e201440158b9904d203c41b3414f9d062e040a785bd1d1a172c8a045bd829e2e0474185bd1ce2399c73986450c3e3fcc26c496d858a2e6a2dec14f17023a6c7418e9d0c8a0dbc73d8dd9018213ac4f68ff1115a451c61f422387922f220a7cb81025641b47478e8d1baa25b461d8223058a16f410180c10c521d2c26b8125029d16f63028e8c844700ac0ff9057044616f214ec6d11fde1e2c17881bd054a0a72836ce9b02562e0401585751736135c16286291d3921be21582491fc208fc4378610a0a318a481ec4d70ae9408607280770af21ca25c0ce9b20422e048a88e830c3e3fcc8088e7aa0432e047448e9b1d0639ec6ec84eb20da4092808d0891bb12e06727812b17023a2474d915100562a4c54d86d110c6335c860857517360b245b8823109ee286c802d0eb009a44040284b819d1204ac0d5ca9b0bc643042ba81ab21f613dc1fd805109021b2410f8b809f8f135c5f54cdd8556422236dc6db08112fae1628628973f01441ee83be934f13ac4d34a999532288a5a6c44b117d1da622587688fe313143f8909e825704ac72f4a19889627361e388f1873e1d0c3ea84ad200e2862095d125025519c62f484d3057a11c447889cd0ce11b862f484d3057a1b8243dc01d098a427c253889709f244522cec4e109f623fc25384b70b3a2b523a2c4fb14fe21ec0bd88fe8257393c09587451d112c463208d5e8b3b167434e4ae38c82293a3f9c64114b91d163a287f290a311343fcc9a50811) (q (ReplayFast.packedGroup 6 0x191c7db4149802a14da049c14909ea11042f9809300de01ac22d89f6876b081c2fe409381260ed459c826304fe09245fb86678f460fc222dc20708b617f65b3878d20861e8c0de445b8e4a09fa1dac5f70be6347c7d0824920b2098c3d08fd5126e389a049c45b0c460dcc1b68093083e0ed451140938b6e050c2fe802908ba3f74049833e8bfb36c410381db16ce1e34304904321fe258a22dc5f31f39110627a872a8763154c2fe8623084621c41d8845b088117f62788b2489eb05242a984a90c46249c1ab831316ba050c0d181db04e2199c27a85fd0be21c7437a8af304aa1cd22fec1db0aa6188c25584a90bfa1a6c34b829f0e6e1bb433287068ccf188c2a981db095612a418985f709ee210c2a682ff098e1c1a0a4c149177d182601290e28293052439585c504c6182403587b50cce1e8e152873c8ccf0fc40818c268c13436c3d182a5138636c20a4c36d0c4618244b081db0aa62d74217831106ae13f427a88d304aa076c13889950286068c39e89250226052447d44fd862215c42a9862311fe13dc27e46098cce3da45df85c51b6243fc13187ef100a01ac3da83f10c123212402cd1f0df6014a3f7c2490f472d540df47918ae213dc2a988ff0622188c1b6854d07f2238a333cbbf0622154c39e8667213e17ba39ac8d311f626540a489248e57040c70844fd89fa15fc3798bdd0dd908e613088e30de60bc411c87a10f3e3f548218b8b209d1bee12490b8826f081c1e686bb171204da361c44b20691a2e2388fdb216516f689285bc8ca3391c2fb8e528b7b04e474445bb85e2403a154ce83010a04e415485bb0b7a17e472d8e590eca373a2dece83027216ec2de86511cfe1d946ed46519d0604e42dd85bd0c3e3fcc552912c8b7b187c7f98e8d227e39da2ddc2a9010a17ec23bc1390d850aa61548329827243c2154d105032e04e44618e86827304cc04281390bf2175419482a91cca19042368e60855302142ea872f0266021419482a90baa39cc320846d1cdd0aa628c8477065204e404281331d060aa42fb85d508da241a23bc329010a04cc2ea8e550c8211b4728432982723a0c04285f70bf2146419491050ed23962194c1391d0602142fb85190baa11da09cce83010a04cc37d8519032e04e419485fb0b763a8c73f864108963a7c3e389cd1ce116ee04281330df604e419485fb1d0614640cb8645226a3a043e3844b139a39ca194ce630c8a399209cce830b7604e43b48e7e827316ec28c86510266065c04285d51d06187c7f981390e5e2aca09cc8150baa04e44028329079e082c09d868a865323ac19445bb8df6194428c8133010a175474185fb1cc639942dd88150bf617543958c35079e082c09d85bc8e5717ec8a588eb1aa11bee09980850a32194410385d513921bec751864108da3a7a37dc0850266194428c82071392175423691348ca304cc72a8e530c8a3a0c28c80850baa194423bce4708ee43e2328c1331caa02142fd8e432272394a28cc197010a175432881971c9a04cc74b80850baa3a0c28c85f70df619042368e928df71da473c45198bba3a5432290ab01823fa483d87391fe21e7428c8e5d0bf639e4225860b135243144e8451983b617f41318b6b14ba1462345c8131cf916f64098e6089b3111c5e08b5e8267393c0cb80850baa3a0c09984d90bf216f432888550b75136609980850baa3a0c2de836709b21cbc39544d9a21e174c7f884d91ce119463978e6a82730f1c2e989ad08963fc425681388b7b04cc0cb85bd1d05193e124842b010104ce04281330bee39ea099c1331cf518263c88b9c826702142fd81331cbd16ee3978e5682673a0c0428e4f032e17542dd864f0c121cac32885d504fe04cc124858f14ae256437d84b7087643f2328ce950c7e3a4a304c6090ca239b426189588ca304cc61f46099cd6130c3048959003230f48228cd48c9f3a0c04281971c9e16ec345864b0c7e3a54131827f040e092466d864f0b1e3bc43d18d608c9f4424327865110411a2e7418085032e393c2dd868b0e6a3a4c13f82070492295c77889a70f47270c5b382a50f232ac43c647359d22081c2ed827f0e6a3bc46ae89c3134a14b4807852905e22992345c68b0b1e3a4c099c263040a04cc3c6900f20860bc442089388d1730fc1028685a256403a2ddc5d50b761cbc3424687945606a2342d1271cd516ee4f68a5d1fd2187c7f68fd5220a14668918c3c8933112c5e2446d80ee0394238831b0d150d9e072879111d90ca62ee851883c33fc48158a3a832f0d9c74180850be617c42fa81971cc6214472c41979d0602142f885f306ce393c0cb81e11cfe3a34225839b1d3e190c52e8a0b175e310a0f0c46d1d06112c13181e1065111b651c808486cf021488781968653098c225877b0ba60d647f886891281065e74180850be617c42fa832906ce172c23684990ba63fc40cb897311d22a9474d41979cb239fc74081971ced11b672a8e531c960f4c72343678bea17c42f9836708da17c42fa85bb0d0a398c1d48ea28d0b16ec2fa8685226e3992342c5f30b761da41318685227516ee2f985f10bea177472c8e7f1d02191485589ed14ba1e3c61c43679c8639547298e47226616ea194ce83010a17cc2f883290f460d9c24cce711cce409c73443678d8e3a0c2f885f506ce1fbc4b987ef0be21a1c6b08e8d0f1e) (ReplayFast.packedGroup 6 0x118438f803f0b7a104c08185e51c36112c049828b1fe210941cf83c312f90a2e1458a9c8827118438f803f0b7a164420985e50df61d8c37a441388261caa379c7a70f1221da230c76d0de611840f0c44b03c2024a34dcff10f9a1a6c456407f840a01fa0eec2c505460a7c17882a503ba3fba379c03f0b7a1c7c058446188c200fc2de8763020630aa2a6c1031c29118638f859108c2153439d83e513963d0422cc4590be60efc27d81a90a7a28542bf86ed20ae222a376c6ed178e1bca2a6c461007e28842de44618b221e342f9873b07ca272c22c84610f220efc27884fb035214f450a857f011a15342eb8c508f231644778871f007e16f408188ab197d1e3601f85bd0eda1c7c2c881030e560dbc4008cbb0ef7193c50b87248edb00fc22d85bc8ec7098c333474986d2419a39ac1031c451c9680087e30fd6410c39c88768e3f00fc383c1070b791bee0148ada8deb1cbc63b46318c62187a10bc21716d51b4e29489dc8b473fc45c945918da600fc2d185bd0b221cb450e46e19422191c1554109825e04222c8c5a3007e16f488d82c50e5a0c142c8826108a2220c3fc88af21b5164601f85bd22360b14363810508a21642369c03f0b4616f439686d284eb17c413a46d3807e3e04082869f807e387a34dc4d71506289234bc44b11e1168e2d18a6c8d1335146a581ad1a911a1e07288ed073a11c415e87c4838313140e0843b035118e631f8a5c890f17cc2f2808707b21b4c26184b7012e2d2c31c84871302276c00089528cc71e3c31f86d08c271314343460f8cc60a822d1c03f08b612f6228825088b7040c70f41b997761b84859895f0c1e06e21f5c44b1022024a145d02b012509d635b828b04ea1a7a1ebc20301e90c4e1038f9c8533081c3c4879513f10946130815d019240ac05c8153081108e62f8876281eb003439d89cb0b9e168407a422d84c20fca09ac2671211043e0ed820518b902c60818e28815b40a4566403f815a2d7408780ad007e10bc0388d4f015a10bc038803f0162391c0568553026902c601f80ad085e01c42a9862303b623fc6e68e53058e02c418982f11085078e0818de8821f00fc52480ad0aa6043c09ac4ab09ae13d2087c10f015a154c25584f711fe12a4311854d0e7a199427e410f807e28da07cc5e507d62bf2056c0ad007e0f5c116810f1c9502b601f83d7045a132c725403f815a043c0568b5d007e0f5c74440ad815a0d5c01f83d709963a22056c4cb07ae00fc07c8623015a04d455c8d52826b154c311840104c208e466784ab095210bc09a84d7083614540018ac11ff612f422383612292078a11cc55304921bec14c8ab91cce39ac0bbc5f30f2102b66698d591cd2092413086fb1d0e02b43fe8e771d1a1f0c11c84530d121e3c5f140f9899600fc1eb845b0b4603e44558c9c81f3154c311836d01f232cc25584a909ae12b4838825101ca33540bb8a5717ae336a14cc2990955116e2d1845b1aaa3274124879104fe17cc6ad445b8aa6188c0ed845b19a232cc47f83131086336c2d3c2f11759168e669845b1ab1156608784ca87af0f5c08784cb07af0f5c892410f8ab22cac037836d021e0c147fa9102899f2124267911a8a831e5443344f588a61db40ae44cb965601c42ac8623060a132c2d386f48997446c18288b702e1116e124836487e743fc1f843d7892208b21bcc3d706e50c8e5b78de6861b098c17fc77b12063fba0d9c01d0bca06cc446422d807e07960838a0882bb1e543d388ba82830fcc09f8140807f00fc083810306ae38a201fc03f02ba041c5ae832a82bb00fc0838b5d00de0db404e8103208a309a049c7a70f2a291203fc7890f2a079201fc07f007e024c0ae8ca3020e2ae4653415d8492041c517827f157236ba049c093072e08b417f810702ba0c3217fc22d00fe1bec08381031572389a116c07f007e0c8c37d81031c0904d6218857d026901fe01f8623020e01fc11682ff0ffa107c1bc8ca6883f188c2a988ef08b50de68228c1085ff328c5e186b8845b00fc083807f145e083c21889450afa040c09a8d4280ff041c0498623045a01fc2f287fd05fd0c363978d2085ff1cbc265407f807e024c0818cb9049201fc63485710533135c11cc4530fee4162116c1070126188c116820f128a1ff42be8431026a132a116c03f020622ac65c41358aa623bc2b8891700c3168c412403f812601840818623028630ac10283c921c21f6c3e7839f06f60de422384ad084a107c5d880030a822dc449a8819026a047c01f82a50e921e1449c417989ae17f207cc57108a6099c12484d701f10186049810700c205e42a98623095612a408184d7095a41c46608d4501ca092411c4179820614ac71340f98e820e8c16287d1061a0a7a030c10705320db4311817702f213d42a98807119e12ac2178311137213cc00180050ffe1c7c17f829f045a0434030835b01f113d686d81031a860d961b290be8533041c0498623020613d46a185530ae210bc1888003000a145418983970e3a1bb437a82ff045a184c04682988c27199439e44f58126188c27a85530ae2135c18985fd8e3a1bd429bc2f110c913d6083809309970984229873d0f1e0a943ed88330da21fbc1d186330d06349222dc8e306262c8a14cc61300bf017c14c83768127041c04943d7803210dc1eb84cb071d06ce1a781b28883)))) (q (q (ReplayFast.packedGroup 6 0x1f2c80381031f5a10220e2c4fb0389077e29a82f90e010716081822a832b040c6fc416d8be6018c0b681c515ca272c00084ab0a961004234860106c2129c25680c3032a3c020e2c06302da13ec27b84010be611a424081c5012e077a0e2c36f0389077e031816d080213dc2348481074a0ecc27d84f1088e17cc1b7808d14a60ddc10182e503be08bc33c81e31e0a3c0c6bd814683c72e9467a41df86de0d3442182f110361bf412481de832b193c67a416d8be610040718183080217cc1b781c502d9060e2f984a709560ee428e854b0a7e1ef20b6c73b09e213dc27d816d147a060c15182f11b063c842288fc51e45060e00282f300a2000404688b705aa06541698349069a0c04117825306ee29bc247898d030506561ad835305be094c1bb848f131a43d40c1c1831b06317c4518cf4830709c462c8d7b006105b627b84f10305018e200816d0a32018c0f1821d05f206542238b950e9e35c20cac5fb00560ef41b78194843b040c6f841958a6a00ac2fd84010c4a0d7c0fe825d022a1e9c815852d1ae103ee0818e3080c705b4200851901f617ec0158b9b059a15d427b84f1172a0f7c1fd84690e46120c39484a90686192c3b6838100c6087411082b105420c6c0ca851e86872e541a143df8aea13c42fd802b17362e540b684010a3203ec57f84f709de192c3b683df00a20b5c25f81950cd113be5ca84010687203425a42d78af214e425440fb8bf600ac5cd857509ee13c4200836f01f60e942348481038a0b5c54982d485af17ec0158b9b059a0b242ba84f1172a02345298377040643ac15a835105420bc415bc81b0492014a07dc401172a133c2fd802b173615d427b84f106de0ef439d83dd05aa014407d81c58c4a258207dc2d717360b34164808d056e08c426089d7031203ec2bd90eb023607f40e28c931ea634bc4518dc4856f0b5c5cd82cd05920be411884c113ae062407d857b21d60c1c08d81fd09de071430c834300a505b62fd802b17360b142ba84d7172a05b415b8eef1ade3bb417ec56509fe431215bc2fd0bf600ac5cd82cd059215d427b84f1172a10041d284690902178c16682c9056d178e0468377113a43aa18fc63f1df10bf62fd802b0aea13dc278831e82db15d4278816d0bc60bf4364847d07550bf62008575074a13c42fd802b17362e5457f82cd09ee11a424184b50eda11c417e878d0442278a3c6c2cd05360bf433782210702018a3b6c2d5024d178e0b6802b0bf62e6c2ba84f108020ef42f182d50eda049c25a476d8aea13c401585fb12ae1b26805853f169d178e2ba84f709e20f7c4d78050896b17bc312893e82db17ec015857509ee13c40b6831f877a1cec0c1c3dd030505b62fd802b17360b341648575096a13dc2788b9508020e94234848102da286c15bc5e30d9243ac15b88c682db111c2408377040643ac17e88c7054a0c7c0de816d0f1214a4819474f9f8a3bca2c0c1031bbd133e01585fb099d060e028853f0306000c2c0422b9bfa34ec3098dfa8307060c1154581830611d2252c0510a7e12942c084748e9314fc50a42f38a7e0bcc23a46f5825a04bc2b2469f9256254c26184f7138a11a2309c451218d14ae5d28fe110bd133e4ae895309ee1c8c3008469090239d404b449590c61b421fac1ad1d810afe3218ef685330084770405b857e236202bc3c30f51008602d803f026e015c0108f9d007e040c34f41378e5a038608185bc80b7038402d80570b2200fc1fa905b10aa0dbc65e8801184a04dc14c84d70f9a129c25684c5144a38021fac1e11c3904fe31f872481c30084714405b8a56016c02b80e11c26015c2c88b8519821dec3b18e050c2630a2070c59100ae00847b38b851156347a02dc52b0e9d0086082802100b6015c2c8803f020e16f40368749099e30a2010c4950042016e01f876c8043015c2c8803f1982041c2de88492236133c15282c518522ab40108801001a03a41018feb00b61bd44c383f5027e038224ac03f092a1db6083869f8b7a2124898911a892b1a7c02b84951c091d3e02b803f1c391d0603687488e4b3fa440a8fed208621da38fc5d512b11bee8818706892b10ac37987250f9a1252049c5f1012518c622584608127112c318405781261cb402b44598be613dc5cf44038e760f9422c40578b22024c02b840322360b1442482a5060a01b40628749099e098c3f7888317ee090c53780bf0ebd100e02b803f0126164403687490df6212488d82a5058a100c80b88a70aa2112c24e88b48807133c38f43998c861d92041c4ad054a26aa02bc0570126020c1cc84cf18d10e6604984cf02df0414610408380ae024c04184cf190d020e04184cf0125020e04987410106212415e810502de30b432184030731020e049859100da020c63c8b8517f512be257913c8e8300fc38fc10518491bd6007806d03022bd22a8c44b04c61d022a2c06d0aa206740b544618c3e40d47f9849b074505be4808141892e127c80e40578b22024c424800f057a015c459879908c205044db8d008283024c88d82c510920a9455682031a4204146628643095e26647748b5e81070924182842b0105015e007884900da261c0c0814101d215142a88adf21ae028402880570de9020e39286f30a521d3c041816e8deb12147f54461a2360b143e14413820a3802145c1051c1d024e23085e50e5e) (ReplayFast.packedGroup 6 0x37822f0c4fb16ad04d6021808715ce009403183d70216382470681351841042e2fb84fb11fe14a420085e12122061c162810b077117860c184470ff113be71d86411c6d0f5e0218ae7004a13ec2538087080212ec81d90af11fe14a403181db00fa09c46bd83d7088e13ba1ebc4090fca41d405c812f0242237203ec04309f6129c20085f706d623fc256852915ce00943bf833b084a040c04281830186014c86c404380fa010c6ba8d770c8a34e46ba8bd700c5010e03e804307ae372c2f086410b3a371a2f0c063220a36f21ebc04300fa0f5c0318d450ada35321ebc07d00c62f5c2368662808711b4031807d008635d436c8d388087100416a807d00c6010c6e38dcb1b2a19044f68a5d139232bc1eb8c188087100416a85f300fa018c1b5866314ba1c4469e8c030086272c39d83e50bc213dc234848111151c46031807d0db32f5c331c63f0f21010e3b689ed00850d666f783b51c6501f6236807c84570b1c41e40f5820637ba03ec22b00c601f436c80f50bc63bea115c06306b2198c115435980c601f412dc25b058e1f1a12dc8f504b60ed43228fb885fb17bc86c422b9df2066e3c790aa81eb1e3c3688641076a3eea03ec06305aa03d40cd807d1bdd066e0cd8ef70f8a3bea0cdc2c711ea071477c407d89221db436885d303e240ac228826706b214b403e80b9028e1c442b38153033503d6200806305fa08ac3e38e3d1c821904056869914ba331c10180f5185d1f1e3b687928457099c11542fd85fa018a36ccfc304c2114436b87f904421b6439c908a85fb0bf47de8fc10f8b114432086d685fb0b1c47a82fd1f7d1ed63da876d8c7e1db23c1c7231f7e18fc7e047238c8a1c8a277c183035504d6320813485fb11445ac42d585fa025c277816909020b521d9c5bf0b6e13c43c141ab8206065a031c3b303562e542ce80628a1f040c09c422188a21fac4198bd30a5903ee3148e3a80c70ecc03180fb0f8a088428747c581f60ecc015824c8cef0b24166845917420132110c02b0bf62e6c166857509ee13c45b88b810442278c028460d904e20c430686770c651ca6396840101c103ee03183b30e5a10042de872900c61cb40d580fa8bff2e6c16285ff035a37bc3bd8cc6851f0a3c0fe45e38c8223aa031c3b3005617ec5cd82cd00c6178c3ccc24d05722a2c2e88317060d178e0318401076600ac2f18625127e1a26501824c80c710041d9802b0bf62e6c162857509ae2e540d580630f3204e408186890f7a390471e85350fcd1ef60d686291c7d1ed672087a38c8238f2139c35504e51e661d98401005606ac2fd8575096a13c4364c66b0d9103ee07d8e908f2319146e44729805617ec5cd82c50aea135c5ca81030e511e3670581ad1c111db63228e3e8e5338e40d68e368e4719047de46e589f6129c47f85f706d612ec34e86e51232178454585ee87670ecc39685788def0a8437b82a28e0b040c72e43b3835610041d9869f8bee0ffc27d88ff0cff152c2d5c4a7207623b425d86c50cfe1a721d9c1ab08020ecc2d586cf0ce21c1427085e90e9226ec261867389e219ca2d5c3b31fd21a7c3ce8529213e16aa34fcfe920821e7421283ab0b5512c613284b0876706ac1d986cf0b3b131c47684f10e510ece1d985799bf213660818e5e83c7078c73243b79cc6040c6fd43b3876620547f490190f3a136429484a9095612b41db876d06f9136634f83b31fd2401c3ce900109b20edc2bc44d9a06a205480c84a7095a13644aa802508a230221d9c69f102a3fa480c879d0e4614a425484ab095a16741be83b30edb10ac2bcc74f0af232823a7c36b0df91c8e3918ba31b0d1ca61ce90b3057a2f82391cd83038a3c8a2cec95506f60f0c1de802518c2318c0e28c088773129c3f483b889b3136481a43ff8b3a0ffa382c6cf0f8e19c22d5c5ab1af11b3e3678f250c8a3c9a367c6410c7e3ca2352ceb50c8a3aca34fc1ab1b023c740e28f1a8ce33c143228f028cd70eac84f8a5b12ad19a612491428bff37b44318cc48bc7005c53c41ab91e606aa0e2c1c504ca135c4d186568b573c148628f028af333e48628cfa8abb005c01b41ab8bfe018c2ae857509ee2e540158a9b0be606ac0468b9b21820b245b88b81200915762ff80630be60654200872d01090566033815885fb106c17e410f836e043a29cc5f10cd511b61ce846c8a3b06e433842df85be43aa28cc6430e0901761ed805c89ff1af436744ef8b8e2b8214ac4c31a610a26144829485af16d416b44d58f9223120ddc5fb037511be47186a4812f17cc04b4459a182426a1efc5990b550e965c68bbc870317d46eb42138bf2084a1b0c675125d0d7e1b790968693128c2374077873a01da0dac43103690d0e0db8020865b1d24572831b89e2116217ec0870be60bcc04b84f705c90bce2f285f309aa1a7a172c2e5000241944a942e587b217942ae89da85ab17cc04b8ce713020d6c360422f87ba0f84252422b9c16281470641e3820637f20b6cd4d0c52352a031c06302da360478e822b03c60cb2115c06302da360475684011dfe08ac25384ad0c9e33cc6fb81030a3212ac29482650d6612c4178818d14dd08ae031816d1e3a36040f1c4d709f6071478d416d80c605b475741c588a20bf44818fc482db10042f9806302da14640e284a70956061c256852902d20ee453d83c306f6)) (q (ReplayFast.packedGroup 6 0x36242068b0c82ef040c6b14115806204540bb819b043a155435e84a911fe109425684b31d850876018811502ee066c10e82671bde05dc08a803109f62b9c1ac84a71bc200946f484ad2212307a10ec21d11fe00fc1cb85470206394c32884fb06b216aa0cdc177033605dc018803f022a0cd41a5855500e205c42d38df0869704540188177007e078a19ac1a3066a1a4c0d24177822a00c40bb83b707ae3acc47f83590aaa0d2a1ebc031022a0edc75281771d6a03043e6841707ae390a20bc1150b020ede018811502ee17ec01585751736103426b82c503c618a401586a1059737bc10ec1031ca5078e10e8e5482ef15641fc8ddf0206390a08ac031022a02340bb835903c60b2c71c878f0da229543b642cb8596040c74d42cb858e20f40818e9c83c700c408a808d06b205dc0f182cb1bf6373c6fe82f90c8a271a046c3590be6155435e80710796103425484ab09e213dc23a88d70066044c377808d0d7e0a7c18082d283c70d640f182cb076d0f76018840d1e010d660bb85f309f623fc253853b1692403455e861883c7068c0bb867509060b2c13881e30c8a1c3c132861f125a1eb437a42cb8aea2a6c27b813500a224444eb413588aa0f741fd4115806204d408a82cb082e0ed41ac8ae7004a08b46144417882e155435e84a9084a12b4259c37d0f1e1f3a20bc3b502063a541168ae7004a30f2165c11505960a34018834b0aaa23fc790434b876e17dc27d88ff04b7151c2d5411584b619143c9825b0c8a00c409a852304b6191416586d10e72099408a8e5e84b719d4018828d059604d41a584170b3a096a20bc2cb051a37f21a5c2710cea120c1a5822b0c8a148c0d184170e09120e5f48ff90e2d105e33a81030b3a1c3c1328e61125a04b45a2434b9e4624ec3ca87cd02060d2c1ebc5550d7a105c254434b876a3a5a09ac2cb00620d2c1eb81351be50f5e08183d715ce23fc0128555186e08b472b43d79e060ed47a5434b87ae0b2c146834b0c8a1b443c78df288d314a438043d785960a340188d7b069619147f781030da20bc43c782a10546395c2aa84b286973c141da8f4c85970a34018802b0d420b2c1a581031c82099417c8fef0c82167471e434b881a3a6a165c02b0bf62e6c162857509ae1a8416586291c6a16743de42cb8bf6040c0158b9b058a15d426b8629005617ec5cd82c50aea135c20686a11d2e06b42ce8ea0851b00c40c1c68709f9030e7c781ad1f3100c6021866b0e5a00c46b58de51d723b740618ea904ce060c76d84fb15ce129c01284ad189a442476b85390f2e3b620c1c72d04563b72061c0430e5a3b742fd802b0d4215d45cd8fc71db500c6335872d00860a341a580311b5635f46d684fb15ce00946078a5d0c8223b46d440318cd61cb4146834b0596010c01880c315ce00940c185390f1e08b4368822f8c8231fa0c1c4fb11fe152c2fb85aa81871e3c368864107fe3e5a018c0430cd61cb4146834b1e2217dc27d8ae711fe0014012854b18b616ac0c1822f0b9211a430084832076030c46f827121d233c401889130a250b2e0218f9b1e262ba457388ff04ce009464183f1054a0a7c15082cb07ad0d2e14680430cd61cb41a58d411afa36b41dcc64517ad0d2e021866d00860d2c6fa8e2504ce191433f434b80860d2c2f983b904563c321dccf130b763e3a1a5c043069619140608fe90f9a3fb434f82c50c52135c1dc844721d2051a34fcc6b05450d2e78983ff06963e622ddcb8f040e0a942dd82a08cdb38043368efc851b15d427b802b0bf62e6c16682c909e21a84335836b051a00ac350872d08d90a3644e86fd135e0b7c02680c700a22f7c14682f507ba049c544469d8c7e3e62344c1031bc919ae33581388cff272452e8147040e3094223873b1c3919b61158f3c8cd7010c22d440d87961af42aa8575127e12a427b840d11ae0fea30cc3dd1221148e2aa86bd097b10944f044b78a4618621fcc5530c460dac2fd802b127e19b42b883110dda0fe427e44b59bca0d0c6fa44a58b2235f219ecb3300fa00ac34441d194c62ccc15c8b810baa0cf414f818b03a21cc4347897521da1de4169446d8b3a12d21ffc68708d90f565c0894d098a427c2538897126a13c44408353215d06a62fd802b14fe131433581a8869718fc5eb40878bee021c1ff85f709f626ec0438ae711fe129c002854b096e129434e83d5201a1c6c2e4834b0d890616262871f0309010e0218d47097a1cb4021898883a30ae400d81d1053d198e3318dcb0c82371a031cae909f617dc1b584ab094e00dc03184870bda12dc87b406395d200dc47986e48087018c02182b9138512f60218401097a1786479869e8b37076c03e44bd80c6076c021807d85722a2c00d829f06620b4c1a9904d00f90f5e0b0897482173d543208f5880fb0c1c1a387308087018c0218343021601f469c410b80861cb42008063097a04ca03ec401026e010e20080430bee13ec47f83d70216010c47f852915ce009427d85f70802021c2f0807d1aee34e46b38d730c82174c3e6902b02060ee480080850b3618040618c9e80fb042c021808711fe1784573802500c601f46cb8c0b0fe6364a03ec04311fe17840858ae7004a018c03e8d4d1a921fcc601410b808623fc27d85f70802042c1ebc67f07fd04d61da8e048217010c47f8063010e178409a83d70216) (q (ReplayFast.packedGroup 6 0x135c16281a9035a18fc0bd41ad820637b20bdc0310e5a05ec033857509ae03c42fd818300522e6c162872d02721b4442c8103162a17fc6f441a987ea3af209dc063006204ec5ae822b00622e1412b413b80c606a40d6846d0b3a077c018806d0d9e00a41b586d1102a1e2c140838106be04ea1c0c24910de227c785413b99ee04ec679435f806201b4014836b14450a0662d89ed14462fca0efc139020637f40ef8df4835b06a4031803100520dac2368671136a1aac5218cee83531cb414081371bf200c401485fb0aea03c40bd8b9b09ae019c16281ad0ef606a439241ad998206b4662432197fa06b45fc417b806200a42fd8b9b059215d427b90c1034213c419a8459009a0a6c1908b530a7a05ec58983be866b00a4134828917bd0a060188029026e38146f985fb0aea03c45cd84d7058a1e32078c031005217ec5cd80f10ae908ae018802901fe11742fd8575081a1b2c2e08d7e81e343ec0788b1e80c700c4778822b050207644e5873b09ae100c223806306be0cd46f28cb51be210ac38782630eb610121afcec5122a3782031c9cb00621cec223840309ae0764778835f0702191431f806304920e1471282630856256a1c2c0310be6040c580808480c707642f98cc900c634ca1c0c1d9160a2f5c66486d719790d7e1af86451c1a3074684435f960a0d6665c8d0906971c3c1318a5e80c7040c031433580620cb608182fd960204e2179c9ed1bc90bae5eb8cb485af38347a68d09058e226216ac34305631cb42878de0850308ac14082b105aa37ac1dc8ef485ab092458286451f6a453c71d42b183060d0c14ac72d16da04e2140c22b00623bc4140829519da0ee465a42959a5215b4697428183060d0c3968329020632d2115c22b03b20a02146c6291712243a063c0311de2031a140c73b088e00c44e584030be63bc41b583810c4a25843678f0d19ea182c780422b80620dac11580431e1a096e037809c84af3abc67a8f2300fb092432290ab0fc21ce48774043806217ec12b804300de117403e4257806200a41b585fb0aea2e6c82a804305920b342e082d7009a095c17e853d1639095e15884bf070908ae200859d0bde08ac0188ef11e0233d47578f1f0c7e21ba115c5fb127e010c5c0862480c7018c0424227905e03420ecc03100520ecc2f9845d102e28f427b908c83832fa454883c0837700740e083d4824b089c8394043806200a4021407d8a763f5a01cc4e909ba049481b803880c700c4014832c80872b9427b84f100621fb41df40318062018c12d8042806306ec031807d0061018e021869500c613f20ddc043006200ac1fc8b951e860cf20cdc2f91fc504567a981471ea1030e17590ae80c7010c2a983570c4600c41b585eb212e0ec40018571062243ec37687030cca1fec12b81d8808700c4479804300c604540cd80c31b55066e2f0803080c700c447980630336076c01885e100f9018e0dd822b0062010c0318e228457010c3968086843b191434e41bb806206ec33a859b033506ee0cd803100861cb474181030e7a1e3c15d86d1035318fc710419b818600c4021811503361784788419b8062010c2fd8b951f3606a47cb864104ca066a061c6750062045403e8043006217ec01585751736135c16280c3035318941af419b9fde0bc4545411580861cb422d8e82810f040c74140318062099c018808707b23fda043c043033604542528dad0062021c6d586451ad636946be82070da241ec8048d40822b066c0188043035204546d541a98336010c01885fb09c236a46d286a90336010c0d48dad207a177a0d4c1a90061066e0188267043a00c4021819b13223b6a0cdc19b043a010c0dd8edd045637920ddc0430336076c0dd421d8062099c0cd83430062010c043828d043a0d0c7cd8f8d0502081c7cb86410d310a360cd83430062021c10e80430062066c1a1808706860a041468e1d0eda214a146c34305020b1c11588f51f310a062f484e1098626ec14a8672833700c41338043072e066c14080871e2217ec015857514fe250c08186c902710a0601882670336010c396813905022644788428184ce00ac350873484cf06d420d88950955087617982d48337066c0218f0c83771cb428784b4833719d401880430336133c02180310bf613842ba802b17360b1426b80c38c52030a0cdc02b0bf62e6c162857509ae121c39684e10272040c70e81ad1c4104560dd8086811b0be43574031872e00c408a819b011a35d46b384fb172a2b9c1ac84a71aca00945238d6f095a4424603408d843a066c08a8031066a099c2aa86bd00e2023425588ff02e236f427884f705e2081c2168145195d099e0188115051a066c506825b8bee13ec47f835904b508760cd8115006208742aa840d11fe361a10ec115043a2e54535421d83360454506419b8062045419a8675043a066c01f8d7709060a0438781db04e2098c4968d4f02a616ba10ec115033608741338281843a191408a80310336155435e84a9084a12b43b78bd71a79099e322836b14ba3fa47f68bd7160a28fc69b421d83360a3401881151b2e08746b185550d7a12a421284ad04c635341be8781126d087608a828d1611066e0188115051a066c322821d0aaa1af425e83dc843b066c10e87010a5212ac26b8629058a0a7c15182811b05087617882f90546354416290508337) (ReplayFast.packedGroup 6 0xbc43b28d391be2099e29786b281f301ec76a826700f70e5c00e80f900f607444b282d105d62294151873716ea188c178908f2046135c4328a1280f72e4403d81d084f7400c7704209820a37b20d4c6430c923be207cc01d04f6179439780f9061e06a44b285f5177e08241a08ef303be29da104ce4b1dca35b41658ee6835303e413d85e50e5e08242f2872f035200fc42641a983523bca0efc2ab063d06a60ef81a905e6041c6e642099d563b9401f83231dcd03e613d85e50e5e00742ac80f905de0c844b282d7068208242718b0f12f108266ba82091bdd0b5e77382d71dc90c8613d85590bca1cbc801833281f317941b48437039203e457e80991fca0f9c190844e86673aac7738ee506470bcc6f342d785ae35b213dc39704f607420d4c1a91c850c8622f882c86371adc46542f38c8a13ac1a542d788a6099414384e313e90b2e229908484f70b5c03d82eb059601ec187801d12ca09ec18d8ef309c6191c2e987711fd20bcc7f888231fda188c47b831f180e35cc01190e30dee41dc460431f88a62a9a18dc6491fd23fb418d901314ed0c6e729808d1ae909ee7728e4b1ada3b8c818845304ca1d4c191407b803a25942ac8ee105aa3b84324807a813301c400e836d086e06047f2809904f6144424685d712f901ee4bc845300f637aa185c453111d0bce2e98b0f1fe235dc47b80b318ad0bae16885f90d420ccc14f82a3000a009c3118c1505bf3f2c3748715084621c423542d780322e44262801d213e129c43589350a8e412c82690af15da141a00cc06b00310b560828df0859721f476f428192ee3b22137ced504cf04146f24257820a37ba115cefb05f2394a104c45300f5077e0838e5483b319047674019886e00642628395156907460d68eae837719144bd8a8716bd066e320819a835b2b7418641a9820e3aaa0c4c0151a69061e25086fd180106160108d20830736c40bdc06d018904ee296845104ca3f7c357411b81be2b343a880b681ff10ac4804035885617ec01a40fd885609240a6404380260f6c012802110b60ef42d08b070b8e010a07ac42b0ba6282c3e68447132e1952078c24912910346124823e818f14bc32b40c38bf614aa018c6d10d561ce41018030817b01b401083c101a6067480d40438a3616fc07e4035974a212c10187a7006343cc5ef4021806200a457380310052008441d8267018a06141d5909f00da06ec0e74021804200c401485f315ca0c6c1d98b81006a030c0684035804200c401485f315ca0c6c4eb852903b226bc0218085170a00d41b5873b07ca031c04e800f088e02f445085cf054a080c07880f51db61fbc68d40f588121f8c82181bd01e903c667c8eb31e222e9478140218042010e018802906d6292c19e872d01e10086021803100522e14010806f08ba03fc08d84ff088a122433d813a804300d402181870b3a05ec0108c811db63e347cb8ae31f35008601a859d0042061c0188b85008605ec0c18eed19d6315477d8ef70856193480c8b96830700d42ce8021030e00c45c2804302f6060c0c482490856193c30884ad054a129c254829f06160a820c4cbff1a6a082452e418380622e1401a859d0042061c0bd81830271061e0218035030e08ac7904187806a3c842368031005217ec6ea8b9a808700c41b5825b008505ee1a1872d01ea16f2021c0350b3a00840188ef100863c84580813902f61cd40c1c1031c7a331c720864113d905ee0188b01006a0d0c1654021806a3b0c7a5802118e2082c705859d1eaa00c45c28d070d56040c3208e710e5a3d62010c0350b3a3d547618f4b00623bc40218d071e06008459f90dd1eb103c6018802906d6292c078833c806b00c4014836b006a292c19e803100520dac01a8a4b0e5a03c600d81d080c719143ae403582f600d401880290be62b9418d80f100c600c4014818315c905ee018802902f600d20c1c1db01a105963228f56806b03c40ed8063006a16d42df85c1170226bc4eb811b122203440c3403580c600c45c2859d01e200a41b580350956129c1ef84bb087201441dd84851aae05942b0818305a90596036905f162605941504035806200a426b84f109ee2e64028803500de13fc242848902770efc1e8833e806b018c0188b850b3a03c409d8183031200d40d486d117ae41ec46d8de88353191418f40358c722974322821d1a66098c01a41898306062462b8915183d06260c482c7064206a4124886f1f9e191431f8fb883132fbc618876d0519060e1a1872d027206b431f82eb02060bca09dc1db136a04ec1a182d70c8a1aac1ac413b9d7a37845008ec0823717040188029170a26bc26089d714e615ec001889681e304ec0788063030600c401485f315ca0c6c068c5c1006200a45c289af0982275c2bd88970006046c39b82a30ae609bc18380d1069a040208dc2f510fe046c15782d3069a0ce408080d08277018c0788031005217cc572831b0766030e5cd80c3059a062409d41a98c52320a0c1c031005205ee2f98ae517020c6a09dc5f300522e6c16482df009a09a45ef40f180c600c401480ab06d604ec078817b188e3a9475686a51bbe0f3c2e98b5f0f9a12b432684a70952109427b81831d5214ec27f418393da040c54c8cde82f703c4031822b08d903c609d81830e5a04e42c081830e5a04e409d8031005217ec2ba80f11736))))) (q (q (q (ReplayFast.packedGroup 6 0x786132844b080237c477d90a309d61f5447287531fda401c2158b6f19da0b5c09c417b84ca2d4422584011bc23b140f181031d8604e43508a7d05a2001415182f10d6615a408986d28263359c69c813115da1d1460341319aee35d43228cdc821324a4054c15302a21aca04dceb505d6273c0bd407b8076024c02b807b01360dbc40084010e5a04e405484010e5a04e4225810316a232d4256865281370dbc400809b021204c4200832c8263377c65a817b085614a4894410981360784752409b86de20041af809b06be1004196844b1be232d46f7842b153a11cc3f28de90eb21f742b5409b889610047628ec300c60bf203dc07b08021cb409c8103011a378203dc07b0136112c2008367011a040c09c822b1d62314c08482630792161459487a91dd610ac098823b19d108ae3b487450c82315a084ceb1058e3bda04dcec507523a9203dc401072e0d7c04d808d020604e4036807b022214a481284eb1de5026e1af844b08020e5c6f08ec51d86018c2758139204a01b403d8529022102363a28c1e8077024c19e808d1bca026c6b5845304ca040c09c803b189a04243968ea91dba2bb40f18eda8213099422984f5026204220f1c4eb050d00ee1328453079226a459b87d102421d1c01d82ab01be338a04dc137065a3b7462681d1004e0d7c76d864509d622b444d87d71dae0e9c19c408d867a024c04d822b011a188c2a9857109ae0e54528408d8136024c19e808d0456078c52882f302060d2c26b84eb0956129c72986a303a10d2e132845309ea0a1c7218aed1ca50bce5b68dcc845701c41e583d10aaa1cb425484ab095a135c1c28d77073619148ac86411aea0f0c1e38d731ade1adc55d80330839023604d833d01260d2c179808d0c46154c2b884d70456279c1cac86505e2246c151422b983e373469c83c908a609944328151166d0236002834b03c6023411589e708a609940818c33079204bc59b422b93ce114c132886509ea040c143822b0d42390a179c34b085e078c179808d13ce114c132810318660f244d48b370fb604bc3c788651c860bc4473408d983e373469c8453011a1fd44d4434b80e2155425484ab095a135c1a5838590ca0bc458d82a2869727cc603409b8126026c12dc36f04b5026e02b8093067a026c1a581d106bf009c350434b96ba0bce0f182f302060d2a179cdcd1bde0be423484a9095612b426b8394813701bc1b7809d0aaa12ac26b84a90a2a12b45ae806f072e0e141ca809b05e6233c1cd864122b20f243df835f18a50e6e40a861f20323fcc1ccc37d07461094223841c85e727cc62a409b8aaa12ac26b84a90a2a01bc1cb867505e641ac1c080f9083a026c21289650b86311a1cac9f3183d0e164f98c568703155425484ab0a2a141c2d08b8686bf15541e883cb00de1d2435b897f00a210742428032822312a42558111097603e21acc4d721a90d2e6198e5303770f240dd433f86320c1a19ec0571d7d0ce62b285f512d909be467842c81273b841378057127a0ce419e8aed020a377c1f58dcd0126190c3248ded115237c2049cddf04c6112c5b98de91772024a19ec105204e37ba19cc10506710bae1758eb486730ce46f28ddf007e37c4324800f0e661e4c69c4339820a37941b681071b9a0cce03890d28643041c19442978c92191c77d426f80ae09bc2008297064207942de432186660c84627433388960f244d48b290fa21f54212842b20323fb480384090a520ccc19c8ce4866714a408283af0a5e0ccc6f843398b66293442243339092261c84c426f84de283c083899e8647263c75d4297927a3aea137c26f00ae0c8c1998ebb189e35b422982ab052d0cce49e8105183e34e41e4845304ca0e7c15587d5196a1d4c33e43238ab20c8c75d8c4f1bce3b9c1e4833303a10c8e2ac810503a2378401386a1064508ee2f883a1120a1f541628fed053e0f8c151873705d20bc4180823b009a00540c0824304510cce01386a117923b92191cc1f1be244646f742ab84ca0f244d4804b0faa090c3a98b190ebd0a5e6278ce51ada0f2406f845304ca1ab20c7c00300022e9c7ec80da80f7009c53a40659aca0ea46bb405780ae01ec03287f10d1204e20bdc44b08121f947ea888912063f4207cc3490a0e16940b5406580ae1fc40e8805700f6019435082d1004e0a8c6b582f1151a2192032c07b00ae1cb476e8edb00ca404c6b54065804e05ea02bc0f900f6015c032818f038728242de418f88961d046b68265067a3aac6f382c70ff21e3c0ae84f50fb61fac41980c909b60e7c2028633016e02e423c85670752070a032c18f0e0e112c3a0839b0666019469c84f509361fe2032c4e50eca13d4032413b9fda401c09d418f8046112c81386a107360c8a02bc0f9089601ec1558c4f031e3aac13185851dbe17946f382c71dca17c414b87a10fca090420282f1084a0a8c4be82c500ad0b1e27582c70aa1063e2258de707363b8c19e85bd06723b9416886a10546009c178818f1ad90cf6225839b1dc600741b4899d1ada0cf459682d105463b9c1788641138d0cf66f38ee50673168c84442ab81f201ec155870708960e6c1998deb09ca1d942a8889303510cce6ef83991d610c8e6f783991ded0c860828c1e85d713d46bb42d780d204ea155c0f900f61c1c225839b003a0da44ce902704ae2cb416882a30352) (ReplayFast.packedGroup 6 0x41470a40ef804e1a8486090150b5203bc33b41c1867a001c0e081ff04be009c35081c284bf138c38386470da21e2c3b883a7004e430488d8849060a0b1416482a50d2206f4386820304da176c0fe826904032dc402641ff8ab207e608281071bb1070601386a10382070c0038647057a212408382a88387041471c41c1800e2c7c0a285d500de156431180270d420a1c13490c1051216a40fc80eb0372061e15e84710a3e1b8c210414580de15641348027051207f2068c647057d02f63188091893a127c8124079849234a2031c1bf0492347c32e8bf6808b3d040228c868073191c7ac4007804e00e40488007170a01e405e85bd0bf61a840e0856301a20be40e18063006a00c4320814480c7018c692414580c63d141878faa81a30a347d78d271e8e0c3c1b08030817b00e404880790b7a158c00385fb004e3b9c76a86a10382018c7724079817a001e01c8091028a16f40c38387004e1a842b18079148617745cd850505920b3438c800701a23d6a003c0271486005417c8535000e21d414d830703d70c644ba40d19f0a386c38784eb10f101e617c86a100f2342c29981eb1ed501e617c86a1038607fc03c80d083ff0cb469240798f4e40ac03c41c38d4234545e58668830f00e404881c3028b024401c8339004e0db45218145004e1a840c381030749061e392832a828b1a842e5872519a5024601c8707012202f601c80bc8123024401c87068123024401c802712ca00540078145030e041c32481ff0e4a33420ffc6490d421c942e98cdb222e2fc20c3c0270d4225940078107188a3a041b38ea2828b00ec4c24091807205140488186828b00e40a28706836304147114145804e00e41b6896500de288c00e800f16c6051408381b083d703441c18772836319243508c371cce333c738824909c6152473585f503132fac0ff41878bf60a720a2c03912ca00741914039804e1a8414781eb028a02440d88447030e0624100828d012217ec01386a101560a5c01a8cbf15d62bbc5fb8d250182051c30286450c3e282c3a5825f040607fc3d6842708520b1401c8564852f34545e58494851b349c01a8f8684033b9c7728ce51daa191430541898312061e01386a103d60a3c0a281b1088e02440c38201051a041414b8e23006a331a14bc297117e32f214bc5fb17a10a3608282239c4a00d46644201830e0a3c01386a1052e0b540828de5196a37bc215852f0e1e0b6436d912b1bd9061e013806d018a061c08288bf1c01061e013806d018a2d6a0a2c28f004e1a840c38201051a05147b68f6b00fa342a0a2c0270d420a3c0f582ab05ae088c39286450c820d14645847105ca0bc4143814504163e82111cbf70446349216bc6a1197e0e9439242ab804e38bc6468d271f5e0f2412484eb074215243ed8fa30bea218a146c187067108060c38189851e009c03680c50d423aec7a38d0100fa3d120c3c0270d420a3c19e81870312080416b81050e4a32ea100c28f004e1a8410081050c921c945a68cbc8403041471283a520de33220f5c06d004e02742ee90551736227481c4189830e009c03680c512d2009c03680c50d422d6c0828e0107a6382a0c3c33d051e009c350806d018a0db404e81870bea08040c4810505d50626036836d013a0a3c01386a103120414324872503d6444419f418980da0db404e828f004e1a840c4847105e204141d286691991080610082d719fa3cd479b8dff09ce0a32100c2010c92041470584e3055508066398f59223a3d320c3c02700da0db404e828f0d420d2c0c3826905ca0d04100849506fd080624a810503d72fbc66381eb198906260828c311c8207ac71f418786962594013806d06da027414786a1028607f41008203058a061c1af818919763444273862886bf0624082833f867e331a0c4c6490d55061e01380ab030e0b5c24a8d12830f0d7c0c4818706cf0f24442435f91721e147f981051862433c720434b80da0a3c01380c5069609745ad835f136d0b9623882e521650d7e3248b788697009c03680c516b625a40138201058a009c350806d018a0414705833f89c618a2147c06d004e1bf400a81810bba2b7c5cd889d05920134134828f04510cf601d8976867300ec7644335833a156a031c53505f21c3c0318be7088e18ac12e83fb154618545ef4091812202f2074c1051c31001e400806701d2003443a809f000e0cfa196c44b00c50a76083808483ff08040ff825d04060a72179c7770c3d0bae70983a51976308c10586aa85cb0b241d642d78c8e19247be42c79f4219147d142ab99720a34706429586c20d143208fae850f17d44b3423b896e186a115c5e909920e320f0c02b0bf60f64452892b12a62c1c2d082e515a1031e13280c6836300ac2fd86070362406a05ec02b0d4217ec7f3881708ba01bc1fd8b9b0a2e21fc28183350f6616642ca841c812300ac350806d06d6440c2fd881708ba0fec05e8517009e140c2a7819d036202440b5417b8046438a098c3db07f604c4207891c82630dac3e9409b90f62032049c64100c902363228768808b0f24022407b800a1a82032c3c914b1015e2d189a88077024c01d805708020a5202bc07b0076024c02b8b51011a026c032882913e2131c758408d889604c4132817b03c22bb416882a305e221942b4812f011907860bd81e1038a0d9c77b86410ed1)) (q (ReplayFast.packedGroup 6 0x99c706421f80c6004c0ef81051c021b8470541df8026077c7a041e39e8e191458784eb1c05077e009813503be0b44009835113420a8c0f682f1138d077e009806306a200e408281df1c1500e63248038835f3e1431f8f828163349431f8d228027018c0d781e31b622bb40118369072e004c13b8e291f0211341cb8505020616f433c90db04aa087c4d840138046004c51380b0843f13ac7d341f5991a1904644408b889a0c14275808b13263fc431f86f314de348a0f1c1af00c6087c0fa81e284830a8c178824085db190442342eb8c8207ca0f1c1e31b6107d66d88e2903ea0b8e59680e082a71acc0a9856883eb0e5c13b83970a0a114c08182651f4e022c2de84eb0faa446c4f4875303ea02dc42e82ea843f06bc6d88063035e087c0f1ce2903c60b7e16882d985460bc4229826504832194097856883c7114c1328fa903c63e9a0f9c26508a61b440f98b0e843f1564058c0b11d1106be0d78063143a2bb416c8241043e174c7f8810506560c7a120c2df0c8e090216fc0230da21e2c08385bd1092217415281bf020a080210fc647043d0b660098023144e07e20f0c6490c8e372a0e0c559137906be03181af03820b640f087fd05be18920f0c2df020a35046a28c0303c2353216fcb2d13790b660e082d1053a041416c86490122389216cc2650d010a7659687068383274c2fc81c10bca2efc168829c83830b441cb81c1053b041413286810c9238ea0e0c2d10bf20da43118c15223e001414f82df054506be03181af0382090405e8daa848306c42268338838309cc120864703821b442e987070f163fc442482a505b206f2146c2650fb202dc05c86331056165c197828b906a06620d7c1af0385087e3248fc0835f018c14581af020a17942fa8bbf09c622141e18d4d0bbe087c4be41af80c604140d7428b80c609ce32381de8483191c2f285d3205622141e1810512fa109454e8d40843f1a9c0194211820a300a0f0c649159507060e0911d18360f4c60741c1864636920d7c88518060f346a2406380c62872021c02b0bf6010c1ed885b21420bb209ac1051a7903be15182f104ce0a2a031c0631ed2018c12f40bba042383a042c107032d018e01586a1010a018c05d80ef1e8e3ce43098f4481df03bc32381051c1a23ac70040bb805602ec09a8f851f5e38b413281030b7a23ac110885d0e722dac6924135817604d470d83a511d638ba09ac0bb005604d43098fa8826b2f2c0788103026a345205dc105017504d642e85bc81df3cec8108f58817738ec8108e1e810b018c0428f4100c60704042c02b2142420404290db1f4e25243228fa8810b00ac8509081020a2e34100894880c702ec031808501dd04c6034813a810b021484081e080c702ec03180ef83823d02031c063010b097c7b4406381de17a485281311c5217ec0158103010a212442e82a500c504c62fd90810056041408380851092217415282010fc2191c71c40ef8bf6420401580ef1c52040c042884910ba0a940218063a1b60a3403140ef820a03bc083808510ba1c9466140ef8c86191c71e40bb8c46156405d88a5145217d41b68623114a25840158ab712660b8c09a8677043e2f7c563837707c20dcc1a88f4521b627944a440bb867e03bc1ac8623182a02ec0d785fb11a23dc414e8f6681df0cfc31180ef1e5e17bc49f40ef81de188c2ac85fb00560de449f8ab7126604c4860827304220bc415b820317be09741208fed13fe3fa43218440868b25a4796433f868a0cfc1acc559143e0d462ac8a66868b188c1a285ef127e3cc21a2c34501df1564077834b8ab2041c89643458c4615642fd802b06f224fc55b893302624304139821105e20adc101820b17be09747f7858f0206309c3218c2c867f156428e413b8ea604ea0abc63502ad0cce1b68332867b092468b433981221182195c44d08c10c8e6df83d31b5d0c7e18f8e22861f271c48786c305e222bc68042eb9a42037c643415184ca114c43283a302a2429a172c45313510b6616b820b1b4a36f48448d4485af303c601908918310b56256889680b70054269895f0506016c58142c19ef6160c79b42bf898e225a155c16b0d2611d2154c52507f90a763238948852f01c459c428da1761e1a0c2c5f503090a262288d9884db0b041a842018492330a0dcc4ab06b212a20c2c36f12c1060e1e48a8106b22762022c027148500c63058cb4800f009c3508183000e01142fd85c506d6009c01881b91f023d0401a8a43030906e67708031808a2e1402281b92006009c0c181c1006a34b432380308383041470341b9800e01142fd85c520062e140e04183808a06e400385fb0b8a009c0558e2903060382018c03116f507060d886470e4a345a0dcc007008a17ec2e2836b003a267414e41458d4238b2022c1c1008a3da2077c72b1ced011601386a103823e9c0e08339040209b402280ef028a06e431f8fa48373001c0c3c8a901c1051627585d31fe23d044fd8f9c81df03bc31f8fa50372001a077cb210e4a3482022c201051a011431f80071f4a01bc2ac8623004e1a848608b1f04d2051414485a90baa40540758186808b01bc0038623004e1b443c580ef08b20a9402281bf21c6436a077c06f0ab2188c0138269051203bc022428d803a2592136c1c11c5108060138007218217d41438b9b059208020e0c1c104bf) (q (ReplayFast.packedGroup 6 0x2ee0108f74810302b4031801301e2018c0568013010210040818139038a008407e8d13025201a400a818102760afc7f4863f1ef50206031801301760204090807b05a20a8c178835d0d6504c60108e18824300846ff40f18042071470c40bb80c6100400980ad0102040c09c80bb01e2008479a80fb94fa0b4410982a30df203ba078c063002603ec01085830bc63de205dc0211e6e03ec7be4081815a018c00980810042071479b40818042071484f8081058102b6009802100c61ca470a40a98152114413284b10ad214a417884a905421bc433288e2810318fc57840638026018c056407b8042385a031c07b00c6004c010808101e23d8c7b28a7d0d4217e41688aed07c60a941098001054631d435382f110423d7435b80bb02061abc32081390f3e03bc40e816105aa196a078c08100260084078855500e23dd4077c0ef0951020603d8063002600840408bab1eca1914387861f102a1d643d6904304ca271c4a481470d0218bc17882f70612112416282a10d1a0a9413c81bc810319d41b880210102030e2aa8071070212ac2548515030203e2040c1031cf501ee0318013024204c4061842f00f60202098c121004219d470780818042154c18883570c4615c4256863d19762f3412484250101048639680e1085e01ec1b880210aa60c441ab86230ae21bb431e906b0a2a15fc074c5b9159d018e0318013015b008470a40638026008403180ad01d23cac7b180fb94fa17e416883e3098a2dd43978411094d03a600980e901e3040c05e40e98aaa01c425480e901df29f4467811308e903a62aa84a90042131479a40bd804239ea056c01300c602b4058c0211ebd02b601080ad17223cc2056c0210206399c74080190c8a03c466840638e5a018c0568a7d042610bc28740ad80423cd420f8f6280c71cb433a850f0042107c5164013815a004c6d840358c822b2a009c0bd016200d405680fb0026018c70d8e2f01d216f453e8aed0426309c09d87d505c903a629a86c30c8226847154063815a02c40318e2c817b02c40318035015a03ec70d844d1c5a0b4459685bd04ca0a8c1788152816303ec05680350162018c05e82df1f5e0bac13281f31f56088439c912b0d5d02f616f8f848163018c05680fb020616f45968fa6811703cc3af406380c602b47144063806a0784056803501f6428c3ea87530fa2410c08185bd072e19d428284eb04ee212418282a5037e018c2268a35046e02e40c684710115018e5878471035d00d605680fb00c605b405e80351ed638447ad82d1051209dc57683e30546237c17882650ad2048409688e0806b00ac35080ad00c638b40158063015a03ec00986a1016200ac1b58103006a077c2de40bd815a018c07d80bd1ed60b8c70840bd80c602b40a28013015a018c07d802b016200d408185bd165a3494015874e816300ac3508f8480c703ec05680b100c6386c30980ad1c5d018e05880ad00c602f43098f6c817b00ac1b58063016202b407d8013006a040c2de86130dfa349a031c0b1015a03ec7ad80631f0d02c60568e2901f602b405e8f690cea02b407d80130bf600ac5cd8035058a03a408185bd060a11c4015836b0dfa02c2074c01301f6040c2de8849054a114413286d11292282c7f481f10f16091c213879d017206f444781a7025e064c13c8858817b3d6c015836b0cea061c0d787250206345437e85bc815b02b405e80e8815b02b407d89b281d302b40828d3f0056004c07d80ad020a350401a836b020e16f437e8c9a815b03a405e80e9038202b407d81b081d303ec098810501d20b44350802b01de3862098c0fb053a03a605681c2818703a470740bb9f2e42047b040ad84e603ec0568105020e16f405d80fb0026030c323802b0c26088c0988fe8818703ec712806384ca018a056c64701f6004c0828707060a030c70780ad174622bc65d40c3802603ec3238e1f0056030c1b586fd198503a601586a11c4502ee05d80e881f704d407d8db08313190471541458056051209ac0fb1c5203ec0098135031207fc10f845304ca07cc0f18295066611c464582f105ca1fd4357421f83e6040c26a89a11d1907fe2ac845304ca040c74681e385a209020c4c1890996078627581f310ca44ac1b0418989d607cc08188650c7e0bc42388e8a826b03ec09a81891ed200ac3508fa683bf1bf469241899ed209947d48063805617ec3228063031105b62fd85f91ed504d607d855902063a2207dc01301f604d40ef816d0bf20b441f182d10d4e0a7c1528aed0a3204143538c031a92208435b8d4482db03ec009813503be04146a581e10c3e3fcc27188ad0dba05b46018ac31a89077e0ef81c185a20a8c17881c083bf114c0e08105020e2b141d2826508a6174c58782f30192137c05b80b910560c94145413581f6156409a82d105460bc44de81c190ca12744e3413581f607042ac8105020e09cc6ed40fb81f61a84015896b05a20a8c17886a1005604d40828e1904ca19247f741358d4200ac1a540fb81f625ac0e081e1020a00ac2fd86d110c6052464d40fb84be041471c802b0bf607fc0828b9b058a099407d8e3b00c7135c55f81468027018c00981351b1a077c0f182d105b2380a0f1cf4503c63d147018f39020616f4182884908e20a944f2830e826b004c09a821f03be004c1688a67165a0a8c1788413020a) (ReplayFast.packedGroup 6 0x46a04cc0c90c1202640fc80fb821e3ea458b8fa481df03ec0d6806300b603bc86d895104fe04a67cf86411f4503be02d8063035a04a407880ef0e821c1a094c0fb035a018c02d80f1003a0da403c80290df501e603c8a8f0d5632aa03cc90d10a601e207dc01d1fba016c03181ad01f604867d48db11f3a3e943208852823736cc3208db681fb009437e870681f700747ee81ad00c6016c07ac0ef01e3190c3248fbe81df274c42980e3820a38c204bc79314c1018e2f283d912be038c0da834f0366018c0b4809716d218ea074c6250ff9038e2f980e28087007402140e18a5e101a06fc02922060c82068c6410c923b8a064c01d1fcd018e00e888d09a206d41a7806280bf087402f401980420062063c0210c79030e01f813280bb06d402e40b9804241aa05ac341052902b600a8b0280633aac003c00700010016002803112f20016002827a80b71474177836b00b61bf2046c01500d206041a38b3900f70b844ba4063871605a202cc8d312a1010e2a1862d00a100ae081802a8027233c23a40058042000401d82711d4e09940028ed300263b4401d802100023a9c01f8ec708a209dc24888070e5a00ac0cf87af1c8d004e01d8021000a3b4c01f8ec70e5a1a1c4d2815d1c8e3b3c06481550fbd0016010879714aa3b3a000c043000a4204000803b1bc6041400940438002008401d8ecc806335b4010803b1ad100ae6f380211bc5004e8408ec8800b0004509800100760a040158023002600041b580050cf200c475d8ce5052e3b5421590db029900c61b580230cf2000414b82570bf6191c0828de11bca03d465a402b800200ec140801300020dac0158005008600c475d8c4f1daa1bf4228805919c900c6021800500560dac00980010dfa00c47618edb18aa33ac228805984ca046a018c001002600140218031020a37940638df080630dac01586fd060a11c406881051bc23794228803080870014015836b0002132c8018ee5189e3b9c6f386fd19ca037c13290ab154204b40f880b48027000401d801300860a02009c00100760a04002800100562174009826505de400c7728ce51dc6313c76a80df206211445e74013805605fc002c00121e20794000c01300b20b4415186a1000229f41098aed00f6001407784a302c2225a002c05905a20a8c53e82a515da17e412c800500c6232c17490ad1316080c183834d046a1adc0de9043131235345cb8d4880c7004c02c8a7d04262bb40028021085e04e40818d411a7e300c3f8844b0dbe34f202cc01300c61cb402c80050172030c056808d1a821dec3a280e11935023604680ac8173004c002805900c61cb406180e9011a02e46d5877b0e8a32bc0948c18817313ac07880b90c8a126465887450252306a078c5d3102a1b44032894b1fe2410c39c82d710ee04a4652408d9b1636540468d96818700840614063800a351c00980630a1d02e66d586451b59018e002805900c6004c010899b01723fa440a8fed2086040c43b8d53193a01940bd8c0480c7018c00940e18252300a056c0211a7d016602c80051a8d016600280ad00260384074880d00b2198c3b48da681d3004c00280211b3903860098137015b00140098021083e00645c89077015a004c002841f172202e60bb8645140d02b67f488151fda410c43b8c9d032232c2040c22f1905017e7cb86411f35016601087490abe23bc4dd854b0a0e171c3cd84430455001600980050e5a020402c80e10286017c05684d7095614a413280b90d661da457b86d50d06390205cce2320263892056c26508a61f6443290b505e21f5415087531fda1e7415280b701721bfc319847b050a165c197819904920a343be86bb1241017e01080ac800b016400980e10026020402c80050b7a017c22980e901f6135c25384ab095a14a456a87430b120f1428583ff01fa388c1658e2481d32034098405f800a16f4009808100bd02a631f8a4080bf430438e80a91c3d0016009808100b20484097813508a6054426b84a7095612b43a183c3078e0f240748003000a01ac20c805f05960be471989c7030a1e8a02fce3518620614542822511aa017a074c45302a2135c25384ad0e860f241b780e9059603c2097c12f026b376c8098ddc825f054426b812f026338341658e0a825f008400c89bb04021bfc7f687b51fd1048686085530c4605e42b840fd89221da480e876d08522d045a184ec81f742d47f983ff0f6a187a078d0d3185d03a68698c3081030164009808101c30b4403d82a309ae14da040c05901020384074801309ae12ac29480590e5a23b407840e9828603a2078c4eb01e204bc25840f19f360bac7cb40e988a6099485a87d910ca1f5417887531fda1e7415080b9016e1bfc31982a50326091c12480e905f61b5458740e988f60a143dd87b90b1a21cc07386bb0c6d0386070808180b2004c01080ad0102135c2758571020607cc751864111da3a7a040c08108a6099485a8865020607cc3ea82f10f3a18cc36a8ea308e244d2056c0710aaa12ac31e84d70d6a14dc0b84081a182154c31185fc80f70b444df82a280c700842a9831106ae188c2b8841f0c7a41ac28a85b501d10166009808101e202b40988063080211441328059027203ec03d40f18102018c2008013020604e401080bb14fa1a841688aed0426000415180ef123205848118349112d)))) (q (q (ReplayFast.packedGroup 6 0xc32065c0cf06de00d409480cb10020d0c064834302422c1467e40cb82520d0c08e83430192098c48481168193042c0658164815f02bc7bd86451ef102ce05980c8819f033c08c806f021f0dbc26382bd073a049c04e8b26819f046412d80ce81df0dbc04e40cf823200d402a80ef021e015401f80cd0ec631bc639819b186d033681d836f148601bc2aa80a5113a06042558845119e01340b584f301d60334067842d02b103be08c80350252015401f80ef0d720814636412980aa043a08cc05502320d0c01a82b082330ffc08c4121915633fc1d48d08823300d41b78055021e046440082fd0e7a0a943f78d050336342208cc03500aa043c08c811d98ca03d452e41198ec6045e63383a918e5043e01d8eb681df01545fa80ef14ba338207dc7630206037a07acf330c823cda077cd050c823422076c555097209ba074c2bb054205cc2f5851f128e1c242df8b7681c7190c6e440cb8c96032a070c04d01e6435a052c2cf0149005e00b85e703ae0ab40ea40df9862190461640cb8c7e042a064cc970c8a3252059c63f0c823262057c63f0c823df2052c3010545000e001842e814715540dc409b80d610cc051407980f2045a042c2b9053e0a84198801b030222741a3904d1d0a25d203ccfcd12e901663ca8fd080ab0ae439e404988560f1c3ab89cf205d010e3e6902b085627ac8004035806a0d0c021872f0bda06b2021c03516760a6401a8343167600fc0028369003a012402180df1d92190c02d8ece808700d41a18b3b007e00141b4801d008600a48818329020e0a62021c043006a0d0c59d80491d9200d41a18ecb007e1b4483d83210686001488d8741058a20246254043806a0d0c59d8005009200742f285011d9200d41a18005007e010c02c4049806a0d0c59d803a80870c8400e8741030215140248543107e02b486f804305510126033843b01d900d601a9113006a131400e83690952129c2cc80e300920154400823110c2225a02ac049006a1cbc07185e5098a12a400e80550136227444b816102b60a8c15082c5054a12a429f84a70b3214a40ed81d109ae008480b8079010a0f0c065906301ae097448288d3110502161c78175084a122423e8407176e035a03ccba918f501560ed805503a101ce0ec8ed280ab007401a84c501c61cbc25480491602073c1c784a70b3215842bd811f054a0f0c2c185e50272135c01080c900aa038405782f90206386202ac3a10fa21f548218fed01dd012607180350e5e179426284a709521664010801d009201cc3cd836300aa0ff42e0848d0ac240fc7ff4055806a131425484a701c6012402a80738b32131400e838f219a221c86180ad0ac10156024803501c6131425384a90b32008400e836307da14fc2bd8aa902320ad402a80a50486094c1a6830705460b1485f8da70fe23672024c0e3006a131425384d70e5e179425485290b0600840ed804900e6001403c805f0cc61d540424073898a129c27980728093038c01a84c5094e1cbc2f284a90b3214a42c1801d009214fc1f6838f084a001407480b3080e1f8c3f590430e7203be43b805281670014059833d040e31246d340e99fd220543688fed200e410c3c7840710ee3292024c4c5094e12a42cc880d0ac2170402440e3806a006401a8b9110d6131425384a90b32007449a80e92096244421a80e321620e3a064c923019103a61a9893503160b9c08f4073898a008400e802d038e0314039815f09510126262801d094e427c27984f910d201441c7853f0af601cc08c80490189038e1f48431071d038668986411a1d032640a8ab11edd02ce7c586411f1d026608180b2812f026404b40b3831238ba04cc6490c863e6202eca95040a026201acb3b00ba00d40d6805b019202cc09080b301e903260d6805d00b603ec0d6805d00b603c4368907b019229a464740c980b603c452e405d806a06b41f7805d1f523e943208a5d190e02cc0e480e081332c145fb405d87de03c402e80b3039204146a38201121901761f780f1020a2974615403580b600d402e81ad06d202647ce8fa51f52081c32086ab10a634844008db08133016c0d6805d006a03c41b480e30e4a214c50e88010e82041c66b405b89a60bbc15e82830a3900d608e805d00b606b404c8f9d190e3da47d28f81006a3ea204cc11d01e2097c04c8f89149e31f204cc0f1020a30ac5658e3080bb0fbc064820f084a01743a08197020e3e047d48ad31f49018e69186411a4d0176064805d00b606b404c806301c3436c4868db080c7083c21286d100c61ce46d3833d11f902164698d9d213a0212064c05d035a03247d48fa5190e34843209060819303c408280bf985620548218201129d0216469894f18f1017602d81ad06d201744008085013303a405a40858bca00740428f811f523e947b482ed1b610216107842516ca018e2e9902b01c23e54505405d803a017404286eb00c5025e7c386411f05018e2f286d10ba61ce48158f811c52018c0d54085810a046c11681f4810b17947c08db1108e3da202ec05d01e22d942e9902b0da21ce42f2808500c720ec033818100c60bc411f82430b661d7c21280bf1122101a031c01d108a29bc40f833480bb03c404b405b80b6076c07780c900c606b404c810f036a009448e8aab167201742078543027a043440587b6821f01e40788129076a) (q (ReplayFast.packedGroup 6 0xd0c01f8249042e08f41b282070e7236dc03b8daf21561c846da404f802600a4015802104c60d0c01f8249042e0d94464403f80c62954653402980262e14009802b007200a4186834300b100a6009802b007200fc1868013005200ac010805f08ba1cec035824900ba0ef40378733009e035412e8313042d01ae01080551a3e098c86d877480bf004c014802b00420dac02a805f04921bcc02e88f91c36040c57d85bc80bf32fc0818afb19a501761a180210bee17cc13f82c6807f0d0c01f8105017e016608284970c92332437980f10f9a0df4712837b084a11747f383c321cd00fe010805d0042321c1a18021040a1ae43428062807300ac009836b007200fc01a8059004a19e402f806b0292041c02a81971aa6214c735406b80262e1401f405f80b200941b58679006a0d0c3248b3d1ce5016601a812d170a041408581db1af6414a01fc02b007200d40944039802600ac1a1802106d600fc01280590cf2017c01a8f471cd23cfc17c82630e760f947f7844703da00e40ab880e80bf00941b580590cf20d0c01080351e8e39a451f8fd30f4101661a18021006a34041318b05049207b401c821704fe080c79f83e5047100fe009802b004200fc131803518d20fcc6c640479b5e3dfc1108fa2807f004c015802106d600a401a8c69040a1ae45218d00805700ac186868b0c860154104402b8026098c17f8055004200ac06890b3155e11c2015c05500420a62009c30d002600ac01f8343024100fe02a82808057004c01583ff06863ddc3208f728057004c02a8005005600fc033810e807f004c007802b80aa1244039872d0056030a016c06b03021554155401381ea04cc07a805500be00fc0488013005a011c859847106620c1c1aa835306320c5c02c807100d6052400a826d153e029a038c07f00b342cc16282bd06da01bc04e8059002a25d2023c02d0026015401f84d5020e0262016c01300aa00fc0ed8071005a295485982bd08e20c0403d807f029200540c0834705060b8446c84cd05a625d40238081047210942b78dbf0c9236ba03fca5500aa00fc03f8649115632c203fc8ab194d01ee85982c5057a01c41b6809d00b200540c0807b068d016602c8055007e01fc3e68ff100aa08144568a25166a124c86d407f8f862fdc3248c00805b2274038801300aa00fc1b680b5207600b40c08adf009a01fc03b826113860a941f88b7d0262090c045407f802a027411480eb0262090c05084250ed500b60098055007e0384016807782361924071402d80aa00fc1b6809d026208142a08ff10f9a22b4512849321b64252009c055007e020c009802d216611c45198076805b020c009807f00aa00fc016815d014900b6041801300aa00fc01687b5020604aa016c7cd0106004c03f8015029201ac02a803f03b600b405289c3054a2df4121809b107212b40898388802701fc0358055007e06042aa8097011e004c0ae866280ff01ac02a803f06da027408780b3019601fc06f40cb8d36037a059c06b021e0db404e80cd0aaa02cc1e481b88107032c04180e5001f42cc08f812711da003c17a40e580aa00fc05280e180aa00fc4e182a516fa092408b40a5814a040c6a486411a99037e06f810318821904622408380aa00fc2aa809701ca020a065c055007e0db4037809d021e032c07086f301f615041028bf081c301bc087836d013a015401f869b01be040c4558bf08197015401f80970de6045a047cbd900aa00fc2aa809703721e540ae83c3011e370c3228a711a99023e2aa80ed011e2aec6dc40a59622358a04bc7cd1fe201c42aa84ab0952135c256839881071e243d3815d10ee032a02fc09101ea020c02f4081830200542d980a101e6046202fc133026e1a2c00a8343012e017c1b7903b025e0204400813513860a9415a810316fa3a0c12180a503020382040c343025e025c00a8081040a0f240818e83030225d40fb8896826f1a2c09b411f88e20af403b84c701ca161c08f41378686025c097813704921ae4102810301023a0c5808365026904de68e86411a3104d66d486411b5904be71086411c49020e04880f50d16020c09940f188560502065ccad0c8232c2041c34301e20d0c04186eb068620a4065408386861bac1a18783207601541b7877b022e13bc00a8801020604bc09c8181112e020c4ba41338c3e3f547e8881520860772098c1f50c92190c64b412f9922190464940cb9b8a190406540f580aa00ea048c091006a04bc6c8879300aa00141a18a5501e904be04880351b221e4c0488035025e364201cc0391e8a19147a3412f84c2015400283430f1e20cc0978f530c821914229905d1e9e3d443868274825f015400283b51e9104867b486491eed045e69786411a55032e7c888291b81024606580350122045a08ec5f10635024604883448233094c18e8374812302447a0836d0252200408c8649024104661a18f528123046420981190262024408e834305e204ba098c13105e20a8c16281050f8632e2098c343025f04148438e0c823b0a8c162811d024104b61a18b6082530d0c5b081050e4a32e2090ca5d02dd047630f873f1fe63f5410181e71fd609741e181ca82333ce41a183a91e8d045e02a803501963aec02a893c81a303440d48ee681970ffc065410b840a3082067ced10c8a3b4a065c0cf019600d402a803f0192) (ReplayFast.packedGroup 6 0x280c2d840d396420002022c36f0089003e03a800e81a30a7c15282a6819b0ad402640cb8d6a0e4c06340718d420b4453e80710051031610182b6818716e44ea40bf8b7a0d5c66640b3844e036a056c26904d60132053cf0d16ba3c8a052c02714950236009808d013d028608180131bf1027e009877b19e9027606b809b8d6a068204cc919066e2f6c2554091800a32da047c00517c902360068c5e810b290478640818122411a03fc58308dd01e60f7802880d3003403c406388e242cc161800706de00a40078a430001014630685d28083001c6ef4029804e000200acd83098a427c25384d70a521d52005c5db117a009c2f6801f21822e6c5318b210d1e018a004c66101a5001604c8005001200a42aa802d095100260098f0c800b00240028347030201a414f889d15be0b840264009800a0a0c1a38521080206040348015001229e426282a1053e002c17890bd02d614a404f40098802001414180810afa21240348041018a288c0058009176a156a020c005053e02041ad8283068e14840c08015217a435c4ba8243001a004c04c8d830802001415082f1053e02342128091205900160c08069055e0ad456f804d01020d34212800501420434200818100d2005402085bf0b8e16dc292852700fe06945c28229087e437c2ea805080ff16dc2df910d2195014600980850132001415e8f1f011e01442948f150c864102028c2bd054a21144c38b7f0536232c05a4041814204340c080150136026400982af057a02840868005080201044c38069030205ac422829b00a201a40c0816b108a00540e3847500fe058c5da4051884a10040c08069002a217421e843b11b201440e390df0f82067459c83271b061b3c0488a0a8083100400280a1030201a400a8529013a167c53782f1014a21740538041013d029e050810d030200540e340a588020284002809d0b7215dc21f409d8aee01442ad843b013a446a002c0a1021a0ad415782a5010a0604034801509522b7c294804d112e0204006800481430ad41578069030200a456f804d0102109400a80ad09821314256809900260a942008085087e03dc86b82431d5e44f47804029802602640148f14813b04340c080150536211453785770b3e10fc45b85c7013700340e34081830201a400a80a1052216ca005c29f068e0b8414185210542021403490af00fe00340b18081176a22da002c00b000a1094121890b080d0266042828f000100b625d818100d200842aa802d0956033407c409785ba0002005c0690ebe010400540878de61dec04b8f0c8057444c0108f0711e637d47858efd00560f1c205870b020606e47878e830aae1904789402b98b60ffc7878df500ca0dc4320802b010d003603f88008017003403f800a801300247fe409188a61144783408f80763a9a03fc013011e0dbc03f8f14811f0dbc014807f8bb21774232800680e30acc15d80711f9601fc151407b8572018657c8061053e174450182cd049d00de01b800080c71884398804c80230044031808f000201c610d807080c7018c008808f00f31ac40004063811e0044010800115f202442fa821b0bce00d611d802308ce1e6c24583f70526052a011c91f13be1b02008c0231b0600d4008402380022cec008c0131b06000442780990026360c048807b058a0b440088d8f1a7a053c6ca40118026360c03182d1058a02640088dbf1a8a22c46de401186de004c6c180210122018c16886630c3e3fcc04c806500f20004008880300460b344fd84d709562a2c0b387988133004c6c1809100f6018c0108da31b36026416282d1168e368204cc84f00010246031808b011f004c6c1408b8002074c2f582bb0b9a0a8456b89470cdd020e0b982bb118e074c16880e880f7020c4e08db3222601ec6cf802113f901ee4fe807b010700040098d8480f735240318dc91b26020c6dd83c71792371c02a8d8500f629f2041c0551b0a086c06c407b91ce00041598d9315f20a6c30181fb182e091403d8fcb00ff073419b8215131501ee6e388851b66018c331806480f3300c60c8c0d1662304a03bc2f105420a8c15282c50cb21b345a2406380c601ce000872d00d501c657c86a105a229f44c585ad054607340fd8fca80d7298c57c90c100362ccc15c805f1d0a280a031cd8300aa1642030c2191f91017e57c824d0036213c15c86e700f1016602c8f1680bb2b647034059820a37f2027c06d01a9011e1a180f4807f04146fe81070ab2373a01cc553004212ac18885150a0e16d4030402b9dfa060c7894029820a37e2012cc5f01de360a009c02b0072004c0148025007e1e4c023803f009e29743048210809f00fc0828b051935011e01f879306d6015402380fd007e041452e8c02808f00fc02780470da241ec1a180591962329441b8a691951016608280ff1a81013e01f8a5c808f303c07f8bec807f0d0c3248643008e00fc130836513860924152810507e2332452a8609192d011e3248343007e05748158105093e14b4712403f8c920d0c4b84025861a00a40158013007e009401082630686182402c8021009d009601f80290056004c010834306d6015402e80250cf216f4131805f076a1e3c02381030e76111c1288e1a80bf00844c1405d80420d0c131804f00b3270c52a82a507e204c2027c2630cce304201fc0290056004c027802104c6))) (q (ReplayFast.packedGroup 6 0x4151800b00123c8c01086410c8a3c7c08e8f208043000415182f1138e00840058b751e0100866c1801500ca000415182f10016317c00680952285002600082a305e200545ae85710022135c432400180260054004803b000200640108f011bf213642aa8087095200b467a4021803200040098f010002004c7868021002a1d1462f40218026000400c8f0100023c340178015001200ec010808d013e0044138808104ee001413284770346042200ccb7500150026479800a800700545f2817d18bd0006031800b00e200d415080cb05e20b34164802700020a1c02688c708b200a4010836f004600cc0128003044a07a401b80390b16118c037803c8007175c0058001050e00a4038836f000600642e085b9018e158452180088007002c2fa802903fa0974000801500e200ac09185bd000603247f74035859a0b240058071004e000414380cc806701c416480230016009c000828700520b342fa80210bca0224019402b80d2014a012c0710592008c005802700020a1c01482cd0bea00ac1128034802b010c00580250029010e00a8071001600542fa80210592009c0008287008601a42b5822511a6097403180230056175c33b823d015e3f82021c01500c6002c00a82c9004e00041438029059a17d4010802300861794019c8a5107600ac0f480330202011404d85a9007201bc80f80b8808b2e4439686248067002c2f285b907ce031c019861707222604247804f031d010e00a82c900460b34005802700020a1c02680290bea0dbc01a85d70cee010c00c85c10b72031c521889d01361584004c06f08ae002458540198016008431d801906ed010e00580150592009c00082870bea0b3401480350bae19dc02681e9006e2274010836f002a0004014809b0072162c05c8463082a00f652180b28073035c06d8067209100de2e085b9018e22742b0809b08ae41a201ac023009a002c01581e9006a314430b8481091e227404e403580421e6c1fb847f091a16e4597402b8c3a08ea013c00b0bea00842f386b10436074c01a40258bea0a8c14f801d812e0ab40fd40198f360fda00ac02100263c22005c0151676004c010800b002a160c7b98f091d9a01c40698f75027e343200ac0150032007401b8000803b005402280198042005400c800b00223dbc00e872d0a9a39ea00ec02100e23dd47bb808b0c8a3dcc40a89c7103a01da00cc00b00423cc400c80150016008400e8025004e2d747bb4027801602c2012c0211eee1dec010872d00d63b3200ec0211a190066010801500e2002c1b78019003a2674036801f0a5214fc01284ad094e030c83c80271a1a1b1c0108f5f00421dec4f680cf210602ba013c0211e61009600580211e62002c0108d0d0016008419d8f5e803f0084088401d802a01c4005801d0016008405e85351ebd0066038802100de0e045c180190a52007601080bb0e020be473d401980e2031a00ac01300160084784400b8032002c03980148033005400580010056444c038801104ca114c08a400b802a0064005807106de00744ce89651019002e00a80191642009c038807f21821c74005803b003e17542eb90c90c1e1d8416482f1015a03140fe401f8e5e0062005d0c100fe01c457c801f0bda298c00581d7009a08545188626803300540138019002a01c401286c70906009c0158021007600e4006806705b63d447a48c6d0c8a42ac387820b0f4a0f343a680d1007a25bc22380dd0466035201cc0711ea201f4681402580563d4c396805c803301ec12640158056004c7808b3b00260054786802b0fe23c0200ac02b0072004c00a80ab0076100403780a7172e19048218fe91fda00643b381910086227c01240439dfe2e4472e40198056004c00c8f00802b00ec6c180430c823c8c00a83570ae21d9c26b86ff0fea42d200acf0d002a3c02021cfe91fda1bfc3b38f010032021201cc02b00263c7c2c18f00806f2be415c8061053e093416686e6805700ac01b81b700aa00e40248cf50aba010c78f8011001a317c3a28093014d01261b78049002202940298b32809306dc021c3c70a12114c02582650faa3fc45b98b370ea63fb43ce81a7016e1abc185905d04fa0c24192872708f61b5412587ab0f624344436858d21ca1c4c073820d00a100e601b805500560dbc6948f190aba02940388fb100223ecc80980a91f6a0d5c7c44037805600dc01c8d2900260d5c78c8fb500e205ec7d981bb191d00e601d8039078e2f64051857880730f1c051802902922eca01bc02b006e00a40008039143234a43a2800d191d00e61b78a431a2d00de0098f0d14323c62015c371000600ac01b8001007601c401c80430ef63e22021c3c70de61dec7f88f931262387a01cc07500422d741c08e9d00fa3a6a01bc02b000600dc74883c7007201ac74e403980e23a6c5e48dd8806f00ac038807506e2008439680371f663ed4060804307023e2201bc72d010601c401b8723081500de0388fc1062a3efa015c0130006003c78c8037078e1a5c051802a806f004c001800f010e00ea007c0131cbd000e00981950006012422d400381be19d40078003020638ea001cb5d000600dc01c40498ef6040c02480d881bf028403881031c7103666f58bb9166502561218767012a3aba007c0a10206003c03886c70f6a0be403a80650e4a450c01d82431856) (q (ReplayFast.packedGroup 4 0xc1412180b522850036004800d0002015478a400d820a002402a8df88013004c0008031020a0102002c00d001200340078f0d0e4a190c78f805b0009003e392800f001b000478a40059e0210040db80050e0e023c0069040801f192401f400d8c86192478f88a91e45002e000807b000d00160008f0d0a6214bc2de8059000a22a44248f1f054a1d9c04784ae8013041404888568007018402f801b03d50006005800105460a7c00185f50039000e0058b75002a003c02383ff1e3e00340048f0d000600ec7908f010e8a02a404680108007002400a800f008e3c3400082a306060bc439b829f0016179c1568017009a3c045f28003024a112c286400d80162dd400588f30032002400a800f008e3c3401d801f001a027c780401f802a000484884d705460bc4432801080330054007804700020a8c181911b0e6e002c0018075002e028405f40038012005400780471e1a000c780400f80020a8c0058099003e004c00a80190b06003c7918f211e0206ec62f4019801e002400a801900263c3478f8f211e02317c2258056801f000415180990016003c00fc11d0cbe135c009801500123c347918f1f0c82252a007c0131e46003c3228f20801f00540048f0d0896000415182f11e420cb438781c5001e1b6c6c1859300da14a400f40098026) (ReplayFast.packedGroup 1 0x13000200140014001801200040034009836e000e00680090002018c15c800b00e22be4126829f05420b3403c82f10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36783 : (runProg 6 (evenMask 217) (s36783,get4 s36783 0) p36783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h55 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36783 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z5581,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,Z6730,Z1871,Z1871⟩,⟨Z2645,(R Z7354 u75 75),Z2645,Z2645⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4732,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5827,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z6861,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7460,Z3009,Z3009⟩⟩,⟨⟨Z405,Z5101,Z405,Z405⟩,⟨(R u89 Z1504 89),Z6110,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2237 u75 75),Z6994,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3184 u54 54),(R (R Z7592 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u74 Z702 74),Z5411,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1750,Z6412,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z7101,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3467,(R (R Z7798 u54 54) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5684,Z1023,Z1023⟩,⟨Z1922,(R Z6769 u75 75),Z1922,Z1922⟩,⟨Z2680,(R Z7374 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z295,Z4803,Z295,Z295⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5862,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2104 u33 33),Z6888,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3048 u121 121),Z7487,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z5191,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1558 96),Z6160,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7625 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5459,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6548,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z7143,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,Z7821,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z172,Z3842,Z172,Z172⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5743,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1972,Z6790,Z1972,Z1972⟩,⟨(R u49 Z2898 49),(R Z7397 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z332,Z4875,Z332,Z332⟩,⟨(R u74 Z1352 74),Z5978,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),(R Z6926 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3101,Z7528,Z3101,Z3101⟩⟩,⟨⟨(R Z616 u75 75),Z5306,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),(R Z6285 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R Z7060 u75 75),Z2329,Z2329⟩,⟨Z3337,(R (R Z7749 u54 54) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z920,Z5507,Z920,Z920⟩,⟨Z1817,Z6608,Z1817,Z1817⟩,⟨(R u112 Z2478 112),(R (R Z7164 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R (R Z7848 u54 54) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z191,Z3872,Z191,Z191⟩,⟨(R u21 Z1160 21),Z5787,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2021,Z6816,Z2021,Z2021⟩,⟨Z2989,Z7420,Z2989,Z2989⟩⟩,⟨⟨Z366,Z4994,Z366,Z366⟩,⟨(R u96 Z1445 96),Z6050,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,Z6949,Z2201,Z2201⟩,⟨Z3140,(R (R Z7547 u54 54) u118 118),Z3140,Z3140⟩⟩,⟨⟨Z654,Z5359,Z654,Z654⟩,⟨(R u96 Z1655 96),Z6328,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,⟨Z3397,Z7773,Z3397,Z3397⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5548,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1852,Z6672,Z1852,Z1852⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7310 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,Z5586,Z999,Z999⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6735,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7359 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z277,Z4742,Z277,Z277⟩,⟨(R u96 Z1232 96),Z5836,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6866,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R (R Z7469 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z497 74),Z5110,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1521 32),Z6120,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u75 75),Z7000,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3208 u118 118),(R (R Z7600 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u74 Z716 74),Z5415,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1755,Z6420,Z1755,Z1755⟩,⟨Z2401,Z7106,Z2401,Z2401⟩,⟨Z3495,(R (R Z7803 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z5702,Z1028,Z1028⟩,⟨Z1929,(R Z6773 u75 75),Z1929,Z1929⟩,⟨(R u55 Z2796 55),(R (R (R Z7378 u54 54) u75 75) u118 118),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z299,Z4815,Z299,Z299⟩,⟨(R (R Z1330 u10 10) u25 25),Z5869,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6895,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3054,Z7493,Z3054,Z3054⟩⟩,⟨⟨Z519,Z5227,Z519,Z519⟩,⟨(R u32 Z1578 32),Z6168,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R (R Z7022 u54 54) u118 118),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7632,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5477,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,Z6568,Z1798,Z1798⟩,⟨(R u112 Z2436 112),Z7149,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R (R Z7826 u54 54) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨(R u21 Z1101 21),Z5751,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u55 Z1987 55),Z6796,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u49 Z2910 49),Z7403,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z341,Z4903,Z341,Z341⟩,⟨(R u89 Z1388 89),Z5998,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2176,(R Z6931 u75 75),Z2176,Z2176⟩,⟨Z3106,Z7532,Z3106,Z3106⟩⟩,⟨⟨Z622,Z5326,Z622,Z622⟩,⟨(R u96 Z1643 96),Z6294,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R Z7065 u75 75),Z2333,Z2333⟩,⟨Z3352,(R (R Z7754 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z924,Z5528,Z924,Z924⟩,⟨Z1822,Z6622,Z1822,Z1822⟩,⟨(R u112 Z2482 112),Z7171,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z5810,Z1180,Z1180⟩,⟨(R Z2027 u119 119),Z6841,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2993 u121 121),Z7446,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z380,Z5055,Z380,Z380⟩,⟨(R u96 Z1452 96),Z6070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,Z6956,Z2208,Z2208⟩,⟨Z3147,(R (R Z7552 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z665 u73 73),Z5372,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6342,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z7086,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,(R (R Z7777 u54 54) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5560,Z967,Z967⟩,⟨Z1857,Z6708,Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R Z7314 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z5634,Z1014,Z1014⟩,⟨Z1906,Z6741,Z1906,Z1906⟩,⟨Z2664,(R Z7363 u75 75),Z2664,Z2664⟩⟩,⟨⟨Z284,Z4760,Z284,Z284⟩,⟨(R u96 Z1241 96),Z5847,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R (R Z6875 u54 54) u118 118),Z2083,Z2083⟩,⟨(R Z3025 u51 51),(R (R Z7474 u54 54) u118 118),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u74 Z503 74),Z5143,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1534 32),Z6140,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z7007,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3229 55),Z7610,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z738,Z5422,Z738,Z738⟩,⟨Z1761,Z6440,Z1761,Z1761⟩,⟨(R u48 Z2405 48),(R (R Z7132 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3501,(R (R Z7809 u54 54) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3824,Z158,Z158⟩,⟨Z1037,Z5713,Z1037,Z1037⟩,⟨Z1951,(R Z6778 u75 75),Z1951,Z1951⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R (R Z7383 u54 54) u75 75) u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z310,Z4822,Z310,Z310⟩,⟨(R u89 Z1337 89),Z5930,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2158 u10 10),Z6900,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3075,Z7498,Z3075,Z3075⟩⟩,⟨⟨(R u9 Z528 9),Z5257,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1599 96),(R Z6260 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z7034,Z2313,Z2313⟩,⟨Z3318,(R (R Z7736 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5482,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z6574,Z1808,Z1808⟩,⟨(R u48 Z2465 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3533,(R (R Z7834 u54 54) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R Z1142 u85 85),Z5766,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u55 Z1993 55),Z6800,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2956,Z7408,Z2956,Z2956⟩⟩,⟨⟨Z347,Z4928,Z347,Z347⟩,⟨(R u89 Z1401 89),Z6008,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2180 74),Z6937,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3115,Z7537,Z3115,Z3115⟩⟩,⟨⟨(R u9 Z630 9),Z5334,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1647 96),Z6313,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2337,Z7069,Z2337,Z2337⟩,⟨Z3384,(R (R Z7761 u54 54) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z930 u81 81),Z5534,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1839,Z6632,Z1839,Z1839⟩,⟨(R u112 Z2487 112),(R Z7297 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5814,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z6846,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u121 121),Z7451,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z389,Z5064,Z389,Z389⟩,⟨Z1466,Z6078,Z1466,Z1466⟩,⟨Z2217,Z6963,Z2217,Z2217⟩,⟨(R Z3154 u121 121),(R (R Z7558 u54 54) u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z5386,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨(R u48 Z2362 48),(R (R Z7090 u54 54) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7785,Z3452,Z3452⟩⟩,⟨⟨Z971,Z5564,Z971,Z971⟩,⟨Z1863,Z6716,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7319 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z5669,Z1018,Z1018⟩,⟨Z1917,Z6746,Z1917,Z1917⟩,⟨Z2676,(R Z7369 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z289,Z4785,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5852,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2095,Z6883,Z2095,Z2095⟩,⟨Z3044,(R (R Z7480 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5164,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1548 96),(R (R Z6149 u54 54) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z7013,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3259 u119 119),(R (R Z7618 u54 54) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z747,Z5429,Z747,Z747⟩,⟨Z1770,Z6536,Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z7138,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3509,Z7816,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3828,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5728,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1959,Z6784,Z1959,Z1959⟩,⟨Z2885,(R (R (R Z7390 u54 54) u75 75) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4854,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5954,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2165,(R Z6922 u75 75),Z2165,Z2165⟩,⟨Z3086,Z7523,Z3086,Z3086⟩⟩,⟨⟨Z590,Z5277,Z590,Z590⟩,⟨(R u96 Z1603 96),(R Z6272 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,(R Z7054 u75 75),Z2318,Z2318⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩,⟨⟨Z894,Z5487,Z894,Z894⟩,⟨Z1812,Z6592,Z1812,Z1812⟩,⟨(R u112 Z2474 112),(R (R Z7158 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3594,Z7841,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨(R (R Z1146 u85 85) u118 118),Z5778,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2010,Z6808,Z2010,Z2010⟩,⟨(R Z2968 u50 50),Z7414,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z351,Z4957,Z351,Z351⟩,⟨(R u32 Z1431 32),Z6030,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,Z6943,Z2192,Z2192⟩,⟨Z3124,Z7543,Z3124,Z3124⟩⟩,⟨⟨Z647,Z5338,Z647,Z647⟩,⟨(R u96 Z1651 96),Z6318,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,Z7075,Z2341,Z2341⟩,⟨Z3392,Z7768,Z3392,Z3392⟩⟩,⟨⟨(R Z934 u81 81),Z5540,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,Z6648,Z1847,Z1847⟩,⟨(R u113 Z2509 113),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩⟩,⟨⟨⟨Z262,Z4692,Z262,Z262⟩,⟨(R u32 Z1209 32),Z5823,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R (R Z6851 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3002,Z7455,Z3002,Z3002⟩⟩,⟨⟨Z398,Z5087,Z398,Z398⟩,⟨(R u21 Z1486 21),Z6092,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2227,Z6969,Z2227,Z2227⟩,⟨Z3177,Z7565,Z3177,Z3177⟩⟩,⟨⟨(R Z693 u10 10),Z5394,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6380,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z7097,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,Z7794,Z3458,Z3458⟩⟩,⟨⟨(R Z983 u81 81),Z5576,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1867,Z6725,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R (R Z7327 u54 54) u75 75) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5582,Z989,Z989⟩,⟨Z1873,(R Z6732 u75 75),Z1873,Z1873⟩,⟨Z2646,(R Z7355 u75 75),Z2646,Z2646⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4734,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5832,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6862,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3011,(R (R Z7463 u54 54) u118 118),Z3011,Z3011⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5104,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u89 Z1505 89),Z6112,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2238 u75 75),(R (R Z6996 u54 54) u118 118),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3191,Z7595,Z3191,Z3191⟩⟩,⟨⟨(R u74 Z704 74),Z5412,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1751,Z6414,Z1751,Z1751⟩,⟨(R u112 Z2388 112),(R (R Z7102 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,Z7800,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,Z5686,Z1024,Z1024⟩,⟨Z1923,(R Z6770 u75 75),Z1923,Z1923⟩,⟨(R u113 Z2724 113),(R Z7375 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z296,Z4804,Z296,Z296⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5865,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6891,Z2110,Z2110⟩,⟨(R Z3049 u121 121),Z7488,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u9 Z515 9),Z5192,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1560 96),Z6162,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z7019,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7626 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z774,Z5462,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6552 u54 54) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z7144,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,Z7822,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3847,Z173,Z173⟩,⟨Z1095,Z5746,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z6791,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2901 49),Z7398,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z333,Z4882,Z333,Z333⟩,⟨(R u74 Z1353 74),Z5980,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,(R (R (R Z6927 u54 54) u75 75) u118 118),Z2170,Z2170⟩,⟨Z3103,Z7529,Z3103,Z3103⟩⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨(R u32 Z1627 32),(R Z6287 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2330,(R Z7061 u75 75),Z2330,Z2330⟩,⟨Z3339,Z7751,Z3339,Z3339⟩⟩,⟨⟨Z921,Z5508,Z921,Z921⟩,⟨Z1818,(R (R Z6610 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R (R Z7165 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,Z7852,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z192,Z3874,Z192,Z192⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5788,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z2024 u119 119),Z6817,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2990,Z7421,Z2990,Z2990⟩⟩,⟨⟨Z377,Z5001,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,Z6951,Z2203,Z2203⟩,⟨Z3141,Z7549,Z3141,Z3141⟩⟩,⟨⟨Z658,Z5360,Z658,Z658⟩,⟨(R u96 Z1656 96),(R (R Z6330 u54 54) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2346,Z7081,Z2346,Z2346⟩,⟨Z3399,Z7774,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5550,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,(R (R Z6680 u54 54) u118 118),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z7311 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3760,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1005,Z5597,Z1005,Z1005⟩,⟨Z1899,Z6738,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7360 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z281,Z4751,Z281,Z281⟩,⟨(R u96 Z1235 96),Z5837,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6867,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3020 u51 51),Z7471,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z5111,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),Z6130,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z7002,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3210 u118 118),Z7606,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z721,Z5416,Z721,Z721⟩,⟨Z1756,Z6424,Z1756,Z1756⟩,⟨(R u48 Z2402 48),Z7129,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,Z7805,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5704,Z1031,Z1031⟩,⟨Z1931,(R (R (R Z6774 u54 54) u75 75) u118 118),Z1931,Z1931⟩,⟨(R u55 Z2797 55),(R Z7380 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z300,Z4816,Z300,Z300⟩,⟨(R Z1333 u10 10),Z5870,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6896 u54 54) u118 118),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3066,Z7494,Z3066,Z3066⟩⟩,⟨⟨Z522,Z5231,Z522,Z522⟩,⟨(R u32 Z1580 32),(R Z6236 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2309,(R (R Z7028 u54 54) u118 118),Z2309,Z2309⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7733,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5478,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z6569,Z1799,Z1799⟩,⟨(R u48 Z2457 48),Z7150,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3527,Z7830,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z177,Z3855,Z177,Z177⟩,⟨(R Z1121 u54 54),Z5760,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u55 Z1989 55),Z6797,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2946,Z7404,Z2946,Z2946⟩⟩,⟨⟨Z342,Z4904,Z342,Z342⟩,⟨(R u89 Z1390 89),Z6000,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2177 74),Z6932,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3108,Z7533,Z3108,Z3108⟩⟩,⟨⟨(R u9 Z624 9),Z5329,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1644 96),Z6298,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,(R Z7066 u75 75),Z2334,Z2334⟩,⟨Z3357,Z7757,Z3357,Z3357⟩⟩,⟨⟨Z925,Z5529,Z925,Z925⟩,⟨Z1824,Z6624,Z1824,Z1824⟩,⟨(R u112 Z2483 112),Z7172,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,Z5811,Z1191,Z1191⟩,⟨(R Z2028 u119 119),Z6842,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2994 u121 121),Z7447,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z382,Z5056,Z382,Z382⟩,⟨(R u96 Z1456 96),Z6073,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z6957,Z2209,Z2209⟩,⟨Z3151,Z7554,Z3151,Z3151⟩⟩,⟨⟨(R Z666 u73 73),Z5374,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6344,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z7087,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7780,Z3436,Z3436⟩⟩,⟨⟨Z968,Z5561,Z968,Z968⟩,⟨Z1858,Z6712,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z5648,Z1015,Z1015⟩,⟨Z1911,Z6742,Z1911,Z1911⟩,⟨Z2670,(R Z7364 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z286,Z4767,Z286,Z286⟩,⟨(R u96 Z1242 96),Z5848,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2086,(R (R Z6877 u54 54) u118 118),Z2086,Z2086⟩,⟨Z3034,Z7476,Z3034,Z3034⟩⟩,⟨⟨(R u74 Z504 74),Z5147,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z6142,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z7008,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,Z7611,Z3234,Z3234⟩⟩,⟨⟨Z741,Z5423,Z741,Z741⟩,⟨Z1762,Z6444,Z1762,Z1762⟩,⟨(R u48 Z2408 48),Z7134,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,(R (R Z7810 u54 54) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,⟨Z1040,Z5724,Z1040,Z1040⟩,⟨Z1954,Z6779,Z1954,Z1954⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7386 u75 75),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z320,Z4824,Z320,Z320⟩,⟨(R u89 Z1338 89),(R (R Z5934 u54 54) u118 118),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2159 u10 10),(R Z6917 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3077,Z7499,Z3077,Z3077⟩⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u96 Z1600 96),(R Z6262 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z7035,Z2314,Z2314⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5484,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1809,Z6576,Z1809,Z1809⟩,⟨(R u48 Z2471 48),Z7155,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R (R Z7835 u54 54) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,⟨(R (R Z1143 u85 85) u118 118),Z5767,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u55 Z1996 55),Z6803,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2958,Z7409,Z2958,Z2958⟩⟩,⟨⟨Z348,Z4938,Z348,Z348⟩,⟨(R Z1411 u75 75),(R (R Z6012 u54 54) u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2182 74),Z6939,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3117,Z7538,Z3117,Z3117⟩⟩,⟨⟨(R u9 Z631 9),Z5335,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1648 96),Z6314,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z7072,Z2338,Z2338⟩,⟨Z3385,(R (R Z7762 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z931 u81 81),Z5537,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,(R (R Z6634 u54 54) u118 118),Z1843,Z1843⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7298 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3644⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4512,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5815,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),Z6847,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2998,Z7452,Z2998,Z2998⟩⟩,⟨⟨Z391,Z5065,Z391,Z391⟩,⟨(R u21 Z1475 21),Z6080,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2218,Z6965,Z2218,Z2218⟩,⟨(R Z3156 u121 121),(R (R Z7559 u54 54) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z671,Z5388,Z671,Z671⟩,⟨Z1723,Z6368,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z7092,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R (R Z7788 u54 54) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z972,Z5565,Z972,Z972⟩,⟨Z1864,Z6718,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7322 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3771,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1918,Z6747,Z1918,Z1918⟩,⟨Z2677,(R Z7370 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z291,Z4795,Z291,Z291⟩,⟨(R u89 Z1281 89),Z5857,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u9 Z2096 9),(R Z6885 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3045,(R (R Z7481 u54 54) u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5168,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z7014,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3261 u119 119),Z7621,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z748,Z5430,Z748,Z748⟩,⟨(R (R Z1786 u33 33) u51 51),Z6538,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z7139,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,Z7817,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3829,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5730,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1963,Z6786,Z1963,Z1963⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R (R Z7391 u54 54) u75 75) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z329,Z4859,Z329,Z329⟩,⟨(R u89 Z1342 89),Z5956,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u74 Z2166 74),(R Z6923 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3087,Z7524,Z3087,Z3087⟩⟩,⟨⟨(R Z591 u10 10),Z5284,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),(R (R (R Z6274 u54 54) u75 75) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,(R Z7055 u75 75),Z2326,Z2326⟩,⟨Z3331,Z7746,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5501,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1813,Z6596,Z1813,Z1813⟩,⟨(R u112 Z2475 112),Z7160,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3595,Z7842,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z188,Z3869,Z188,Z188⟩,⟨(R Z1147 u118 118),Z5783,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,Z6810,Z2014,Z2014⟩,⟨(R Z2970 u50 50),Z7416,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z352,Z4969,Z352,Z352⟩,⟨(R u32 Z1432 32),Z6042,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2198,Z6944,Z2198,Z2198⟩,⟨(R Z3131 u53 53),Z7544,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z648,Z5339,Z648,Z648⟩,⟨(R u96 Z1652 96),Z6320,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z7076,Z2342,Z2342⟩,⟨Z3393,Z7769,Z3393,Z3393⟩⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,⟨Z1848,(R (R Z6656 u54 54) u118 118),Z1848,Z1848⟩,⟨(R u113 Z2511 113),(R Z7305 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩⟩,⟨⟨⟨Z263,Z4716,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5824,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6857,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3003,(R (R Z7456 u54 54) u118 118),Z3003,Z3003⟩⟩,⟨⟨Z401,Z5088,Z401,Z401⟩,⟨(R Z1489 u25 25),Z6098,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2229,Z6970,Z2229,Z2229⟩,⟨(R Z3180 u54 54),Z7566,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z694 u10 10),Z5404,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6384 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z7098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,Z7795,Z3460,Z3460⟩⟩,⟨⟨(R Z984 u81 81),Z5577,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1868,(R (R Z6726 u54 54) u118 118),Z1868,Z1868⟩,⟨(R u113 Z2617 113),(R Z7330 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5583,Z992,Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6733,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,(R Z7356 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z275,Z4736,Z275,Z275⟩,⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6863,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3012,Z7465,Z3012,Z3012⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5106,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 Z1511 89),Z6114,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2239 u75 75),Z6998,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3205 u118 118),Z7596,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u74 Z714 74),Z5413,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1752,Z6416,Z1752,Z1752⟩,⟨(R u112 Z2389 112),Z7104,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,Z7801,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5692,Z1025,Z1025⟩,⟨Z1924,(R Z6771 u75 75),Z1924,Z1924⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z7376 u75 75),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z297,Z4805,Z297,Z297⟩,⟨Z1307,Z5867,Z1307,Z1307⟩,⟨(R Z2130 u121 121),Z6893,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3051 u121 121),Z7491,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u9 Z516 9),Z5208,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1575 32),Z6164,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z7020,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7630,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z5464,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1796,Z6560,Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z7146,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,(R (R Z7824 u54 54) u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z174,Z3850,Z174,Z174⟩,⟨(R u21 Z1096 21),Z5747,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1976 u118 118),Z6792,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2904 49),Z7401,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z334,Z4900,Z334,Z334⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R u74 Z2171 74),(R Z6929 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3104,Z7530,Z3104,Z3104⟩⟩,⟨⟨(R u9 Z619 9),Z5312,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1633 32),(R Z6288 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2331,(R Z7062 u75 75),Z2331,Z2331⟩,⟨Z3341,Z7752,Z3341,Z3341⟩⟩,⟨⟨Z922,Z5524,Z922,Z922⟩,⟨Z1819,(R (R Z6612 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u112 Z2480 112),(R (R Z7166 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩,⟨⟨⟨Z193,Z3875,Z193,Z193⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5792,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2025,Z6839,Z2025,Z2025⟩,⟨Z2991,Z7422,Z2991,Z2991⟩⟩,⟨⟨Z378,Z5028,Z378,Z378⟩,⟨(R u96 Z1450 96),Z6064,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z6952,Z2204,Z2204⟩,⟨Z3145,Z7550,Z3145,Z3145⟩⟩,⟨⟨Z660,Z5362,Z660,Z660⟩,⟨(R u96 Z1657 96),(R (R Z6332 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2347,Z7082,Z2347,Z2347⟩,⟨Z3432,Z7775,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5553,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R (R Z6684 u54 54) u118 118),Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R Z7312 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z5613,Z1009,Z1009⟩,⟨Z1900,Z6739,Z1900,Z1900⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7361 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z282,Z4754,Z282,Z282⟩,⟨(R u96 Z1236 96),Z5845,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6868,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3021 u51 51),Z7472,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u74 Z501 74),Z5114,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),Z6136,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R (R Z7004 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R (R Z7607 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z724,Z5417,Z724,Z724⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,⟨(R u48 Z2403 48),Z7130,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3498,Z7806,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3822,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1034,Z5706,Z1034,Z1034⟩,⟨(R Z1948 u54 54),(R Z6776 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u55 Z2807 55),(R Z7381 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z308,Z4817,Z308,Z308⟩,⟨(R u89 Z1335 89),Z5871,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,⟨Z3067,Z7495,Z3067,Z3067⟩⟩,⟨⟨(R u9 Z524 9),Z5234,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1581 32),(R Z6238 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R (R Z7029 u54 54) u118 118),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7734,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5479,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z6570,Z1800,Z1800⟩,⟨(R u48 Z2461 48),Z7151,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3528,Z7831,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z179,Z3856,Z179,Z179⟩,⟨Z1133,Z5764,Z1133,Z1133⟩,⟨Z1990,Z6798,Z1990,Z1990⟩,⟨Z2947,Z7405,Z2947,Z2947⟩⟩,⟨⟨Z343,Z4906,Z343,Z343⟩,⟨(R u89 Z1397 89),Z6002,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2178 74),Z6933,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3109,(R (R Z7534 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u9 Z625 9),Z5330,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1645 96),Z6300,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,(R Z7067 u75 75),Z2335,Z2335⟩,⟨Z3359,Z7758,Z3359,Z3359⟩⟩,⟨⟨Z926,Z5531,Z926,Z926⟩,⟨Z1828,Z6626,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R Z7293 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1195 u85 85),Z5812,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2029 u119 119),(R (R Z6843 u54 54) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2995 u121 121),(R (R Z7448 u54 54) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z383,Z5058,Z383,Z383⟩,⟨(R u96 Z1457 96),Z6074,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z6958,Z2212,Z2212⟩,⟨(R Z3152 u121 121),Z7555,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z5376,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6346,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z7088,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,Z7781,Z3437,Z3437⟩⟩,⟨⟨Z969,Z5562,Z969,Z969⟩,⟨Z1859,Z6713,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z7317 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3765,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z5649,Z1016,Z1016⟩,⟨Z1912,(R (R Z6743 u54 54) u118 118),Z1912,Z1912⟩,⟨Z2673,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z287,Z4769,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5849,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2090 9),Z6881,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3035,Z7477,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z505 74),Z5148,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1546 96),Z6144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z7009,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,(R (R Z7613 u54 54) u118 118),Z3249,Z3249⟩⟩,⟨⟨Z742,Z5426,Z742,Z742⟩,⟨Z1763,Z6446,Z1763,Z1763⟩,⟨(R u48 Z2410 48),Z7135,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R (R Z7811 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨Z1041,Z5726,Z1041,Z1041⟩,⟨Z1955,Z6780,Z1955,Z1955⟩,⟨Z2840,(R Z7387 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4825,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5942,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2162 u10 10),(R Z6918 u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,Z7500,Z3078,Z3078⟩⟩,⟨⟨Z565,Z5267,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6264 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,Z7036,Z2315,Z2315⟩,⟨Z3322,Z7739,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5485,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1810,Z6580,Z1810,Z1810⟩,⟨(R u112 Z2472 112),Z7156,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R (R Z7836 u54 54) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R (R Z1144 u85 85) u118 118),Z5775,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2004,Z6804,Z2004,Z2004⟩,⟨Z2959,Z7410,Z2959,Z2959⟩⟩,⟨⟨Z349,Z4952,Z349,Z349⟩,⟨(R u32 Z1420 32),Z6020,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z6940,Z2183,Z2183⟩,⟨Z3118,Z7539,Z3118,Z3118⟩⟩,⟨⟨Z634,Z5336,Z634,Z634⟩,⟨(R u96 Z1649 96),Z6315,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,Z7073,Z2339,Z2339⟩,⟨Z3388,Z7766,Z3388,Z3388⟩⟩,⟨⟨(R Z932 u81 81),Z5538,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,(R (R Z6636 u54 54) u118 118),Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R Z7300 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z4536,Z247,Z247⟩,⟨(R Z1199 u119 119),Z5816,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2045 48),Z6848,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,Z7453,Z2999,Z2999⟩⟩,⟨⟨Z392,Z5068,Z392,Z392⟩,⟨(R u21 Z1480 21),(R (R Z6084 u54 54) u118 118),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2223,(R (R Z6966 u54 54) u118 118),Z2223,Z2223⟩,⟨(R Z3157 u121 121),(R (R Z7560 u54 54) u118 118),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z680,Z5389,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),Z6370,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z7093,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,(R (R Z7789 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z979,Z5573,Z979,Z979⟩,⟨Z1865,Z6721,Z1865,Z1865⟩,⟨(R u113 Z2605 113),(R Z7324 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3773,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1021,Z5679,Z1021,Z1021⟩,⟨Z1919,(R Z6764 u75 75),Z1919,Z1919⟩,⟨Z2678,(R Z7371 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z293,Z4799,Z293,Z293⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5859,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2099 9),Z6886,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3046 u121 121),(R (R Z7482 u54 54) u118 118),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5186,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R (R Z6151 u54 54) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z7015,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3262 u119 119),Z7622,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z765,Z5453,Z765,Z765⟩,⟨(R (R Z1787 u3 3) u33 33),Z6540,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2430 112),(R (R Z7140 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3512,(R (R Z7818 u54 54) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3830,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5731,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1968,Z6787,Z1968,Z1968⟩,⟨(R Z2892 u118 118),(R Z7395 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z330,Z4865,Z330,Z330⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5960,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2167,(R Z6924 u75 75),Z2167,Z2167⟩,⟨Z3092,Z7525,Z3092,Z3092⟩⟩,⟨⟨(R u74 Z605 74),Z5288,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1605 96),(R (R (R Z6276 u54 54) u75 75) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,(R Z7058 u75 75),Z2327,Z2327⟩,⟨Z3333,Z7747,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5502,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1814,Z6600,Z1814,Z1814⟩,⟨(R u112 Z2476 112),Z7161,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,(R (R Z7846 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3870,Z189,Z189⟩,⟨Z1148,Z5784,Z1148,Z1148⟩,⟨Z2016,Z6811,Z2016,Z2016⟩,⟨Z2987,Z7417,Z2987,Z2987⟩⟩,⟨⟨Z353,Z4973,Z353,Z353⟩,⟨(R u96 Z1440 96),Z6044,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2199,Z6945,Z2199,Z2199⟩,⟨Z3135,Z7545,Z3135,Z3135⟩⟩,⟨⟨Z652,Z5351,Z652,Z652⟩,⟨(R u96 Z1653 96),Z6322,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,(R (R Z7077 u54 54) u118 118),Z2343,Z2343⟩,⟨Z3394,Z7770,Z3394,Z3394⟩⟩,⟨⟨Z941,Z5543,Z941,Z941⟩,⟨Z1850,Z6664,Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z7306 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3654⟩⟩,⟨⟨⟨Z267,Z4720,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5825,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6858 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,Z7458,Z3005,Z3005⟩⟩,⟨⟨Z403,Z5091,Z403,Z403⟩,⟨(R u89 Z1498 89),Z6100,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2232,Z6992,Z2232,Z2232⟩,⟨Z3181,Z7589,Z3181,Z3181⟩⟩,⟨⟨Z695,Z5405,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6398,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z7099,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3464,Z7796,Z3464,Z3464⟩⟩,⟨⟨(R Z985 u81 81),Z5579,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1869,Z6728,Z1869,Z1869⟩,⟨(R Z2626 u119 119),(R Z7331 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z5585,Z993,Z993⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6734,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R (R (R Z7357 u54 54) u75 75) u118 118),Z2648,Z2648⟩⟩,⟨⟨Z276,Z4737,Z276,Z276⟩,⟨(R u96 Z1229 96),Z5834,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R (R Z6864 u54 54) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3015,Z7468,Z3015,Z3015⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5107,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1516 u85 85),Z6118,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2240 u75 75),Z6999,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3206 u118 118),Z7597,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u74 Z715 74),Z5414,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1753,Z6418,Z1753,Z1753⟩,⟨(R u112 Z2390 112),Z7105,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3491,Z7802,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5697,Z1027,Z1027⟩,⟨Z1925,(R Z6772 u75 75),Z1925,Z1925⟩,⟨(R u55 Z2795 55),(R Z7377 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z298,Z4812,Z298,Z298⟩,⟨(R Z1329 u25 25),Z5868,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6894,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨Z518,Z5213,Z518,Z518⟩,⟨(R u32 Z1577 32),Z6166,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z7021,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7631,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5473,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z6564,Z1797,Z1797⟩,⟨(R u112 Z2435 112),(R (R Z7147 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R (R Z7825 u54 54) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z175,Z3852,Z175,Z175⟩,⟨(R u21 Z1100 21),Z5749,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1977,Z6793,Z1977,Z1977⟩,⟨(R u49 Z2907 49),Z7402,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z336,Z4902,Z336,Z336⟩,⟨Z1380,Z5996,Z1380,Z1380⟩,⟨(R u74 Z2172 74),(R Z6930 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩,⟨⟨Z621,Z5323,Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z6292 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,(R (R (R Z7063 u54 54) u75 75) u118 118),Z2332,Z2332⟩,⟨Z3351,Z7753,Z3351,Z3351⟩⟩,⟨⟨Z923,Z5526,Z923,Z923⟩,⟨Z1821,Z6620,Z1821,Z1821⟩,⟨(R u112 Z2481 112),Z7170,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u55 Z1167 55),Z5801,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2026 u119 119),Z6840,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2992,Z7444,Z2992,Z2992⟩⟩,⟨⟨Z379,Z5053,Z379,Z379⟩,⟨(R u96 Z1451 96),Z6066,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,(R (R Z6954 u54 54) u118 118),Z2205,Z2205⟩,⟨Z3146,Z7551,Z3146,Z3146⟩⟩,⟨⟨Z664,Z5369,Z664,Z664⟩,⟨(R u96 Z1658 96),Z6340,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),Z7085,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7776,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5557,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R (R Z6688 u54 54) u118 118),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7313 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3762,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1010,Z5624,Z1010,Z1010⟩,⟨Z1901,Z6740,Z1901,Z1901⟩,⟨Z2662,(R Z7362 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z283,Z4758,Z283,Z283⟩,⟨(R u96 Z1238 96),Z5846,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3023 u51 51),Z7473,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 Z502 74),Z5137,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1533 32),Z6138,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z7006,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3222 55),Z7609,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z735,Z5420,Z735,Z735⟩,⟨Z1760,(R (R Z6432 u54 54) u118 118),Z1760,Z1760⟩,⟨(R u48 Z2404 48),Z7131,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,Z7807,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1036,Z5707,Z1036,Z1036⟩,⟨(R Z1950 u54 54),(R Z6777 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7382 u75 75),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z309,Z4818,Z309,Z309⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5872,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2144,Z6899,Z2144,Z2144⟩,⟨Z3074,(R (R Z7496 u54 54) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u9 Z525 9),Z5249,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1582 32),(R Z6244 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,(R (R Z7030 u54 54) u118 118),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7735,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5480,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1801,Z6572,Z1801,Z1801⟩,⟨(R u48 Z2462 48),Z7152,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,Z7832,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨Z1138,Z5765,Z1138,Z1138⟩,⟨(R u55 Z1991 55),Z6799,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2949,(R (R Z7406 u54 54) u118 118),Z2949,Z2949⟩⟩,⟨⟨Z344,Z4912,Z344,Z344⟩,⟨(R u89 Z1399 89),Z6004,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2179,Z6936,Z2179,Z2179⟩,⟨Z3112,Z7536,Z3112,Z3112⟩⟩,⟨⟨Z628,Z5332,Z628,Z628⟩,⟨(R u96 Z1646 96),Z6310,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,Z7068,Z2336,Z2336⟩,⟨Z3378,(R (R Z7760 u54 54) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z927,Z5532,Z927,Z927⟩,⟨Z1834,Z6628,Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z7294 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5813,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2038 48),Z6845,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u121 121),Z7450,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z385,Z5062,Z385,Z385⟩,⟨(R u96 Z1458 96),Z6075,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,Z6961,Z2214,Z2214⟩,⟨(R Z3153 u121 121),Z7556,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z5381,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6348,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),Z7089,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R (R Z7782 u54 54) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z970,Z5563,Z970,Z970⟩,⟨Z1860,(R Z6715 u75 75),Z1860,Z1860⟩,⟨(R Z2574 u118 118),(R Z7318 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z5668,Z1017,Z1017⟩,⟨Z1913,Z6745,Z1913,Z1913⟩,⟨Z2675,(R Z7368 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5851,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2093 9),Z6882,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3042,Z7478,Z3042,Z3042⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5157,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z6148,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),(R (R Z7011 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3258 u119 119),Z7617,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z743,Z5427,Z743,Z743⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z7136,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,Z7815,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨(R u21 Z1044 21),Z5727,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,Z6783,Z1957,Z1957⟩,⟨(R Z2866 u54 54),(R (R (R Z7389 u54 54) u75 75) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4848,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5946,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2164,(R Z6919 u75 75),Z2164,Z2164⟩,⟨Z3080,Z7522,Z3080,Z3080⟩⟩,⟨⟨(R Z588 u10 10),Z5274,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1602 96),(R Z6268 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2317,(R Z7053 u75 75),Z2317,Z2317⟩,⟨Z3326,Z7740,Z3326,Z3326⟩⟩,⟨⟨Z883,Z5486,Z883,Z883⟩,⟨Z1811,(R (R Z6584 u54 54) u118 118),Z1811,Z1811⟩,⟨(R u112 Z2473 112),Z7157,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3569,Z7840,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨(R (R Z1145 u85 85) u118 118),Z5776,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2007,Z6805,Z2007,Z2007⟩,⟨Z2962,Z7413,Z2962,Z2962⟩⟩,⟨⟨Z350,Z4954,Z350,Z350⟩,⟨(R u32 Z1426 32),Z6024,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R Z6941 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3121,Z7540,Z3121,Z3121⟩⟩,⟨⟨(R u9 Z637 9),Z5337,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1650 96),Z6316,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,Z7074,Z2340,Z2340⟩,⟨Z3390,Z7767,Z3390,Z3390⟩⟩,⟨⟨(R Z933 u81 81),Z5539,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,Z6644,Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R Z7301 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩⟩,⟨⟨⟨Z261,Z4620,Z261,Z261⟩,⟨(R (R Z1200 u85 85) u119 119),Z5820,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2047 48),Z6849,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3000,Z7454,Z3000,Z3000⟩⟩,⟨⟨Z395,Z5072,Z395,Z395⟩,⟨(R u21 Z1481 21),Z6090,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2226,Z6968,Z2226,Z2226⟩,⟨Z3158,Z7564,Z3158,Z3158⟩⟩,⟨⟨(R Z692 u10 10),Z5393,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6374,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2376 112),Z7094,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R (R Z7790 u54 54) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z980,Z5574,Z980,Z980⟩,⟨Z1866,Z6724,Z1866,Z1866⟩,⟨(R u113 Z2615 113),(R Z7326 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z5681,Z1022,Z1022⟩,⟨Z1920,(R Z6765 u75 75),Z1920,Z1920⟩,⟨Z2679,(R (R (R Z7372 u54 54) u75 75) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z294,Z4802,Z294,Z294⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5861,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2102 9),Z6887,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3047 u121 121),Z7486,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5189,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z7016,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R (R Z7624 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z771 u75 75),Z5455,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6542,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z7142,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3517,Z7820,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3831,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5742,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1971 u118 118),(R (R Z6788 u54 54) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u49 Z2895 49),(R Z7396 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z331,Z4868,Z331,Z331⟩,⟨(R u74 Z1349 74),(R Z5968 u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2168,(R Z6925 u75 75),Z2168,Z2168⟩,⟨Z3093,(R (R Z7526 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z606 74),Z5291,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1606 96),(R Z6284 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,(R Z7059 u75 75),Z2328,Z2328⟩,⟨Z3335,Z7748,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5505,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1815,Z6604,Z1815,Z1815⟩,⟨(R u112 Z2477 112),Z7162,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,(R (R Z7847 u54 54) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z190,Z3871,Z190,Z190⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5785,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2018,(R (R Z6813 u54 54) u118 118),Z2018,Z2018⟩,⟨Z2988,(R (R Z7418 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z354,Z4993,Z354,Z354⟩,⟨(R u96 Z1444 96),Z6046,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2200,Z6946,Z2200,Z2200⟩,⟨Z3139,Z7546,Z3139,Z3139⟩⟩,⟨⟨Z653,Z5353,Z653,Z653⟩,⟨(R u96 Z1654 96),Z6324,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,Z7079,Z2344,Z2344⟩,⟨Z3395,(R (R Z7771 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5547,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1851,Z6668,Z1851,Z1851⟩,⟨(R u113 Z2516 113),(R Z7307 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4724,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5826,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z6860,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,Z7459,Z3006,Z3006⟩⟩,⟨⟨Z404,Z5092,Z404,Z404⟩,⟨(R u89 Z1499 89),(R Z6108 u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2236,Z6993,Z2236,Z2236⟩,⟨(R Z3182 u54 54),Z7591,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z697 u10 10),Z5407,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1749,Z6400,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z7100,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,Z7797,Z3465,Z3465⟩⟩,⟨⟨(R Z986 u81 81),Z5580,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1870,Z6729,Z1870,Z1870⟩,⟨Z2628,(R Z7353 u75 75),Z2628,Z2628⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36783 ok36783)
