import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s20840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855419026968287068190) (lf 90117) (lf 90117)) (node (lf 3825655847) (lf 1125990074983677978) (lf 3825655847) (lf 3825655847)) (lf 14832738461) (lf 3522833)) (node (node (lf 82209907429036952849072140) (lf 9372026969911710318676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 9224254833649393369126) (lf 12819325111) (lf 12819325111)) (lf 128108474212521) (lf 3162451)) (node (node (lf 999903581619609742) (lf 2105394) (lf 999903581619609742) (lf 999903581619609742)) (lf 58829979623499) (lf 9298276040563618513108) (lf 3359103)) (node (node (lf 1523886) (lf 111059801817096) (lf 1523886) (lf 1523886)) (lf 134704738771141) (lf 68727732084797) (lf 9297870667660967264284))) (node (node (node (lf 22541666230281) (lf 9372062976718496792620) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 1044942872669356058) (lf 3825541145) (lf 3825541145)) (lf 17114587295) (lf 3440925)) (node (node (lf 14295474329) (lf 747686057956655112) (lf 14295474329) (lf 14295474329)) (node (lf 96718788214909369626001440) (lf 16509747250) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 3490145)) (node (node (lf 10773132750418941878306) (lf 1318994) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 59929625469003) (lf 9372063017957968363734) (lf 1144026463994478627)) (node (node (lf 1360121175547961382) (lf 91268860657676) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 1777753) (lf 14093889002893308837950) (lf 8043618171436002656284))) (node (node (node (lf 5033287691) (lf 7896125297933001785398) (lf 5033287691) (lf 5033287691)) (node (lf 67623924949019) (lf 1099005860212703258) (lf 67623924949019) (lf 67623924949019)) (lf 2105561) (lf 3506473)) (node (node (lf 972878685320454280) (lf 17248141326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 614467) (lf 1107993268392181828) (lf 614467) (lf 614467)) (lf 131956832059566) (lf 3408241)) (node (node (lf 127005338443943) (lf 1126010968322555978) (lf 127005338443943) (lf 127005338443943)) (lf 14027448523) (lf 136905775456441) (lf 9371765723749927010320)) (node (node (lf 3288719377) (lf 76973062373388) (lf 3288719377) (lf 3288719377)) (lf 16711884953) (lf 3162371) (lf 9372080982320913285148))) (node (node (node (lf 112161730035853) (lf 8043744288718243676218) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107373) (lf 11006525476) (lf 12685107373) (lf 12685107373)) (lf 16443547813) (lf 3408193)) (node (node (lf 10478164998020239958042) (lf 90170758414372) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125358554284229) (lf 137454523727976) (lf 125358554284229) (lf 125358554284229)) (lf 68727597867093) (lf 3449251)) (node (node (lf 128104984289447) (lf 630578721870413832) (lf 128104984289447) (lf 128104984289447)) (lf 16174948559) (lf 13946306041455445885018) (lf 9372026936926361485336)) (node (node (lf 1378131176279400482) (lf 127552879132686) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 137453853434058) (lf 3547567) (lf 7379535385880762466334)))) (node (node (node (node (lf 872488965) (lf 9372026940224896368670) (lf 872488965) (lf 872488965)) (node (lf 7986405415) (lf 91264968343578) (lf 7986405415) (lf 7986405415)) (lf 6376087583) (lf 3375385)) (node (node (lf 97316511015049) (lf 9298239996915272777818) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292335) (lf 11140956198) (lf 12819292335) (lf 12819292335)) (lf 136904835670185) (lf 3293523)) (node (node (lf 270365) (lf 141302814277682) (lf 270365) (lf 270365)) (lf 99740291233317385855918146) (lf 9298262528114529304756) (lf 3473791)) (node (node (lf 11068532865974057410572) (lf 134149546344456) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16443416773) (lf 68727329366077) (lf 8043555121041219354652))) (node (node (node (lf 9740205152083657170948) (lf 9297996778346138517550) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416639145) (lf 13556596762) (lf 12416639145) (lf 12416639145)) (lf 761945) (lf 3227941)) (node (node (lf 3691241497) (lf 909815644542287880) (lf 3691241497) (lf 3691241497)) (node (lf 2105535) (lf 1126010965704917042) (lf 2105535) (lf 2105535)) (lf 13429734148749316948012) (lf 3195235)) (node (node (lf 99517413531813) (lf 17248878696) (lf 99517413531813) (lf 99517413531813)) (lf 100344827939109294114897932) (lf 9372058511608756486326) (lf 6715299469142098378768)) (node (node (lf 11879702671) (lf 76971317280780) (lf 11879702671) (lf 11879702671)) (lf 8120901717) (lf 17114783967) (lf 9371783744745506291740))) (node (node (node (lf 42332338626565) (lf 8855401025763917086774) (lf 42332338626565) (lf 42332338626565)) (node (lf 137451705696443) (lf 137447141638170) (lf 137451705696443) (lf 137451705696443)) (lf 9445732885817342951584) (lf 3457327)) (node (node (lf 50029725442059) (lf 1098966829294845966) (lf 50029725442059) (lf 50029725442059)) (node (lf 46734412128261) (lf 13556875338) (lf 46734412128261) (lf 46734412128261)) (lf 62129722695761) (lf 3539313)) (node (node (lf 126456052433063) (lf 1157560359734657128) (lf 126456052433063) (lf 126456052433063)) (lf 13893197967) (lf 9445854496202495295672) (lf 5829873772398985314328)) (node (node (lf 3288670225) (lf 9224470992137856385036) (lf 3288670225) (lf 3288670225)) (lf 52232909905947) (lf 3227907) (lf 6862963501421172195358))) (node (node (node (lf 43432789811215) (lf 9371927876426256826426) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 135250937036836) (lf 12684992669) (lf 12684992669)) (lf 16577798375) (lf 3522881)) (node (node (lf 990895282853224588) (lf 11141390374) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259970569) (lf 135256305746036) (lf 57729259970569) (lf 57729259970569)) (lf 1675407239156768820) (lf 3187075)) (node (node (lf 128104984289445) (lf 9224011622776840503304) (lf 128104984289445) (lf 128104984289445)) (lf 16174948553) (lf 140204578857179) (lf 6420178592157042720796)) (node (node (lf 31339638579237) (lf 137448483930126) (lf 31339638579237) (lf 31339638579237)) (lf 6241820749) (lf 3178765) (lf 7896044219945569435678)))) (node (node (node (node (lf 4630618117) (lf 8043618178033072422952) (lf 4630618117) (lf 4630618117)) (node (lf 135252682408119) (lf 5503336474) (lf 135252682408119) (lf 135252682408119)) (lf 6375989279) (lf 3490073)) (node (node (lf 7674638256168252850312) (lf 9372081028500401651824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9371806279240076607646) (lf 91266713534502) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9150634525732254580904) (lf 3539285)) (node (node (lf 1319069) (lf 141304022384690) (lf 1319069) (lf 1319069)) (lf 120410416455883) (lf 66528440148023) (lf 963849490866397200)) (node (node (lf 11611185293) (lf 9224281838754483224584) (lf 11611185293) (lf 11611185293)) (lf 6376054867) (lf 114852675792886373586534460) (lf 8043591149838238384156))) (node (node (node (lf 92369178460297) (lf 9372080992216517935150) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416524441) (lf 16375513114) (lf 12416524441) (lf 12416524441)) (lf 1827033) (lf 3162407)) (node (node (lf 152835740385304) (lf 141296371859464) (lf 152835740385304) (lf 152835740385304)) (node (lf 1515697) (lf 111063828348996) (lf 1515697) (lf 1515697)) (lf 17114734767) (lf 3342691)) (node (node (lf 125355869667493) (lf 16375881844) (lf 125355869667493) (lf 125355869667493)) (lf 112713566560397) (lf 66528440393785) (lf 8043483056850111528976)) (node (node (lf 11745419407) (lf 9395912716) (lf 11745419407) (lf 11745419407)) (lf 8120901657) (lf 1056895) (lf 8043708243428550230044))) (node (node (node (lf 81000834017446539126980612) (lf 9298276005921082507318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389107771) (lf 882795691481907236) (lf 8389107771) (lf 8389107771)) (lf 1892581) (lf 3277107)) (node (node (lf 50031738707979) (lf 17247387674) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953868501719538221060) (lf 15570108498) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175145169) (lf 3211639)) (node (node (lf 57727112241161) (lf 141303619682412) (lf 57727112241161) (lf 57727112241161)) (lf 5436465225) (lf 69827377979451) (lf 8043483061248158040088)) (node (node (lf 11879702697) (lf 7231871352502177021966) (lf 11879702697) (lf 11879702697)) (lf 67626072694811) (lf 3293443) (lf 6862999530218191224862))) (node (node (node (lf 9961593105864873598986) (lf 9372026963314640552008) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228341791) (lf 9224281854147646013476) (lf 4228341791) (lf 4228341791)) (lf 16577781927) (lf 3342661)) (node (node (lf 6375596059) (lf 141298385125414) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 111057922834506) (lf 119310502109321) (lf 119310502109321)) (lf 139104664576181) (lf 3309947)) (node (node (lf 128105521160329) (lf 91268592222216) (lf 128105521160329) (lf 128105521160329)) (lf 1522266157712302146) (lf 1144052860663513306) (lf 7379409283991684235292)) (node (node (lf 12416622757) (lf 9224470993237368012814) (lf 12416622757) (lf 12416622757)) (lf 6241755165) (lf 3162383) (lf 9297996769550045495326)))) (node (node (node (node (lf 22541129293829) (lf 9371765739143089799212) (lf 22541129293829) (lf 22541129293829)) (node (lf 3825655833) (lf 135247849472026) (lf 3825655833) (lf 3825655833)) (lf 17114587355) (lf 3293467)) (node (node (lf 1745049) (lf 141303619682337) (lf 1745049) (lf 1745049)) (node (lf 1056831) (lf 671794) (lf 1056831) (lf 1056831)) (lf 7315742795) (lf 3375457)) (node (node (lf 319523) (lf 141300398391364) (lf 319523) (lf 319523)) (lf 1679437) (lf 140204444672183) (lf 711654507528044572)) (node (node (lf 846773498580074636) (lf 78074720927756) (lf 846773498580074636) (lf 846773498580074636)) (lf 14899937495) (lf 14093889002893577470046) (lf 9371765730346996776988))) (node (node (node (lf 1006739467) (lf 9372026952319524274228) (lf 1006739467) (lf 1006739467)) (node (lf 33539064487963) (lf 7248429082) (lf 33539064487963) (lf 33539064487963)) (lf 1810649) (lf 3309863)) (node (node (lf 10330573028833030774792) (lf 1157552656979132428) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 134153572876356) (lf 2105521) (lf 2105521)) (lf 15503843503) (lf 3260781)) (node (node (lf 1324083581899038754) (lf 17248993398) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 990906280989769868) (lf 113643749955257345633878072) (lf 7895918111459421437968)) (node (node (lf 1433743) (lf 135249326424076) (lf 1433743) (lf 1433743)) (lf 14564368585) (lf 2105599) (lf 9150566931048665137180))) (node (node (node (lf 112711552966797) (lf 8043699252721969889338) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 1098968476816916516) (lf 4094009373) (lf 4094009373)) (lf 16443580645) (lf 3424565)) (node (node (lf 1286173) (lf 141302814277658) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 16778215506) (lf 125908377247941) (lf 125908377247941)) (lf 16846332147) (lf 3342711)) (node (node (lf 97318121824421) (lf 141304022384748) (lf 97318121824421) (lf 97318121824421)) (lf 5436416017) (lf 69827243630683) (lf 6715371531134182948888)) (node (node (lf 16174686381) (lf 1125977980355887118) (lf 16174686381) (lf 16174686381)) (lf 138003676356811) (lf 3416479) (lf 8043600158137004769310))) (node (node (node (lf 927837191354318991) (lf 9372026965513663807564) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341879) (lf 91264968441894) (lf 8523341879) (lf 8523341879)) (lf 66527500509225) (lf 3293515)) (node (node (lf 6375858207) (lf 141300398063666) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211803272) (lf 9224416983027188301898) (lf 972891882211803272) (lf 972891882211803272)) (lf 136905641074869) (lf 3441021)) (node (node (lf 8560118009301034107016) (lf 9127215112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327672045651) (lf 1144052310303523002) (lf 7895918118056491204636)) (node (node (lf 16443220149) (lf 909817289648668698) (lf 16443220149) (lf 16443220149)) (lf 14832853149) (lf 3408145) (lf 9371864810638310735902))))) (node (node (node (node (node (lf 548869) (lf 9150566932148176764958) (lf 548869) (lf 548869)) (node (lf 3691405351) (lf 91262820859930) (lf 3691405351) (lf 3691405351)) (lf 6376087639) (lf 3211543)) (node (node (lf 82209907429036952849072136) (lf 9372081013107238862932) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 111061815083046) (lf 12819325103) (lf 12819325103)) (lf 136905372803273) (lf 3195219)) (node (node (lf 999903581619609742) (lf 141300800766002) (lf 999903581619609742) (lf 999903581619609742)) (lf 50032947060747) (lf 9298276040563618513076) (lf 3383707)) (node (node (lf 1417261) (lf 9127477256) (lf 1417261) (lf 1417261)) (lf 14564368581) (lf 68727732019293) (lf 9371657643955939688476))) (node (node (node (lf 40133852274697) (lf 9372080991117006307372) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639529) (lf 107759387836442) (lf 8120639529) (lf 8120639529)) (lf 9371950412022486253726) (lf 3490077)) (node (node (lf 14295670937) (lf 88519813251080) (lf 14295670937) (lf 14295670937)) (node (lf 1564857) (lf 16778215474) (lf 1564857) (lf 1564857)) (lf 62129722466349) (lf 3514795)) (node (node (lf 10773096719422698307588) (lf 2105426) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 59928551710733) (lf 9372063017957968363702) (lf 1144026463994478659)) (node (node (lf 1360121175547961358) (lf 747674511205515276) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 5973401685) (lf 17114816759) (lf 8855274910680699322396))) (node (node (node (lf 5033385995) (lf 9371864823832450269238) (lf 5033385995) (lf 5033385995)) (node (lf 11585104751533025091634) (lf 1108013059601661978) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1777825) (lf 3391789)) (node (node (lf 32437673631771) (lf 88520216166414) (lf 32437673631771) (lf 32437673631771)) (node (lf 680003) (lf 1126007667170099268) (lf 680003) (lf 680003)) (lf 139654084542638) (lf 3457393)) (node (node (lf 1035927981531660455) (lf 141302814277714) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 114912858300559) (lf 136905775325369) (lf 8043618164838932889616)) (node (node (lf 7583703087) (lf 1098955282677645324) (lf 7583703087) (lf 7583703087)) (lf 1794139) (lf 3187075) (lf 6862945487022662680606))) (node (node (node (lf 918828892453732493) (lf 8855419042361449857082) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 127554355527716) (lf 16980091067) (lf 16980091067)) (lf 15369543845) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 11006148641) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358554316997) (lf 16375513196) (lf 125358554316997) (lf 125358554316997)) (lf 68727597867061) (lf 3473785)) (node (node (lf 128105521160359) (lf 9224002615577585745928) (lf 128105521160359) (lf 128105521160359)) (lf 14027432137) (lf 13946297033705294348346) (lf 9372080980121890029592)) (node (node (lf 1378133375302656034) (lf 9530343438) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 6241869909) (lf 3383707) (lf 7527109338470707314718)))) (node (node (node (node (lf 2483101701) (lf 9372080983420424912926) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 1098969576328445978) (lf 135802102669479) (lf 135802102669479)) (lf 6376054863) (lf 3408153)) (node (node (lf 114908697043081) (lf 9372026973210245202010) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819226783) (lf 134151559610406) (lf 12819226783) (lf 12819226783)) (lf 9150666052579048063176) (lf 3342675)) (node (node (lf 270361) (lf 17247862834) (lf 270361) (lf 270361)) (lf 99739700883462732043010058) (lf 9298276040562678857908) (lf 3506559)) (node (node (lf 11879686309) (lf 135249057988616) (lf 11879686309) (lf 11879686309)) (lf 1098999269854716100) (lf 114852675792889672658419772) (lf 6862972507520915324956))) (node (node (node (lf 110511187435657) (lf 9371783754641110941742) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 671770) (lf 16711622839) (lf 16711622839)) (lf 1056857) (lf 3260709)) (node (node (lf 5838725145) (lf 88519813513224) (lf 5838725145) (lf 5838725145)) (node (lf 1548473) (lf 7248429106) (lf 1548473) (lf 1548473)) (lf 13429788191944845393964) (lf 3228003)) (node (node (lf 125905692598437) (lf 1319020) (lf 125905692598437) (lf 125905692598437)) (lf 114912724082885) (lf 2039929) (lf 7895891089861657165840)) (node (node (lf 1450159) (lf 1125976880844259340) (lf 1450159) (lf 1450159)) (lf 5973385241) (lf 17114783935) (lf 8043681221830785957916))) (node (node (node (lf 24740957921293) (lf 9150548930943806783542) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 1108019656671526938) (lf 4094124085) (lf 4094124085)) (lf 876611) (lf 3506479)) (node (node (lf 50031738724379) (lf 1107974028549603342) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918762827842) (lf 134153975529546) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 13577380161132188794928) (lf 3178869)) (node (node (lf 1384489) (lf 1126027460996972648) (lf 1384489) (lf 1384489)) (lf 14966972559) (lf 2056315) (lf 6715317487938654404632)) (node (node (lf 7583703081) (lf 9529671694) (lf 7583703081) (lf 7583703081)) (lf 67626341195803) (lf 3252619) (lf 8043555122140730982430))) (node (node (node (lf 43433863553039) (lf 9372026955618059157562) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 137449960325156) (lf 16980091053) (lf 16980091053)) (lf 15638257831) (lf 3547567)) (node (node (lf 1302559) (lf 17248337958) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 137455329034356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1675405039931916340) (lf 3219847)) (node (node (lf 101716168319113) (lf 9127018504) (lf 101716168319113) (lf 101716168319113)) (lf 14027399313) (lf 140204578857147) (lf 6641539521041959993372)) (node (node (lf 64324987412517) (lf 78072574001166) (lf 64324987412517) (lf 64324987412517)) (lf 8389369941) (lf 3244301) (lf 8043618172535514284062)))) (node (node (node (node (lf 4630814725) (lf 9371864816135868874792) (lf 4630814725) (lf 4630814725)) (node (lf 135252279746726) (lf 127550328553498) (lf 135252279746726) (lf 135252279746726)) (lf 8523603999) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 9372081032898448162936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516157) (lf 1098969576328806438) (lf 516157) (lf 516157)) (lf 9150666052579047833768) (lf 3424599)) (node (node (lf 1319065) (lf 13154656324) (lf 1319065) (lf 1319065)) (lf 13826097355) (lf 1684412239320891446) (lf 981863889644314640)) (node (node (lf 12684992653) (lf 74774039117832) (lf 12684992653) (lf 12684992653)) (lf 7986667603) (lf 1153060609606779068) (lf 6863008536317934354460))) (node (node (node (lf 109961364504713) (lf 9371765743541136310324) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622825) (lf 16509747226) (lf 16711622825) (lf 16711622825)) (lf 1827025) (lf 3211559)) (node (node (lf 152837887868952) (lf 1157559253780561928) (lf 152837887868952) (lf 152837887868952)) (node (lf 1515681) (lf 13154009156) (lf 1515681) (lf 1515681)) (lf 16174932143) (lf 3309929)) (node (node (lf 125356406538405) (lf 16375619700) (lf 125356406538405) (lf 125356406538405)) (lf 121509793849485) (lf 113643749955258445950943288) (lf 6862900443329807499280)) (node (node (lf 1433767) (lf 127552744914956) (lf 1433767) (lf 1433767)) (lf 14564384981) (lf 1056893) (lf 8043735265026314502172))) (node (node (node (lf 81000834017453136196747268) (lf 9372062982216054931510) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074925) (lf 11006263332) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3309875)) (node (node (lf 10404224882845128286218) (lf 270362) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11953868503918561476612) (lf 884818) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175145137) (lf 3252619)) (node (node (lf 57727112224777) (lf 135250735710316) (lf 57727112224777) (lf 57727112224777)) (lf 5436465169) (lf 68727732002907) (lf 6862900447727854010392)) (node (node (lf 16174686383) (lf 91268994875406) (lf 16174686383) (lf 16174686383)) (lf 67626072629275) (lf 3318163) (lf 8043591150937750011934))) (node (node (node (lf 95668115996815) (lf 9372081006510169096264) (lf 95668115996815) (lf 95668115996815)) (node (lf 8523341883) (lf 1125990074984054820) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3457353)) (node (node (lf 52228882915343) (lf 1157559255793827878) (lf 52228882915343) (lf 52228882915343)) (node (lf 128106595131529) (lf 1107996566927065162) (lf 128106595131529) (lf 128106595131529)) (lf 139104933028069) (lf 3342715)) (node (node (lf 6789194545579406164104) (lf 7453232278088559411208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1522266157846519874) (lf 1144052860663513274) (lf 7526983236581629083676)) (node (node (lf 134702591025317) (lf 90163309215770) (lf 134702591025317) (lf 134702591025317)) (lf 8389369885) (lf 3211535) (lf 9371783745845017919518)))) (node (node (node (node (lf 40133315338245) (lf 8043618180232095678508) (lf 40133315338245) (lf 40133315338245)) (node (lf 8120639543) (lf 137447141163034) (lf 8120639543) (lf 8120639543)) (lf 14967070879) (lf 3326235)) (node (node (lf 1482909) (lf 137449759055994) (lf 1482909) (lf 1482909)) (node (lf 499761) (lf 15570108466) (lf 499761) (lf 499761)) (lf 8255266891) (lf 3408225)) (node (node (lf 417827) (lf 1157560357318737988) (lf 417827) (lf 417827)) (lf 59928820162635) (lf 136905775308983) (lf 837755297094647836)) (node (node (lf 1433647) (lf 9395453964) (lf 1433647) (lf 1433647)) (lf 135254830153943) (lf 14093889002893577470014) (lf 7379535384781250838556))) (node (node (node (lf 1812045835) (lf 7896044233139708969014) (lf 1812045835) (lf 1812045835)) (node (lf 67624059232307) (lf 134148203888666) (lf 67624059232307) (lf 67624059232307)) (lf 2105565) (lf 3326247)) (node (node (lf 12416393353) (lf 141296640294924) (lf 12416393353) (lf 12416393353)) (node (lf 2105505) (lf 135253084520516) (lf 2105505) (lf 2105505)) (lf 17114456239) (lf 3309933)) (node (node (lf 1324087979945549858) (lf 16778535034) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 990906280989720716) (lf 136905775554793) (lf 8043492064049366286352)) (node (node (lf 12819226791) (lf 137448349712396) (lf 12819226791) (lf 12819226791)) (lf 16711885013) (lf 2105597) (lf 9298140883638609985564))) (node (node (node (lf 94568470151309) (lf 9371864826031473524794) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107757) (lf 107763145932836) (lf 8389107757) (lf 8389107757)) (lf 15638241477) (lf 3359035)) (node (node (lf 33537051025421) (lf 17247862810) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276964864197) (lf 15570141288) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16846348531) (lf 3375481)) (node (node (lf 101716168335525) (lf 1157560360539963508) (lf 101716168335525) (lf 101716168335525)) (lf 7583965201) (lf 69827243630651) (lf 9371765728147973521432)) (node (node (lf 11879653521) (lf 107761669537806) (lf 11879653521) (lf 11879653521)) (lf 122060556427466) (lf 3449251) (lf 8855256897381701435422))) (node (node (node (lf 113261375897743) (lf 9372062994310682837068) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228243487) (lf 107763280150566) (lf 4228243487) (lf 4228243487)) (lf 1621361844068098088) (lf 3342667)) (node (node (lf 104464343359630) (lf 409633) (lf 104464343359630) (lf 104464343359630)) (node (lf 1044953874766045320) (lf 127550597431378) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104664461525) (lf 3473789)) (node (node (lf 12550791341) (lf 74772294025224) (lf 12550791341) (lf 12550791341)) (lf 64327135158341) (lf 2072701) (lf 8043492070646436053020)) (node (node (lf 16443154597) (lf 90165456699418) (lf 16443154597) (lf 16443154597)) (lf 14832804045) (lf 3440913) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 548875) (lf 9298140884738121613342) (lf 548875) (lf 548875)) (node (lf 65424633258023) (lf 882796790993436698) (lf 65424633258023) (lf 65424633258023)) (lf 6376087631) (lf 3277079)) (node (node (lf 82209907429036952849055752) (lf 9372026971011221946454) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 11140743206) (lf 12819325087) (lf 12819325087)) (lf 136905372803241) (lf 3227987)) (node (node (lf 1318945) (lf 17247649842) (lf 1318945) (lf 1318945)) (lf 58829040082955) (lf 9298276040563618382004) (lf 3408255)) (node (node (lf 59926403915789) (lf 127552476479496) (lf 59926403915789) (lf 59926403915789)) (lf 134705007206597) (lf 68727732019261) (lf 6862945485923151052828))) (node (node (node (lf 40134926082057) (lf 7896026214343152943150) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639513) (lf 1098986069003108378) (lf 8120639513) (lf 8120639513)) (lf 778329) (lf 3178789)) (node (node (lf 14295670941) (lf 10805641224) (lf 14295670941) (lf 14295670941)) (node (lf 1564849) (lf 111056177938482) (lf 1564849) (lf 1564849)) (lf 68726792233005) (lf 3539297)) (node (node (lf 10773132748219717271556) (lf 15570575464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 44535388872717) (lf 9372063017957968232630) (lf 1144046255204073507)) (node (node (lf 11142112670088899641358) (lf 9224119711366920847372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8120901719) (lf 17114816735) (lf 9150422815860589019164))) (node (node (node (lf 1155085) (lf 7896134305132256542774) (lf 1155085) (lf 1155085)) (node (lf 16845873339) (lf 1126027458379579418) (lf 16845873339) (lf 16845873339)) (lf 2105553) (lf 3440941)) (node (node (lf 50029859676187) (lf 1157552657113350158) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 13556662346) (lf 1613893) (lf 1613893)) (lf 139653413453998) (lf 3482023)) (node (node (lf 126455515512999) (lf 141302814310504) (lf 126455515512999) (lf 126455515512999)) (lf 14966972619) (lf 9445854497302812229816) (lf 9371864802941729341456)) (node (node (lf 3288703017) (lf 1125976880844521484) (lf 3288703017) (lf 3288703017)) (lf 51133398278171) (lf 3195139) (lf 8043537107742221467678))) (node (node (node (lf 1171471) (lf 9150566947541339553850) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 11006738468) (lf 12685058221) (lf 12685058221)) (lf 1099005867796758692) (lf 3473729)) (node (node (lf 10478164998020239958028) (lf 11007172644) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1646665) (lf 16509747308) (lf 1646665) (lf 1646665)) (lf 66528305913909) (lf 3506553)) (node (node (lf 128104447402121) (lf 78074452492296) (lf 128104447402121) (lf 128104447402121)) (lf 16174948557) (lf 13946306040904549089338) (lf 6198817663272125448220)) (node (node (lf 1378133375436873762) (lf 134149948997646) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 8389369947) (lf 3211529) (lf 7600896314765679738910)))) (node (node (node (node (lf 4630585349) (lf 7896026211044618059816) (lf 4630585349) (lf 4630585349)) (node (lf 104465954168998) (lf 107756703334426) (lf 104465954168998) (lf 104465954168998)) (lf 8523604055) (lf 3424537)) (node (node (lf 7674566190327676371080) (lf 9372081016405773746266) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 17114325167) (lf 135251071254566) (lf 17114325167) (lf 17114325167)) (lf 9150666052579048063144) (lf 3391829)) (node (node (lf 270353) (lf 141303619682354) (lf 270353) (lf 270353)) (lf 99740291233316286277107722) (lf 2023543) (lf 3539327)) (node (node (lf 11879686285) (lf 137448081276936) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 114852675792889672658288700) (lf 8043564128240474112028))) (node (node (node (lf 110512261177481) (lf 9371864819434403758126) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622761) (lf 15570108442) (lf 12416622761) (lf 12416622761)) (lf 106390194915959185433296928) (lf 3309861)) (node (node (lf 5838921753) (lf 1157552656710696968) (lf 5838921753) (lf 5838921753)) (node (lf 1548449) (lf 134148203888690) (lf 1548449) (lf 1548449)) (lf 17114734823) (lf 3260771)) (node (node (lf 125906229502117) (lf 2105452) (lf 125906229502117) (lf 125906229502117)) (lf 114912724082829) (lf 66528440393833) (lf 5829873768000938803216)) (node (node (lf 11879702695) (lf 107761535320076) (lf 11879702695) (lf 11879702695)) (lf 8120901705) (lf 9445881521099733975230) (lf 8043699236229295472668))) (node (node (node (lf 42333143965709) (lf 9298122883533751631926) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 1126034055449444378) (lf 4094124077) (lf 4094124077)) (lf 876579) (lf 3162419)) (node (node (lf 50029859659787) (lf 1125988427059118094) (lf 50029859659787) (lf 50029859659787)) (node (lf 97926090784102505085681668) (lf 135253487173706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13577380161131920359472) (lf 3309941)) (node (node (lf 22542605918217) (lf 1157562558757945448) (lf 22542605918217) (lf 22542605918217)) (lf 999913480378728590) (lf 69827377979499) (lf 6862891440528599253016)) (node (node (lf 7583703057) (lf 78070828711950) (lf 7583703057) (lf 7583703057)) (lf 67626072694859) (lf 3260675) (lf 6862972508620426952734))) (node (node (node (lf 9961448981879765196810) (lf 9372080998813587701818) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228341815) (lf 909817290185850916) (lf 4228341815) (lf 4228341815)) (lf 2023655) (lf 3178821)) (node (node (lf 2080595983) (lf 141298384912422) (lf 2080595983) (lf 2080595983)) (node (lf 114912455598217) (lf 137455463252086) (lf 114912455598217) (lf 114912455598217)) (lf 1675407238955171892) (lf 3244411)) (node (node (lf 128105521160357) (lf 74772293828616) (lf 128105521160357) (lf 128105521160357)) (lf 50033618231379) (lf 140204578660539) (lf 6715326497336932417564)) (node (node (lf 11363716799950966136882) (lf 1098956382189273102) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6241820701) (lf 3260685) (lf 8855274911780210950174)))) (node (node (node (node (lf 1122313) (lf 9372026945722454507560) (lf 1122313) (lf 1122313)) (node (lf 135252682399910) (lf 7248166938) (lf 135252682399910) (lf 135252682399910)) (lf 14967070935) (lf 3244315)) (node (node (lf 1286297) (lf 88520216551438) (lf 1286297) (lf 1286297)) (node (lf 516153) (lf 13153894450) (lf 516153) (lf 516153)) (lf 9150666052578913616040) (lf 3359067)) (node (node (lf 1319057) (lf 17248583748) (lf 1319057) (lf 1319057)) (lf 14631403723) (lf 1684415537855774774) (lf 1116971880478695440)) (node (node (lf 97318390243469) (lf 9224416946743304585224) (lf 97318390243469) (lf 97318390243469)) (lf 12618104422856315822162) (lf 1153060609204125884) (lf 7896026204447548293148))) (node (node (node (lf 109962438312073) (lf 8043618184630142189620) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622809) (lf 16778215450) (lf 16711622809) (lf 16711622809)) (lf 2105567) (lf 3227943)) (node (node (lf 152837888065566) (lf 1125988426656464904) (lf 152837888065566) (lf 152837888065566)) (node (lf 2105529) (lf 127556503011396) (lf 2105529) (lf 2105529)) (lf 17114652879) (lf 3178861)) (node (node (lf 125356406571173) (lf 17248977012) (lf 125356406571173) (lf 125356406571173)) (lf 121509793800333) (lf 113643749955258445950812216) (lf 7379409277394614468624)) (node (node (lf 12819226767) (lf 9396125708) (lf 12819226767) (lf 12819226767)) (lf 14564384969) (lf 1056889) (lf 8043744272225569259548))) (node (node (node (lf 95118293082253) (lf 9372080996614564446262) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074909) (lf 90165456814116) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3326259)) (node (node (lf 10404368998033204142090) (lf 1318938) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 117111747322053) (lf 16375513170) (lf 117111747322053) (lf 117111747322053)) (lf 1153054011328954544) (lf 3277175)) (node (node (lf 89462576903014139050622984) (lf 141303753916524) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7583965261) (lf 68727732002875) (lf 7379409281792660979736)) (node (node (lf 11879686313) (lf 747675608972312590) (lf 11879686313) (lf 11879686313)) (lf 104576584825608357357895706) (lf 3326211) (lf 6863008537417445982238))) (node (node (node (lf 113260302041231) (lf 9371900864724097204300) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228309039) (lf 1125990074984267812) (lf 4228309039) (lf 4228309039)) (lf 66528037642313) (lf 3244363)) (node (node (lf 4228112399) (lf 1157560355305472038) (lf 4228112399) (lf 4228112399)) (node (lf 128107668906121) (lf 1126010965704982602) (lf 128107668906121) (lf 128107668906121)) (lf 139104933028053) (lf 3391869)) (node (node (lf 8560118009301034123428) (lf 747672310437429256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1744981) (lf 1144052860663316666) (lf 7600770212876601507868)) (node (node (lf 16443187381) (lf 882795691481792538) (lf 16443187381) (lf 16443187381)) (lf 14832853205) (lf 3244303) (lf 8043681222930297585694)))) (node (node (node (node (lf 22541666164741) (lf 9371864818334892130348) (lf 22541666164741) (lf 22541666164741)) (node (lf 3825639449) (lf 13153894426) (lf 3825639449) (lf 3825639449)) (lf 14967038159) (lf 3375389)) (node (node (lf 1745053) (lf 1157502079175065608) (lf 1745053) (lf 1745053)) (node (lf 466993) (lf 884786) (lf 466993) (lf 466993)) (lf 68727060930667) (lf 3440993)) (node (node (lf 1351717) (lf 1126007669787672644) (lf 1351717) (lf 1351717)) (lf 59928551710789) (lf 135805995245751) (lf 837756396606275614)) (node (node (lf 26941189316623) (lf 76971317084172) (lf 26941189316623) (lf 26941189316623)) (lf 16510550231) (lf 115457138711704186634616894) (lf 7600896313666168111132))) (node (node (node (lf 5033271307) (lf 8043618185729653817398) (lf 5033271307) (lf 5033271307)) (node (lf 67624059232283) (lf 137447141425178) (lf 67624059232283) (lf 67624059232283)) (lf 1810593) (lf 3424553)) (node (node (lf 14563877001) (lf 1157559254048997388) (lf 14563877001) (lf 14563877001)) (node (lf 9445588753034933305504) (lf 137452107808836) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654084739278) (lf 3342701)) (node (node (lf 1324087980348203042) (lf 17249026170) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1695823) (lf 136905775554777) (lf 6715371526736136437776)) (node (node (lf 3288719405) (lf 909804096046317580) (lf 3288719405) (lf 3288719405)) (lf 16711885001) (lf 2105593) (lf 9371927859933582409756))) (node (node (node (lf 112160656195725) (lf 8043708259921224646714) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107741) (lf 882795692421578788) (lf 8389107741) (lf 8389107741)) (lf 15638241445) (lf 3350935)) (node (node (lf 51129237069837) (lf 141303619682330) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 134155988795496) (lf 116561924391109) (lf 116561924391109)) (lf 137455464251635) (lf 3408249)) (node (node (lf 92919941079177) (lf 1157562559697469558) (lf 92919941079177) (lf 92919941079177)) (lf 14027448525) (lf 69827243499579) (lf 8043618169236979400728)) (node (node (lf 32439284441139) (lf 111060204470286) (lf 32439284441139) (lf 32439284441139)) (lf 137453853442267) (lf 3482023) (lf 9297978755151535980574))) (node (node (node (lf 1187857) (lf 9372081008709192351820) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 882796793678037030) (lf 8523341871) (lf 8523341871)) (lf 132506789404873) (lf 3391821)) (node (node (lf 122056529404046) (lf 1318962) (lf 122056529404046) (lf 122056529404046)) (node (lf 8560262142083443753096) (lf 1108013059601662034) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104664461493) (lf 3506557)) (node (node (lf 1425580) (lf 1125974681821003784) (lf 1425580) (lf 1425580)) (lf 12544308438262711230546) (lf 68727732084845) (lf 8855148809891132719132)) (node (node (lf 1098981675520925860) (lf 90167201529882) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16980353237) (lf 3457297) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 1161964990027087876) (lf 9371927861033094037534) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 7986405427) (lf 11140382746) (lf 7986405427) (lf 7986405427)) (lf 8523604059) (lf 3293463)) (node (node (lf 79724190736521) (lf 9372081014206750490710) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 127554489745446) (lf 17114325179) (lf 17114325179)) (lf 132506789159081) (lf 3277139)) (node (node (lf 270367) (lf 127554154201138) (lf 270367) (lf 270367)) (lf 58829979607051) (lf 9150688575524852891828) (lf 3441023)) (node (node (lf 11068316686594672459788) (lf 9127690248) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14832804037) (lf 68727329366109) (lf 8043537106642709839900))) (node (node (node (lf 9740205152083120300036) (lf 8043618181331607306286) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416639157) (lf 1126007667169984538) (lf 12416639157) (lf 12416639157)) (lf 778321) (lf 3195173)) (node (node (lf 116560313417880) (lf 17248092168) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564833) (lf 1044946171204288562) (lf 1564833) (lf 1564833)) (lf 13429788193594314408012) (lf 3162467)) (node (node (lf 10773132750418740527108) (lf 15570313320) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 59928551661581) (lf 9372063017957162926262) (lf 5829855753602429288464)) (node (node (lf 11879702695) (lf 9395650572) (lf 11879702695) (lf 11879702695)) (lf 5973401625) (lf 17114816703) (lf 9297996768450533867548))) (node (node (node (lf 15944059559941) (lf 9371900852629469298742) (lf 15944059559941) (lf 15944059559941)) (node (lf 16845889723) (lf 134148204101658) (lf 16845889723) (lf 16845889723)) (lf 1712289) (lf 3359023)) (node (node (lf 32437539397643) (lf 88520216379406) (lf 32437539397643) (lf 32437539397643)) (node (lf 46734412161093) (lf 127556905664586) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 3506545)) (node (node (lf 126456052383911) (lf 1157559260223012968) (lf 126456052383911) (lf 126456052383911)) (lf 122609439694991) (lf 9445854497302006923448) (lf 9372026932528314974224)) (node (node (lf 7583703085) (lf 1098955282677858316) (lf 7583703085) (lf 7583703085)) (lf 67626206978075) (lf 3219847) (lf 6715389548831227346974))) (node (node (node (lf 25840603766799) (lf 9298140900131284402234) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 134151425392676) (lf 16980091061) (lf 16980091061)) (lf 1908967) (lf 3506497)) (node (node (lf 12684861581) (lf 141298384650278) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874309) (lf 16778215532) (lf 57729796874309) (lf 57729796874309)) (lf 68727329169461) (lf 3539321)) (node (node (lf 97318121808009) (lf 639585921125171208) (lf 97318121808009) (lf 97318121808009)) (lf 14027432081) (lf 140204713140467) (lf 6346391615862070296604)) (node (node (lf 1482805) (lf 135249460641806) (lf 1482805) (lf 1482805)) (lf 6241869853) (lf 3293449) (lf 7822257243650597011486)))) (node (node (node (node (lf 2483134469) (lf 9371765736944066543656) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974287311014) (lf 409626) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523604047) (lf 3473689)) (node (node (lf 7674638256168252850316) (lf 9372063014101892137072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 137450094542886) (lf 17114325151) (lf 17114325151)) (lf 8855486620552901755048) (lf 3424597)) (node (node (lf 1319071) (lf 141303753916466) (lf 1319071) (lf 1319071)) (lf 99740291233317385788735498) (lf 69827109511255) (lf 711647910458277904)) (node (node (lf 12684992677) (lf 909801897023062024) (lf 12684992677) (lf 12684992677)) (lf 5973401683) (lf 114852675792889672121417788) (lf 6862999529118679597084))) (node (node (node (lf 110512261243017) (lf 9372026949020989390894) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622837) (lf 884762) (lf 16711622837) (lf 16711622837)) (lf 1827037) (lf 3326245)) (node (node (lf 5838921759) (lf 88519813726216) (lf 5838921759) (lf 5838921759)) (node (lf 2105533) (lf 137447141425202) (lf 2105533) (lf 2105533)) (lf 17114734799) (lf 3309923)) (node (node (lf 98967590600869) (lf 16375513121) (lf 98967590600869) (lf 98967590600869)) (lf 121509793849541) (lf 66528440393817) (lf 6862891436130552741904)) (node (node (lf 12819226791) (lf 111060070252556) (lf 12819226791) (lf 12819226791)) (lf 5973286937) (lf 2105473) (lf 9371864809538799108124))) (node (node (node (lf 42333143932933) (lf 9372026953419035902006) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094124061) (lf 91270471270436) (lf 4094124061) (lf 4094124061)) (lf 194620672196642) (lf 3195187)) (node (node (lf 50031738740763) (lf 141298384551962) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953832472922519257092) (lf 137452510462026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 111225898279994892218925104) (lf 3342709)) (node (node (lf 57727112241189) (lf 134151224066156) (lf 57727112241189) (lf 57727112241189)) (lf 5436465229) (lf 69827377979483) (lf 7895909108658213191704)) (node (node (lf 11879702701) (lf 90169483231246) (lf 11879702701) (lf 11879702701)) (lf 50033349713947) (lf 3285391) (lf 8043564129339985739806))) (node (node (node (lf 9961593097067841052682) (lf 9371864833728054919240) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4228341807) (lf 909817291930681380) (lf 4228341807) (lf 4228341807)) (lf 1892519) (lf 3293509)) (node (node (lf 4228112411) (lf 1157552658723962918) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906181) (lf 1044946171204354122) (lf 128107668906181) (lf 128107668906181)) (lf 139104664576213) (lf 3277179)) (node (node (lf 128104447385737) (lf 7231871349203642138632) (lf 128104447385737) (lf 128104447385737)) (lf 1522263958689046594) (lf 138005018534075) (lf 6862900449926877265948)) (node (node (lf 11363716799950966136868) (lf 1125977980356149262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8389369933) (lf 3293453) (lf 9150422816960100646942)))) (node (node (node (node (lf 13745036271621) (lf 7896026213243641315372) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655861) (lf 134148203626522) (lf 3825655861) (lf 3825655861)) (lf 14967070927) (lf 3277083)) (node (node (lf 1482905) (lf 141302814277665) (lf 1482905) (lf 1482905)) (node (lf 516145) (lf 13556596786) (lf 516145) (lf 516145)) (lf 8255283307) (lf 3318163)) (node (node (lf 303139) (lf 1157552660737228868) (lf 303139) (lf 303139)) (lf 14631420107) (lf 140204444672215) (lf 1143993478645571600)) (node (node (lf 103915460010125) (lf 9224470989938833129480) (lf 103915460010125) (lf 103915460010125)) (lf 135254830153943) (lf 2089087) (lf 8043600157037493141532))) (node (node (node (lf 900812294652559497) (lf 9371864822732938641460) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1531963) (lf 127550328815642) (lf 1531963) (lf 1531963)) (lf 1826977) (lf 3260711)) (node (node (lf 1253401) (lf 10805673996) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 13154222148) (lf 1450145) (lf 1450145)) (lf 17114652847) (lf 3244397)) (node (node (lf 1368103) (lf 16510099574) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 113643749955258445145505848) (lf 7526983229984559317008)) (node (node (lf 1564847) (lf 134149814779916) (lf 1564847) (lf 1564847)) (lf 16711885015) (lf 1056881) (lf 8855419025868775440412))) (node (node (node (lf 112711552868493) (lf 8043681238323460374586) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 1044925280483164196) (lf 8389107765) (lf 8389107765)) (lf 16242229476) (lf 3391797)) (node (node (lf 10404369013426501148682) (lf 2105370) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125907840344261) (lf 16509747282) (lf 125907840344261) (lf 125907840344261)) (lf 16577896691) (lf 3309943)) (node (node (lf 89464347826477860678565896) (lf 137449758998636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7583965257) (lf 68727731871803) (lf 8043492068447412797464)) (node (node (lf 11879686289) (lf 9529868302) (lf 11879686289) (lf 11879686289)) (lf 138003542139083) (lf 3350935) (lf 7896026205547059920926))) (node (node (node (lf 113261375783055) (lf 9371909871923351961676) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228309023) (lf 11140481062) (lf 4228309023) (lf 4228309023)) (lf 66528037642281) (lf 3260747)) (node (node (lf 6375596047) (lf 1157562554328760358) (lf 6375596047) (lf 6375596047)) (node (lf 1044953874766045380) (lf 9076843030437243453514) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 139104933028021) (lf 3416479)) (node (node (lf 8560118009301034123400) (lf 747672312182259720) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 64327403610195) (lf 1135045111048782010) (lf 7822131141761518780444)) (node (node (lf 12685058213) (lf 11006148634) (lf 12685058213) (lf 12685058213)) (lf 14832853197) (lf 3293455) (lf 8043699237328807100446)))) (node (node (node (node (lf 40133852209157) (lf 9372026947921477763116) (lf 40133852209157) (lf 40133852209157)) (node (lf 8120639541) (lf 107757643005978) (lf 8120639541) (lf 8120639541)) (lf 14966972575) (lf 3391773)) (node (node (lf 1745077) (lf 88519813054472) (lf 1745077) (lf 1745077)) (node (lf 1056825) (lf 16375513138) (lf 1056825) (lf 1056825)) (lf 68727060930637) (lf 3473761)) (node (node (lf 29139809902597) (lf 13557309514) (lf 29139809902597) (lf 29139809902597)) (lf 42336231399437) (lf 135805189939383) (lf 981871586225709086)) (node (node (lf 34637770711055) (lf 90169349013516) (lf 34637770711055) (lf 34637770711055)) (lf 16510599383) (lf 14093889002893577273406) (lf 7822257242551085383708))) (node (node (node (lf 1812062219) (lf 9371846809433940754486) (lf 1812062219) (lf 1812062219)) (node (lf 67624193450011) (lf 127550597431322) (lf 67624193450011) (lf 67624193450011)) (lf 1777873) (lf 3457321)) (node (node (lf 14564139161) (lf 10805690382) (lf 14564139161) (lf 14564139161)) (node (lf 565315) (lf 107759387951172) (lf 565315) (lf 565315)) (lf 139654084739246) (lf 3285391)) (node (node (lf 100617059377319) (lf 1157560357721391178) (lf 100617059377319) (lf 100617059377319)) (lf 44535523139599) (lf 136905775554745) (lf 7896026197850478526480)) (node (node (lf 3288719401) (lf 9224281840953506480140) (lf 3288719401) (lf 3288719401)) (lf 14564270233) (lf 2105585) (lf 9372026939125384740892))) (node (node (node (lf 112161729937549) (lf 8043735281518988918842) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107381) (lf 111061680865316) (lf 12685107381) (lf 12685107381)) (lf 16443547845) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 747687708901818404) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125358017413317) (lf 135255500439656) (lf 125358017413317) (lf 125358017413317)) (lf 2007157) (lf 3424633)) (node (node (lf 128104447402149) (lf 76974940848136) (lf 128104447402149) (lf 128104447402149)) (lf 14027448521) (lf 67627146502203) (lf 9371864807339775852568)) (node (node (lf 11289668611578937106466) (lf 9530130446) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 137453719216330) (lf 3514795) (lf 9371765731446508404766))) (node (node (node (lf 9346855575561) (lf 9372026966613175435342) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 9076680881059448520742) (lf 8523341855) (lf 8523341855)) (lf 128108608430249) (lf 3457357)) (node (node (lf 122058542678175) (lf 1056818) (lf 122058542678175) (lf 122058542678175)) (node (lf 1663051) (lf 137447141638226) (lf 1663051) (lf 1663051)) (lf 139104664330421) (lf 3539325)) (node (node (lf 1523884) (lf 107761266884616) (lf 1523884) (lf 1523884)) (lf 12544308438262711230532) (lf 68727732084829) (lf 9150296715071022415900)) (node (node (lf 1499191) (lf 1098968476816801818) (lf 1499191) (lf 1499191)) (lf 16980353229) (lf 3490065) (lf 8043744273325080887326))))))
set_option maxRecDepth 524288 in
private def p20840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1416a884709c20ea41f58bc908e614e436e85d90d1a0dfa5e4c8b1002a2ef6222844105f522ce0d98148916316e42de88530b7e213c2dd8855088a110415c82b5179211cc23b880f177a22c417e81790942127c2318819108604a416a88330a16138c4594bbd8b7216fc42785bd10a62f2423b880f0b7621542d78bcd005e00b43ad874102160d6c5de8843093e2f3c02280850bfe177c36384ca979f16e42df884f0b76215424f88bb009a2f5a5dec5b90b7e213c2de8853179211dc407802d0e8200bc3ad8bcf179a111421d8bd106760b5416b8bd5177a20640258bd7976a1e625dec5b90b7e213c2de885308ee203c2dd82b9055e06645de81290a152f562dd85b910aa16f4429884709c216fc42782b9055e22ec45e84a10a162e1c40c4bd18b7216fc427835b0b7a214c1d8810b008a2f2e0428b4d8bf6176c30680b881f316ec2dc88550b5e10d415d82a907e6097421682a101f22d325e4c5b90b7e213c2dd8855088a10ec49684a1093e20644218bd317a22f2c19d804500ae01643a08799021a07341f9825d179217e42ec861f01c92f4e2dc85bd10a6110415a8225179e2dbc3ad4bd18b7216f44298847075216ec42a84e10b7e213c496849f1086128440c85af05720abc29c86df0bb617ec5e888ad177e22cc3a08459039a142c2808bc908aa0664094848c97a316e42de8853108e0ea42dd885509c216bc29c86e30bba18fc36f85db0bf616fc427892d093e210c2508819088a10ec15c82af179a2f2419d819905ae0bcc08e894702ae142c094880e9793011402b8741021a2f225e7c223044a203c017875a979b072c0e6880f005a1d025e5c5b90b7e213c2dd885505aa210c24f88b105e625125e4c35b01092f1e12e83f30a7216445e2c6dd17871bdc37a4bc181461d6a5dfc44505760ae402b80928cdf1a5c3374bbd8b7616e442a85bd10a6211c27089348c2717843094bbb83f6140a5dcc3f301c92ede227866d0dd21a9a5dac43b05760abc0744bb3855e0aa4272824897630dcc5d7c0070d0e1afc2e64bad88da12f25d5c5bf0b7616e425e84550ae509d60ea812902e5086e1d285b5043609d428882a10a6e2e6433146438c8603925d4c2a9086a04025cbc42d172e0dfa5d3c42d0b3a2e3c34c4b9182220fe45c84ba58cae07ba5d1c46302652e7e22e81329723105c22444d586be105c5cf8b9108920c441dc82e286d316fc1b484d4974316fc26a4b9f87ea0fdc1714b9d8cc20a825c8c35f0699149e5c882a08a4b149422a8526973717843524b998bb61b7a321c42d0c3e1bdc34d41878542061c33086f70c851006088840100b203a25cbc69b172b1bdc34646a18bbe1a842164701885a1a642f187010b412e4e218834c9723197c5c7c7030e01180e375860294e729cc1e78a70971b0ef42a346158da618525c5c45b05c12e261c481fc970f04a40cc4b85891215225c1c28103012e060898b6f08820af25bfc0e503de18845bec6e10cb12dee26d845696f3136422b4b77825209940fe4b7588d6115a07dc10f01f52dce1ff859496e307c40ad813296a72d4c30140c182260efc0604b6f822603025b6c10f050a03ea5b5c57d16d118ce5a986328ceb19d43424b698002035c2b186190d2e1bc25b3c25d16c12d9623684568c6b01c431a86d30be92d8e2d1846d0a51196e381865a8b4316c42d04b618b660fcc5afc2a101ca19845aec6f70c3d2d6e2db84cd05421b0c362866496b3000c00080d70c2e173c33b830e911b1a14418c6d30dd91b360c8805a8d13118422b45d38d1213b42e986cc8d6b1ba435a482d83f604d2354cb3b02711816354844e8abf18dc2adc6bf0c0915562df85bb0b7220c4417849f1059154e22282bb0572015c047454d8b7616e42a685550ab6157c446454d8b7616e42a688690aa621b22a6c5590a9a219a2e4c5c9000d2d5e58b861496ab03ac06b463b800e17462e985d08baf175c31d44e5826e139426d885188da21422f9c6eb0be52cc60cd82030b8f04642e3813c89cb24042df85bb0b7213942ba8571046e115425f819b127204641028b3116551396480813705520ad410783c3124624e41028b55023216ec2dc82370ae613640c089350336139409e85cf0c6d2d56102811907262ce25a9c6eb0d0519d6369867496a30b4c2e0c66d0b8617040034b4f832204d2595c11916552d3607f87de9697173c594462f8bae18ba5a4c33105c50dc61618370968f2c2c3404b09800e2c240934b458586138c27081e3166e0dc25a1c6970d112cfe59f844e9683113c1b88b3f8d5a2cf635f868689cb0b0c2de85bb0ca21a1c0f084e506e12cee22786330dd61aa259cc2c306e6079459bc6890d2e194a59ac14f02752cce08c8205163b113c58e81e490a316f42dc82b50552083429144e589ca139c42845c78c66171c32781e483bf04640ef8b31827a2cbe583864e965b078432785c70c6604ea595c20503c92ca6356844e964f1934312c6e90c492c965918b1d089d2c8e0f581e28bd31ba42f44b21858212645874b1f83c62c763568b1b8d7e194258cc30d000e19d458bc6d30b912c56043807696272c3418746798d2e19e2588c2c1063a0c32587c30d161b172c33a4b0b8dd219b2584c6250dd217022e5c5cb0d571aac2274b078dd618ca582c5bf0b7206cc25f4b03823204f2580c11b03c1) (ReplayFast.packedGroup 6 0x16fc43c80550a0903d62dc85bb10fa16fc43c80f50252207425081fb12a103d62dc88370b7a16e443d821f0b7621f412b85bf10f20d6c0e6810d025a011408e85af086a0aec15481ef0cae17642fc866101020a8403280f502061fe2096c11d0b7a16e443d85bf10f204b423a847710de204c0f08745058e04342c28129106e16f42dc887b043e16ec43e82570b7e21e423b881308ea21bc0f786570bb2182c2e18015005e1d7c1d880b88b8711cc5de4585858e16e42df88790b7621f4282c81d09422544249c46110590b1e2dc85bd10f616fc43c812d08ea21bc23b881303c21d142dd887d09c6138441b88750252207403182c683c3111415d82b9005a024a096c5bd0b7221ec2dd887d0b7e21e424988370b8604b40948585103a1ebc2508951014a138443a412d825a133c2dc849308ba1c8439185bd10f616ec43e85bf10f212342348505056a0aa410780590bf60784478820512a90786270849d0afa113c35685cf0ca223d40f088ec8ca30814272895c8bf7242c473857d09ca2442282c12d0b7e11742de848d0b86141448645c38b72124c0fd88368b0b16e42498837025a16ec43e85bf10f2111415d82b9025205bc40e809300c61d12267c45d0b7e16f4235815f0919124e096845d0b7a16e443d85bb10fa16fc15a82a903ce138c24989510a06242c22a84d7091a25540af8495899e23c2249c5bd0b7216ec43e81e7025a117439087230b7e21e422282bb05720ad4154849d0926140c22a84d7091a05bc0af8093041e1d1402c810d039a113c0f385bb0b7a02842dc85bf10f221f4250881d04ae1c8c43d8441086a1ab42e78687092a077442d817b0aaa086c285c39710ed12561ba890f092a2412282c2b5055211ac23488f312b6133e107820500b1124e2de85b910f616ec43e82eb89c624d2096c5bd0b7221ec2dd887d0b7e21e44a284a1103a0bac230812d128e138c41b42eb8b7216fc43c85bb10fa251424e87210e4616f443d82eb128e138c2be84e1129a124c26d8943121225245a581e18ca21a1c0f084958a220dba249c5bb0b7215cc11b844f163e2422175c5bb0b7a0bac5dd43558d4e113a175c4df0b7216ec43e89451172047439185bd10f613644a681fb0b0a20dc050838906ea087c4a185af122e004416981ef0cda195c2e185d90d021b741b783a50a710b1e05287ae853716f42dc887b0b7621f427184e1106e21d405280a30f5e1d7c08483f304ba03941d882250172071e30f86f70c1503e62ee86c280c703640c184a10096018c45d40f38b7e16f42dd85b91126223c410849f00ae21ea071c49508a2124a050c50b08a6141202cc5b90b7e213c14d883f06ae16f442984750b7621540718819094216bc0e384cf0d86177434f866500b22544271883301421d6c112810b01e60eb405280f90f31038e2dc80f30b7a214c2dd8855179216e42de885301421d6c11280590b7e213c14d883f08ea0eb41ab85bb10aa16bc222843b12a214e424f86e31086177433980e305d60b1c162833a81c716e4050875b053620fc00a8023177e1d02050c0f30b7216fc42785bd10a60a6c41f8475075a16ec42a85af05720abc2fd835501460284419879904ae087c29c80e30dba06642ec811d17490d5607985b90b7a214c2dd835510a917ee02c80f30b7216fc42785bd10a616ec42a8819094225441aac4e306a9016607985b90b7e213c2de8853053620fc23a83570b7621542d784df00b2116424584550a0617ec40c81c70942096c26786c10bb21bd42c883f3014a1e622fdc05908b216f42dd85bf0536122c22a850308d6125426f80f30b720ae415a82af04ea04a400a819917820b1e02285b90b7e213c2de8853053620fc23a83ad06ae16bc11285390dbe176c071810b0bf61e6402a8741039a0212071c0450b7216fc42785bd10a60a6c41f8475075a16ec42a85af178e038c24f874100ae210a02cc4df01e616e42df884f0b7a214c14d883f08ea0eb42dd8855088a10ec4a284a1093e206442182c70676011402b80590e821e640718225043e1d6c1aac0a310650b1e1c480f38b7216fc42785bd10a60a6c41f84750b76215442384e101e60b845c5845f128d03ce2dd85b910aa16f4429884709c216fc427829b107e11d4222843b056a0b1c421833b008a19f41aa89510942206402b80590e821e640798223043e203c5bb88328cfb10ec22285b90b7621542df884f053620fc1638843067601142de885308ea2514250881900ae01643a0879901e6089410f875b012e20ca1aac5bf0b7a16ec22c850108aa122a163c49f058e246214dc5b90b7a214c2df884f0b7621542228441116200543468843093e0a6c42384e112a20be4194c45f05c50a6e22288b1002a110417d84730fbe0b142dc85bf109e1a3442183550b76215424f83ef0b7a214c2d78ba9008a0ca433e867f0bb2177436086fb099e0a6c2c88bc989c6027c4194ba98b721a3442188b1002a111415d82b901262f3c3a047df91620054222844105f11a364588015088a110434682f881c716ec2dc885504ba0fcc2df884f06b6073408685bd10a616bc15d80e281e716ec2dc885504ba0fcc2df884f06b6073408685bd10a616bc15d84e10752038e29c86dd0dbe17642ed861f0bf61a740718081085a03cc0328ba90fbd1a362dc85bb10aa2f4c2de88530b5e)) (q (ReplayFast.packedGroup 6 0x2762dc85bd0b7e223c04b8761044a0ec42d785bb1122009441c84e30a6620240548059056a0aa4108850d0a6a1b742ec86f50cae095c15781ed0652027446e888107d616342a582410a21009628585bf0b7a0ad415780a5004a133c235848d03f900960528445004a11040aa82fa830f1b1431f4155830e00540aa825b08be02940e1c1910261061e0528025088a110417b41558b7216fc05288150a1604dc2de888f012e1d8411283b102160ad415781fd023a02e430781910bba207c31f81c502a9009604b8035004902962dc85bf056a02945bb881f055e07f408e85331012025c3b081870a0902962dc85bf0a6620242de888f012e1d8411283b1021616ec44885af05720ad415484df03f600b412d80a900b2084428684d70a6a070c36e80150bb205e422c80a50f7e0fcc1f7425b8b7216fc2998809012e1d842de85bb056a0aa422f81cb0a02135c1088504830f16ec2dc85bf1122096c29988090a1616f444780970ec2089408580450b5e04fc417827b037a061a2c2c6e10c19123622c848c8aab198c1504533886a0aec15480fe8a230924435450b8b7216fc04b87610b7e16e421a82bb056a0aa407f820d1012141605480588947042c5e544958b7616e42df88910b7a223c27084e31102028c41c4097808a0aec2dd85b90b7e22442de888f0b5e10ec21a82a90132025c04a80ff110220e405087bf10120fac2708257113203cc46e8623018a177c44586fd08f30f742a5858c87df111421d861f01e6011419d41c3844a14d405c86e503431a8c30840f384ba0392071c5df0216184405c40df8bba17f2016c92d005a16ec2de80a103f60b1c071801500aa16e421a82bb05720abc15480f5030606641948097008a017407f80f308f2041c0e1849f03421d8c3e088830756089405c83f10c1a141406f41c38b7e16ec2dc889111021efc3b083ef0752097411280b9038e03920d0c10700aa03d42dd85b9093e1d8c3e088830756089405c80c30c1221b42f18bb302f6191c2aa81c304f6068223cc5bf0b7616e4405849f10110d5e32782f98dd61b42175c241163903a62e68006805b0b1c07180550b7e16f42dd85b9088a110417582f708b203a417c84d708d2148c28180a5091a07fc0f381fb029600b41ab80f511e2242c1d2c11916590d5e15c82af00ba066217cc459058e038c0748055088210d415a82a905f10bae16380e300aa16f42dd8441086a0ad4154809f05d611841d6850302ba135c17cc20f072e11e402c89390b7e16f42dc83a485d7015417580f512590bae16380e300aa027c1ab845908a611442de85bb0b72110421a82b9056a0aa404c8399006a14840ba821100b205240bd857305d60be418e892c86af0b1c02a85bd0b760ad4154850309ae1364496821100b20bac18e82f991f2081c48d42eb887610d41ee8315092a240a071c05501c624541ab8441088a0be41754357914e0ba449442eb86ae24b2071c441088a0be42df85bd0b761164071848b05d611545dd43578b7e16ec2dc8873093e21c207ac5bf0b7616e407a83571121125621d8435056a0aa41ee8211062a0164103893e88f3242c4aa82b5055212521d6c46102650e961d2849f111e144444243a58b7a16ec2dc88930a22221a052c5bd0b76140c052850086af128c41140f58b7e16e407a40258b7e16f407185b9111e1d8440a887108f20094456429b921e080c47a40f5893e129440f4055853603d426f8063008a015423985bd0b7221ec2dd887d0b5e110421a82bb055203fc3fc810706521ebc1f9825d01ca187c2ec86dd0a7214cc1d2850d0a150ca62de85bb013a026c05042eb8b7e16f4222844105720ad40b982f908d6122a163c38906510a6e2dc85bd10f6089410f875f012e20da07ac5bd0b7221ec2dd887d01ea0ad415781fd05d620da0e5c2b5055e2e22096c2f305bd03a62df85bd08d60594246406381ea16e42dd887d0b7e21e421d82bb05720abc0cc881d025a1d1403180e90f5d04b607a85bf0b7221e42dd887d055e0ae40cc881d09420154222843505760aa4049808f176a1ebc46d80ff0ff2030c42d8bb311e211ac0b281b1028903de2f0860080ab16f42dc887b0b7e21e407b881308ee225c0e58223055e0ae407a812d033201142dd887d086a0aec15488d901fe1fe40778b670f5e015404a874500621d7c01088ac81ef16f42dc887b0b7e21e409680f505720ad40bc82c710de11d444b8357075a0abc0cc80450b7621f42d7843505760aa414d8097013e026c01988750f5e03fc04383ed04ba190c3fc80f711890a6e07a82af057204b40cc8045056a05e400a829b0b7a16e443d85bf10f20b1c4378475128e225c1d685bb10fa16bc41b80a104ae087c29c86dd013a17643d7861f17710b1e15782b901ea06642dc8045002a16f443d85bf10f200b401787450ebe04340e6835b010a0ec41128b4c825b03d42dc85bd10f616ec43e85bf10f20ae415a881d0942251423a847710de204c0bc802d0e8a018c3d7805f176903d62dc85bd10f616ec43e85bf10f203d44098477025a207409884a108ba2512096c191025903d609685b90b7a21ec2dd887d01ea138c270883710ea04a4052806081eb04b4022811d0b7a16e443d85bb10fa03d43a282c70f5e01841f9825d025220dc10f810916fd14163708620858f04b42dc85bb10fa) (ReplayFast.packedGroup 6 0x4e608c81388a9316f45c643a9822a0ea219bc115066d03d608680f484eb08b413a45478b762dca2a2c22d16ed024e08a8092811b04540464091822a024207fc10f01fd142e2dd859489df16f42a444e58b7a151a25cc5bd0a8903f608780fc8203043c08044458b7216b2200c5bb0b2509a6134840088831b8431e443b854210b45cd8668886b197c15043f1854219ac334405f810e017a1cbc11916690bae01f83f085af010c15ac31d16410abe3818646855308dc0c1817e8537046c59c413d83620522047c14f00ab046c14d402580aa10d458285bd0b7610ec15782a9004a04f407082b511ce233c47688f30236214426d824911ee0f7404742b58b7a16ec21d8435023213945d983dd127a240446b89351246023e12083d110ca2d144334025888a16e402a85bf097a10d425f81b9069a2c142de85bb027a023c47388ed0236009426d85230a4215c42b981ff071a0f0c11b8b38804b239c08d88ed119e23bc2de85bb088a110421d8435055e0aa412488f707ba09041e88315004a21944338475168a215c47982f7056a0b5426b8500811f04f42de85b9087610d408c84e517660f7449e854d0b5e023c17542bb841a149214dc1eb024104f602a8b050b7216fc25e833d097e066c0dc829b11d6046446088d7007e03b431a813c85731a5c2fb42b5888a110416b82f6820714b4289408f871a07fc29240638d7e1b5202cc6bf0ddd01562378063011e0aa415a820f088210d41cb850b00ca0aec14d810309de016428580650b7e16ec4128849109a1f5c25c884500d21cfc15c817f175620ec2a9855100aa210215cc8250b7621342df8849046e05ec40b84a11216171c478408f88ce13bc2858065086a0aec15481030536066c0be82b5041e11041cb85bf0b7a111415c85cd1092212c047819102ea172c49445cd8e7e019c3eb45cb88ee2032285c46f0a15079608d81e4804b16fc2dd802511121544431450b8a16139447545c38b961bb2175c90112460b0c49e82eb11ad16be49182c3127a235c1e884fa8b23046c58e40638b7a16e4220843500c514ce09e851f800e174431c451d82360baa288c44f000e1744357450b8552230415781b904920602277c4ef127114160cd85c680c7018c1cc852489df0e4c491429b89de0a6c10388e689f72cfc1b944ef84120a6a267cb3b02751336358844e892b114416f448d82321aa223cc06900d61f3a1f8c0ed00e2001c58b85f487df042411080b887ab13bc27d84568753075c047437d86c60fdc22443518b6e133219bc36b011d0ca62dd822f09ee1512192c25d0b1d04b622d812c84b710bc219833884470ed420e835f08910396086804d07e203920f7c00716ae034a0f0c1b10301072e1118156838f0cc402e41558d4617fa07ac1cd06b60202070c4d708b211a422b409f8d46188a04ec4d708ad026622f8456805700ac3de87a9019e1e0a015c02b0fe603144344055893e2562016c2d5067500ae06580c3100d00962dc85bf004a00ac5da87be805700942dd85b90b7e22442de888f088a0aec15c82b5055e0aa404c809317021d1c3b0802b00aa013444e8021102a00b445e84e31072027407a88ba813b0ae41578b8680571114012802b08760ce204cc5bb0b7216fc448825d07e616f44478015013e22040e3809d0ec20ec404c409d838e00ac2dd85b90b7e224412e83f3021200942de888f0b5e111421d82b9055e1254051883901c2188431185db0bbe196437e809d0b2204740cc8154838f00ac2df85b9087610d415d82a9038d027e01585b90b7e10ec21a82bb0552027c0e3c0ff101203141ed888a813f16e42de85bf111e0ea42dd889109c200ac12e83f3021200942d784450876038431086230bb6177c34786fd06fe1644162833700aa00b419388bc8133042411280b9038e0382031c2b505520834238821080570bfc2df85b90056222c2dc85bf055210d415d80ff1012102406285bb112209741f98109055e038430e85e30d2a0f542a585570a2100ae2dd85b90b7e224412e83f3021200ac0318761092a038446e86230bbe1bf40f740638b7216fc1548435057603fc40485bb088210ec05580a9110a016403183dd073614742b940638b7216fc1548435057603fc40480a9015616f444783b100560f0c2dd889104ba0fcc0848725046e018c44084e101c2188446885db16721a3c1be40638b7216fc1548435057603fc40485bb112216f444785af088210ec1d88225015602a4442805907360f74286851f0a3a152c22b806309be138c1c5883908c6072a031c25d07e616345e28534805716e42df82a9086a0aec07f8809018621ac07885bb112209741f985bd111e16bc22082af0492152c0158881013e026441c876109c6087c1d880ab0b1a221437a839b0bb2143436e8534805716ec2dc85bf112209741f98109004a16f444785af088a0aec15c84e10752163437a86f90dfa17642ed85df0c161a6c3478623085a0dfc079832500c60c4443f835306a21d1c438809303c200ac00a88150ec2088c05c41ef84ba0fcc2d7843b086a137c23c41c588c60b820aac33901ea015204ec4e3043e07ba04bc3f302120392012c5bb0b7216fc44885bd111e009441c84e30a66202404b8761044a0ec402285af056a0aa405480590422143429a86dd0bb2187c052809d0f7d029608583f301e5))) (q (q (ReplayFast.packedGroup 6 0x2dea41cc349062507de0fb82bc834f21140d981a6905f06440bf481d96e20af20d3c181108a205440e81a7035e05ec4178839057920be417884502b621ce0f8812e903b20bc422881d02fa21142378815105e063c0c582bd05020524422487188021422437c17f0302063c0c581af0579070e0c881c290330d8440c486d84560af2435c46916f5206625988191741070e0e1817c90770ffc41d4869883215b4222485b851a0a1c0c043bb877a0eec0e2428985122e0a42cc57510ab15e426c850a909f118c427483b8fee20ec2004853905a0c4a424c4bd03a713140e98ba0876b105422483b507660712423c223083a07141d98448905b118c42341d1882a20b20e1c1b702fe06440e1884903a204d2428c4bb0ae91ba6374858c909f05fc0be8131026a213412f884e87830f045b741d184be0742427c28303a3074415e484d826a08b4098484b83e205ac09948498322070c1168134908f0b7c1a484d5062920e64178839108b046c08c8a7690870fec224483f831e05fa41dc26302fd20e60d9818f02f920861148820904b20940f04837830209840be4833836605f2417c1170236294a0b2c165028920b61da837c905719d41b94829848a05fa412c14502fa0a04114881e904320840c04823883e1084262482182fa207e0ea8261057920760ad8b7108a2051240cc18b02f9205e08a811302ba00c2409c115021e204a40ac11b11f9203e40782d2902706c4039480f968e0dc2406c46d0b461482405c285083603fa404c2c116251b2e08c82030d95201e233866c8b3f08cc2cf421f843e138c29a47f9830205f413081d703311fde135840088fb2e84200847d0fe719b428544f189e2115a3efc2ef09211f5e05e82f100651f2e26d8b648f9305f4141817e8123018402e81d70121073e0b1820b028d009601281ce86fb00941be4223804a088a26ac02509a91f060128b908893009422442bd804a0af23dfc0ed040e1f5a3dec23703011ebe3ad88048f5b03143d347a9807218ea3ccc8291056153c4134783830605f23b6c41304fe2e9a3b0c76105a51d3e3bc80a90e9d1d2e3b680ab0e951d9e3d687f7018621623b1c7670f96032c3e44761822e2eda267c119099d1d7e1018b008eb7219c06187ba8e8f0f3c1b8430f80860c3a3a2cb990b5d1d06594872596362c0204ac09500b91c8e0cd817c89f70e4c27d47218fd21f5405687528e070cc418944818062120401946f98b1210ea2ffc2070bfd19fe33f84aa8def004c16946f5829e04e2369c6d303c51bbe1608b0e8d4b052c35246ed80b21592375c38b014d1ba65e185ac8dc30c641ba85f88dbf0f341b946dd84061642311c0390c451b5600981228c2300e430846d3966e0dc2368c627160e04ea365c51f02751b160ae81448d87161405c40e381c60a8214ec10d0b7216bc06f858501060a7405c469f96860dca0afc15f0d3e051c09982270512084235fc39306dd1ade102813a8d63082409d46af840e07922a4c2330a91073e13281cf05791ab61bd84ec8d53081458046a786ca2e82352c1e702651a8e102813b0cfb052c33e406380c618da33ec67d02651a7e235869e8ccf0e4c333469f82be0512293c5270b351a760b6869b83e60eb234cc3c306e11a5e1b383a88d2b0c741694693963603a2347c5790ae2098c2854215845612e2109c2150546084a346c19b16051a2610385908d0f054409d467f8d6a0d522e0c5c1059d19f60f38b008ce700342e441ad8cea0dc20b0c1ad02c20512336c4d908b2115a30dc3cf0c3519ae10386588cd30bcc5c54667841202d230ec14d0c391996005863a8cc7082458145f78bee1b5a330c3190cbf0dd4171465d88b6115a32cc1eb1601195e30c85728cab0534246465182ba04ba2f2c5f7089d0be617c8b430bc9192631d86478ca62c02321c463026918fe1b380908c7b07dc09a46358dba2f0c2c6415988de06b40ac8144866b0cd4171462380fe0142310c37503ce141a30fc1530c3b002c091461b861e19d42f3461984d6142a30bc36f166e2c02308c07f001217242e280508c1b07ac304cb010c0f2c9c0924601801e048a04cc4d9013117fe30282f90a2517f6350870a8bcb08dc2f245fb8af6131c25345f988c60b8a2fbcb4306dd17d633a830c8bdf0dbc5a382d28bd7136434445e7879e0dca2f2c51506e6165c1e185788bc7042432145bd82122d821f7c3ab07dd0c962d9832481e70424079459f8b7a2e12165c2bf05950b4e15f82d28a7316d429c45378b6a14da2cec5b10b39166e2d8859e8b3316c42cc458b8b62166a166c2bf05990b4615f82d0859f0afc16745358b6a14d2093c5b30b15048e08b8122824b045c0934121822e0492085c1170241021608680848103043404040b9821602e22c6c5b30b19163e2d9858e861b0b04186430b85820c2a184c2c106110c3e160830e899716dc26540078cba001a2f0c65d0ca9177e32e861a8bbb1a5c30c45db8d2e181a2ecc6970bdd175634b85e68ba31b1432445cf8dc21a4a2e6c6bf0c2d172e36986b68b8b1b4c2f545bf8dd617922ddc6e90d95113e357844e885b1a9421645b98d3e10b22d7c69d085916b634d842c8b2b1a6421642a18cce0a822c9c6650541001e2ea80068aa71714003436f85860dba1b9c2c306e5020e08680828a9b046c59141e38236078a09dc1190275) (ReplayFast.packedGroup 6 0x9c408a87310aa215ec128823d0f7208941d8829d0aea049c23983c7038207343c684b10f6d0f1e2bd8575044a16cc08881150e62043c3bd810507e210d436482af0b062d6c3db84af09621ec43c680690345049e11283b1053a16cc08881150e62041422382b717421edc0e6835b07e22d6c37f857b015a0f1c093852d12a60f2e26d8576878f044415b844717421edc23a87ab022a1cc41ad83b10b66043c3bd8105093e1d9c1e380f108590f1e2218111088e0fac3d982d505ed0a762d98111022a1cc4087877b015a10dc0828447056e0a9c4ab829d088a00ac20983c708e62e843db81cd0a4d0f1e08781110ef6104c2d981150e6204141e387b7039a0d6c1f8843b0dce161c29c43c7821e04443bd84130b66045439881050b361c1c385870d17320fc429c81c10b0e1e3435084b306a61ec214ec5b30222045439880ad021e0414286829d08e614dc36d86e7171e0fc40e081cd0f1a1edc258858b00550a7628680ad12ae16cc08881150e62041422382b71742252c3db81cd08ee12841f887870f121b9c29a821f09be15143c8423d84a216cc2bd810f02221dec13881150e62154405684430566041422382b7047a15d4015829d1742139427787b70a1a137c0e6858b0e0a1c345e183f10b1a08741f5879109f21eca14ec0ad02220454398829d116a008c01087ab09121e1a14ec115022622142448030847f00dc01088b4847b15ec221843705660a9c11e8445097213642bb423d821e04443bd85510a3202a43cb40ad886e0444153854b053a111411e85190a2e08fc1e38551015a030c3da80af0f2d02b608787d9015a1ffa1e3c10f0fd62184057883c847f152c21e82ad0802043c089823f052e0f1c0628720878f043c088876f053302a43c9423f821e044414c423d853a10f4156854b0802043c088823d047e0a6606780cb0aae1e0211fc54b086e0a9c222850d022a04442bf823f078e0a64062872f06b60d4c3d184af0f390f1e14b83b1044a10f4156854b0802132c2d983cb078e04540828111088e0adc2a786a108e61b945d085350b0210ec24280c50e5e07343d14485822a043c39981cd0fd908fe21e82ad0a9610042658297086e0a9c222850d090a08fa2bfc10f02221fbc06287a48997043c08887ac890b04540888299018a09ec397878b06b612c43d14299822a043c399835b06a61fb425787e4852f043c08881130e9a03143a9423f852e0a5414c83cb078e043c0828111088e0adc1d8854f0d4211cc37286c7174214d42be84cb0fda03143d1423d8a9610dc153829d088a143421e82ad080204540878105088e0adc089848517421d4411e87eb0e86219c3ae886510c616cc12e8225076207341ad857f01de0fc211ec115021e041411e823f0aa2030c40188050e761b8c4004751822a041408881130f421eec3dc87310ea21edc11e823f0dc716cc11283b1039a0d6c1f8857f8dce1b2429a857d099512162a58437054e0a74222850d087a0ab4200810f022211cc242823d047e15fc37187b90186200a371c5510a1a04142da8225076214dc37186e701f20fc43ab854f01e20454087873b073e070440084b10f9d1d5e08a810f0b06030c39d839f06a6200425787fa8b0704540888731073e0d4c3db84af0f6115fe21e82ad0a96100408781110e8a1eec2bf858301c2253a3a2c0c307e620122a8c10f0222044c3ab80c30ea1153e2da822507621d1429b4485822a043c082811102261fac3a188670f421d7443285b307e608941d885370dc61b9407c839f10c612bc42e841106a61a8214ec43d055a152c2008115021e044422382b7022600ac2d885510a9e1fac3a188670f421d7420983f30f5e07340e481c110c620443cc8ba1090a121c259886510ae21741d8802306b201a414e47af82221e8421e82ad0a96100443383f304ba043c3f5841304fe044c3ae81150e8616c40828447056e1ebc1f8870d0dce168428688cf10c62e8423988d110ca120c42b8359075e10ea468c43d055a152c200886702261d741d885390afa24aa467c10507e21b24089875d022a1d0c22182b306b60e7c21d84730762139443247af821e1fac209827f02261d7408a87430b62110c159810504420864112821d102220f443288350b26218c1ad87af09ca22ec286851b10be168443083a30bf91ebe239848906a2215c36383af0d41164e22382b7090a2e822aec08301be164a2a8c10f022215742a887ae8a9f043c088854f0f5b1eb43f848c5882a0e62460c61501a922f64038444917708bc27c84ee83af075c0494385807e001a1c0c381070a112230dc0430c3522e607680b091630c541ae8316915b06d40d482bc914f049415481e2905b0c44416488d86e222342b14761857e1d8244ec4690cb922660da8087057a02ec018489785862d02449c5e1111518060c28600912322dc01d88d4911f168c5d6488b96060794444c19b0f79221e23781b30981221608a81130065220e1c9829a910307f4053487f822a044c018487d822a044402d405d822a044402e487b822a043c0dc807290f306e40c0467f8afa19fa43bc25d0b191a4e34981e490eb0dd4053463d831e18f239cc3d106e50ea6018803506d60ea2395c73901521caa1cfc1cd06b60d421cec39f08620e72080c421020112561e88370832f0cc424a4195832a065c15e484588e2)) (q (ReplayFast.packedGroup 6 0x14bc29886f880d303bc088804b018a0a5c0348127022a0444062872f0f16019c1ad81cd0b6e1c6c0668409052e205408283b101861a84216864b0d8e03dc0d28351010611dc054813b002e147a061c115021e0f1406d84b500f2230a034c04b022a0444062872f08120a5c25b84bb0f3a01a406d80c3024f15fc09f829881870ec406140db82220ab421e83e507c61e9c3cf80c787aa142a061c11502221cbc1ad81cd0b6e110c08284470d4210b436380f706a2020c2398475002a0bec3cd404b821e044402587eb01b6218c061827f04f600ac25888268187044402587a1021e1fac22382b701b6218c5d080dd0eb609741f981130eba030c43283b1044a031c08a8743015a0414093802b0826166c385870d0d420fc41a981c110ba12cc4134127822a1d0c08787eb020a12c4257882710ba07042088353087503d631a853881bb0ab421e8401100e142a06dc11300961d7406188650762089406381110f4204543a1810f0fd60acc08282ad087a0adc0e6835b024e1d6c200850b09b203d406e825504b2036c41a881b094613f400a8021102204a413a8b7502f103d608780ef0fd50376078835b039a10ec15080dd02aa03b407a412781e209741f9835b039a0ec411280ef0875030e063804b02261d7408887a1022a1d0c08787eb015a110c1598105055a10f40c380c30442086410e8811107a20d42c9813f10c600ac1ad8413024e142c25c859f0eb6143442b83f3075e1db2093c1130eba04443d0810f0fd6041426f84f909ee217c3ad83ed07561ba2063c04b021e1fac0568111055a111c21e82b70b6e16c42d9889b10c600ac3ad8ba1095a1fca061c04b0392061c06181130eba04443d081150e86043c3f580ad08860acc08282ad087a0adc1508b9d0aaa05540d081271786110442b8141102200841f7885f018e142c277875b08e6120c1f9832502ae218c08e835b0942021440d80450331050602581c9030e030c08a8743015a164c0a0835b10c5072608787eb022209fc13b802b027e20f20c3c11100961e8408787eb055a10f412a825d106a083c3ad414182261d7408887a1022a1d0c08787eb088604141508b9d1786049c42b859f018e217c1f683ab01e210ea093c1a1075e09c2063c4df09ea1d6c1f9858c818704543a181c9039a20442c98862809702b408a810f020a04442a881270186093c39d804b084a10ac21483ab074e0ebc1d887fd0ffe1fd440180c701c600ac0a0818707e207240e687c5053a20020c3c443021e088410e87c50fa613e42cf414188860acc087870d0dfe167428684b909be13d416640e3888610dc15982a70a2e139445e84b8818f043c088826d04e61f6409f802a8097043c09380c3022a1cec1278551020a044406387c50042072411081410056085440085b706b6038c13687d9027e200c23b84a304420724010810f02220ab415b804500961d8c05c81990c1e04740c381ca81c708840714215822a043c39d8105095e12c43fd80790f9e0d4c23c826f112a15720a0c5510442045408780c30e76093c08285b104e6038a063c10f024e030c08a873b0aa202b40828111055a10f412680c7052a0864112821d0fb2200c3e9859310020d6c09f802b0282143428d87ff081a167438586a10e8a083e27b850a8283043c06181150e76093c22182b30652139410a8745100a11cc26f858d0df603e41cf413f888610dc15982a70a32139445e8214818f049c061810f018e02b4088814104de09b413987cf0fb200ac09f84b110020abc40284bb07160acc153820e871720542d18957093a127c18b86ef12810abe156843d0802142c11e85348283049c061824d022a043c39d80ad020a0444156843d028207040e687cf10020a7425984b10fea1fec015885906b2103c200859b0e8a17f20a0c1270186093408a810f0e76093c2a880ad088604141f885550dfe161413887f502821f4c15788030b3e137c27b8745059b163440242af824e030c08781410fa6154408a873b020a093412785550b0a0a8413887f5053a200404f83f10d221bfc38f80c7102a0ab421e82af0a16137c27f87fd07da03920a0c105024e030c126824f0aaa16142a881410171039605c80e506fe005c2e042af824e093c06180ad021e04443a28805064a163427184a109be1f4c2a28762853b111c15b8487174109c601180b8849b043c2db85b51002164c4014141821e049c06181150e7615441568447087a0adc01187f5028216dc2d9880108fa20120a0c127021e030c38f88150aa2045439d80c7002e001c33880230fea00540f3824f015a110c0828111088e10f4150809f01ca1d9c0a087fd059a0b5448e82fd08fe19b41c541418222044c43a412782220ab421e8113024e1eec285814109ee13d405340e3804207240714141887a0ab408881270f76100428584d9021e1dec1388551088e0adc3dc829d17421edc1f582af049a092c11c87890f2213f422b81410f0e11dc483414185660adc094817502820602157c111022a1cc40e683b1044a16d426f810f0ef604141f884350dce0abc29c84770f0e14dc03380690f1a12ec3d84537821e04443bd80a903461e5c3c6853585660adc25b813f0bd605d21f5c111024e1eec21e82ad10aa10021e3c4d90af10a7621e82ad0802142c26c8579047b10dc15380e11179049e08781110ef6) (q (ReplayFast.packedGroup 6 0x2352011c4970cfd008622182b3022a043c0828111055a10f408980ad009600b406780cb0e921cb4010877d0b6e07341ad8023008a00ac05482730802166c3c087050e122e3c1f28251178603e42ca858d06a20ec426f847309de1dfa022c0230222012c01680cf022a043c065872d00421df41ad85b7020a0ab421e8045009a019c1cf86c701021a82033c04b005a033c06580450046044408a810f0e5a00843be835b0b6e0344056844305660414156843d08e6019c28685a30802255c3c083e504a212842d685af0ec62f0c5cc858d09be13bc3bf8477043e1d942a2876a80cf11cc02680450222043c0898749088610dc15982ad087a0a9c22284e50efe089423a877100ce01a4040c3e507c61e04063877680d301140888115021e1cb41ad85b702261d2408286c30b5d019e0888115021e1cb41ad85b702261d2438c8815088604141568447087a005400b82fd0c760264285878107ca094422785ad093a2f0c2c7404d82220454087872d096e12d43b480790eea01ac45f40458222043c0898749074e0ec43bc80e30efd008e088804b005a032c067810f080a1dd4203802b055a10f425a802304a2092c3c0876b0a1613f42784023805a012c06780cb021e0444203802b080a1dd425d876904de044c3a484030ef2038c3bf8225084a045439680210efa0d6c0e685b7088604142238b5b054211cc23a81a10ee20bec00a80b88043012c01680cb019e043c0888021080e101401584af0ee90086025802d019e032c0268045021e044422382b7174203743c0825107ca16cc08a872d02261d24056844305660414350842d0dfa184c2c684df00421dc401180670efe164c25c8037079622d2033c10f022604443a4822501710086026810f0222045439681130e92020c14e877f0eca089401080b8809b043c08981110e920ebc1d8877101061dfa022c02d021e012c06780cb0222111c15b8ba101ba1e0412885b3022a1cb40898749015a0414213835306b21dd43b884af0966020c01587690efe09cc0e082250a4d00b602580ad022a043c0828111055a111c21e82b7052e019c3b78733009a01142bf8225005a109c1ad835306b21fb43f287e1095e12cc23e802b0f9a132c13e81c104ba149a016c04b052e01142bf83b1044a0134087811100ce1dbc1f381150e660414016802b080e10b4309806904e2027c3f08021053a1f0a034c04b052e01142bf83b1020a043c08880670ede0f9c026802d0056101c35086c70dfa1c2c08a8733015a0ab421e87ed073e02a42cd859908020a4c296858d099500b6026804b052e01142bf83b1021e0444033876f07ce041404b842d0c2603dc35086e5044a04543998447056e02943f28069174212c423980dd0f9a14e426581c100d6138413880810fce00b43f04069821e019c026804b052e01142bf83b102221dbc1f38105012e10b43098225022a1ccc221844700d10296026804b052e01142bf83b1021e0444033876f07ce041404b842d0c26089408a87330886111c257806980d209c43f0809f002a0bea04fc6130171025e025810f00ce10143f284bb030101a62398067021e1fb40258297008a15fc1d8822502221dbc1f381150e6602b423380dd073e132c36386c104ba027c5e180f5064a1384271849f09421f9c3e887e3012e1d8a022c04d021e019c0258111014a01140348403080e1fa4071802a809b043c0338111055a111c21e82b70b6e16c42d987ed00561fc45d0823d0a150116087806702221dbc025829708860acc1d583a7075e1f9c3f487e101c600ac0418485005a011427284ef1176146c27a87d10faa132c12b821d04f216f2022c083090a043c3f680a5022a1ccc23984890f86008404281550d8e0d42016c10f022a1ccc088876f088e10f4022804d005a1f8a041c447056e020a052c10f022a1ccc22382b706b60d643f687e10107120c5d040698096043c08880670ede0f9c08a8733052e041422382b70d4216b421686fd0c822d745ca861300d21fb45d0859309061f0c3f0822104e101a6025810f0222019c3b780c907ce04543998297015a110c15982ad088e10f426381cd00d2137c28584ef0972132c2398469064a127c25087e30ec6020c3f380970fa208740528271008a00b43f04097821e04443b7825d0186011404b40c3855a111c21e82b703320cec22e812905aa123a041c10f022a1ccc088876f055a0adc27380f30fa201140cc811d02521f0c010822102ad01a608781150e6604443b7871d102a0ab421e88770fe2142c27a84f70fce1f4410e825504e20392033c1150222012c062872f00d21e8c1ad81cd021e019c01585b101de102414b80ad08860acc08282ad087a166c384870b01f20d4423980a90802132c1f286a1076215fc04184ee81530ab421e88588107137c3828bc30e16041408883e50b1a1a8412b83ab0f1e13e43cf4069821e0444033802b0b6203bc08a804b018a1cbc2048297015a111c15b8113174211cc06e859b099615d4383870b0e1a0f944ab8b9900d215fc2c98483047e1e12034c11502221cbc0828225076214e4350858906a60fc43ce81c109661e2a033c0ef022a044402580c50e5e102405684430566043c0828447056e01a43d18ba1096212b425780dd0f161e7403c80db099607040338353118e23342d985a3100e232c25c88c90afe) (ReplayFast.packedGroup 6 0x297c25782c500ce2a0a0f7c1a7093e039c0f782c508e6119415f88e5025e293c10183eb14d60f9c4e780ed084e176c33380b514d20e3421d41ef81ce02cc0f740cd819a0dca0f7c12f06a212bc4e9412f858a019a073c0e71596116456340e781ce298c22c8a668167004c15f803f03de03b409784130aa6172406c81e706ea180c30a80a7016e02cc058836d03ba035a073c351058a019c16880e713ca11644f040e78406004c15f803f03de03b409784130aa603640f383750c06039c05342d195161164543406785a2101c22380671261127e24f89f711aa12bc1688a06895f053c101837f0c6218dc3128b1b0daa12b615481e4893f28b422c8a3089171264245449d80860f3c24c8b10852f010c14b448f8932116422d8a5914a2122e18e8478883f06e4142c087162a01cc0c0841f050a03fa242ca1708b2284a229c2470301017e18c805e8877114c16885a301a2036c279853f0ae6091c10643a982360ea202ac485030610ec02a448582fe05f411b819b0a9a2cbc37a447b8b6e16d423d407b8372060403d823716a90216076807100de067404240cb85422db4065857884df080c1bf826f084e18dc34585db16360dcc23fc0b5019e0792168c2d1080d11f61bd813e88f3010c1e785f508ef0dec3a34475864e17ba137c5d7112507be07680e903de173411b80d503020f0c1374441807e267221dc6270c562c1c58d86f511121532216c41f01fd0ea631d83ee845300ec003416387ce058c144820d04520ebc05d83a8881f1144207421982c60864068442b82360f4412084970b860c0219bc031066e00d2203c451080d10a610184278c72194c445442583b22e82209c11b16a2001c208c3190d161a6418a440f836605f40958144881b00ec31d440783660a6c0be814503aa0662202c257165e0dfa201c0d70bba194a196c32d01160c4a137c31703360cf4175412f84de00fc076833d0b922c2418b861503060f0c0bf823701ad039e05b80b08137064443e83af010e0634456405b832221f40ac81f700b6026c073812f02b60af20fbc3af03ee1942112c22509990fbe0f583ee85fb07ac17e414385a2050c089843d0222110c375426f807e09ba1fec45308a214f429043f384060fc60a686d1024109be584826f05d505e601f851080cf061c22c846108a20b440d98113022a110c033817887df18b432988a687d7125c28e43e788a20f961a4887903720c5c2b684c4860b09d418243b7829e18b431c8299824609bc37a416381b60a641db816287c71efc53f437f829e0dfa168c45105a206cc1f0c149045205121efc55f0ccd0f560438030879706440c382150f920ec615e83af82d621ca1d5c19100bd0e7e2d184be87170f4424b889686ff080c09d435b8512083209ec81308a206c4412813c86b318bc2f088a681f30dec07c4353846e21e2182c34906090d461a4831710f206e4405807a82f305140a4822902f101a61bd8068866709041e88497012b153419483008117022c04a8332867704ec597825685bb0e0c16e433381160d7c01941058482125c08243298bc21bca16ec2f105b9055e1e7804302ad0c9624c861a83a711442d181d3111d0c1622c84510372061c5d084c0860706e40be428b851603fa0fec1b91629058e1cc88c5083a0c5a030c317062610541fb83dc80b7016c31f80608287114414d81b303fa058c113814284cb099412f817e860315f42b142fd960218243278183160e1a340be42f79636095a174c1ab05790a6622984510531064e59b836e831b039c0c9805a82c327941bd89de81bb114406e81610f9211440c18193031a182415e81ff035e0522168c451053606cc0c3814903020b3614082bc839f0cb40e742af8b4615c2150c41b01f90a7609087250c55058610a816105790a6e0d98836834306841b8421d8b46087214cc5a30a450a5e1e7830c80d307ac009836f00d21a043128b0b024a129437b41a58b4606920b2c1b302c90a5608b84cd0c5e053430e826f09190a4e08c823c850f0f5c18a427d87ea0fec18a427b817600d213cc1eb0d5109de0a68b070d6109d61a0832d062509c60a6861d027209be0c1872284db036c10a886d01a109ae1e786ee84bb0f3c0218b1884b30c0c1b8425783d61d7a128c301060a055a126c3cd0936225a11fc9e9092e278a11ec4cd040608962eb859104432224581421f82fe1f24124421d842a114c2288465034a0f0c1eb8371043a1a2c11b82470bc2079415e81ff0a82148a0d2c453034a0c5210ec4530cae05fa10cc2890456083210ac1931051083e12083d10535073e1998448839b0f7401041cb83d6072612083d10da50696199868e83430f0c18c8314830f06340d5817c82af2ebc1b8415582361d020a0c11b0bfd04fe16185e4812f0eac04b412782362ec2082c1171649040608d838481f3004c3b040f7857e19ca07ac1170cc903ce004862281cb116c3ef402d88d200b2071c45f07120b8206ec469039d036e26d8b6281a3136c40640cb851e0402064c28710d1031e1ff87f68187118c16f40b9801a0ba416840ad84d60ff420040a987c210bc1ef40a588a20cac16f809f86be0c4a04bc0b906fe2e543054083888a020626b8b6480d307ac2e9836e80cf0bdc019404d88ce1972025c349062d01160b78130805b116429d848a805720ac18640218042))))) (q (q (q (ReplayFast.packedGroup 6 0x53c14c40cd819a199a0d1c03f01da0a7c07440f187a2090406ec03f01da037407440ef8726199c33182090e72145407780ed01e204ec2cd81bf0e1217440d142cb8d061a2c58385e102761a9435442b98022103214fc55b0169040e1bd8102850b0e4c0c986ae84d7135c29d850684c707ec2498133030612ac2bd85090142135c2448548844b0afc112425982320892056c0ad0a0507e608d8b3b03f108f60e1819110f907e610181550d4a04ea0bcc11902f1058e2bd81e70a11026e101853280b70d240dc87f900ed003602d800d153101c615f811916a1003602d8ad3001a0afc24c82930135003602d8a9900b62b4c02d8a2b0136080c09b811900e2016c15f842907d6058c31d8011001a248456c89b10796260a0b1c03b007e058c56c83e713bd01c6038805b14c1077e31d8428834b080c324412f8322050c417411784061a4a04dc05b150a016c038840f14c101c602d8a9900e2026c0f5801300b6045c101860d030605fc0be82370336077a08bca85027a277a05cc65304ad026e009805b057e0ea401f8a2a80e3016c54c809b095e01c2059c1f90141026e02d8a85023a04ba038c05b15aa116456840678806079202fc0010cde2d0c12c82d280b7017c00680110026016c0338451125629944da898708ba118456d8ae3153a28bc1bd847702062d0c572807108522a2202fc06700be278c059805b057e04f45448119013502ce059846100ce0dec57140b3834e016c03382bf145e055c11e805f80b6019c15f805f08c22b8c1bd81a70137055c517405f80ce24ac02d8041057e299408b80070b921a2c30a8a9d145e0f3c23b80ed0bce035c571838d07260904572843b15cd016e03380b31592017c006801100ce26d44c3805b0136278a02dc065153a0644417805b02fa08dc5988a8880bf019c2308ae3034a278c22e8adb145e2a741bd82bf027a2a241018413084e00ec33789b501720b4c0c8805f130d069603381a708c22b8c1bd81a5145d07de08982ad02220acc44041c984062a22059c067039202cc564823d00ce2a740338a6502ba07da11ec067153a0dec03381f6847312bc54541f793c62994571813d08b22a242578ada8167019c0598ac88393004c53240b3834e019c5328a9d016628ba0aec2d107dd04fe31c813a821b0afc193803916a101c6362815902ba0432033c071141e019c2308a9f09160dec54b8071043a01c447e81a7027e125c55181a5002200344d383cb12f1069601f82bf070a10445a8413f807e01c40d38461057e225c09f838b0a220f0c1c98aa300222a840d289a680cf01c40e48067063a126415f81a713e62c3414b408b86ba022a0e4c013022e019c18e849900e20afc12e8a0e80cf01c454b807114a6004c50781a7058a07242398465057e019c53b83b70c7600ec01f89a7060a275a033c2c5039211cc23284df00cd072603881c909320c7411c801303ed08e64f9848f14ad07de0d382bf04ba27cc07c8484839301c415f81c9153e0dec0fb8319034e294c5078a9700260c541e1837104331a2c10c8006843b0d444eb41f780e20afc0fb844d14a6283c54b8a9f00260dec5a8821986a2082e01f89d683ef01c452980f9153d072622c8a9a83830afc5a841bb879e0b5a0d0c0d7015e079206ec5cd01ad01c615f807109320c7406e8293037611e40d041bb88c2103c54541a1881e281a04dc09b0509039e11c85e281bb0afc038849905260c7408d80e70342010406e801304d627da073c31d093204f40738a0683430c7424c89cb01cf010c13540dd80e2126408d82bf00821442038c0dd00e2039c008840f02c726bc5418147832220bc101814382fa08dc28241038726081c2fb8102821b051c0dd820b032a07da073c07101ba039c1bd845d02360afc5638a29081e2a0c10184270cde18ec16980b9007600fc18c8981135e0eac4ee40df8a5a0e4c0a0408583420b4a038c2bf01ba050c073837b09be0d440b182190022003410e81c9092e08f410184270572176c3378b4306e20dbc1e183c507920e3c1c98317062a0cf418c82cb05ce01c44cc823f034a279a038c00101da01bc45c808500e204340e084a301be0a7c2dc423d91d226844b883cb151d072608d823d11d2274c4d0897101da064441781870f920ebc11b82bd048a0724547421d86a21174543892513c226cc4c2820301da06444178187065a1f241d78b6d17420af410682630f8e1f6c25087dc84330d4422e811b057e101c45f89e113a608f4101823f0826109c01d866f133202e40c881870f9208541d8896482c7037422e80e706f6137c08d82bf145a281c101823d084e125c3378b43146a02e41b8836f12d60f0c1c98a33034a058a0a1c40f01bb039c1b680e7058a137c23280dd0236050c52f40e781ce08642308aca8433118415f8a31081e2a2c101842707d6176c57583e713ca03b433380b515d20e3410c405b83221f2402d41438286293c10188e506f6137c1628351139e03b42038011133e061c24f8497084e29ac2ed821d0cce29a224fc2bf0479050e16284df0285101e15f803f0825050e2328143080d07261e88b6a81bb0dec009806903d60e4c0e483ef0cde0b4437b8327123e2b344d78acf06b203743678a830d5a080c252860c86db27dc1bd801307de28a4168c66f168607be0d086f681cf069c24f80e703de) (ReplayFast.packedGroup 6 0x120c1b4404588ba01120eec21703ba07b214fc3cf079a28d214dc3cf01a9059e0c58167026104fe3d4813e844f089c1664285858618ea06bc03f01ad09260db82e8847308e450089fb079a27e211cca7307a60f44536422b872629a2114c46d098102a611480a882bf0e4c0af80b484530f741fb8312844b1314261846717410886039842d00ed087606887cb01b608ac22d84ee84330fd41d98415089107be01e831f061907862f38675052d070e17082df0766210a0ddc33105bd06be0f386d2810b0dec04241ad83f60eb20d2c2c30855025e1f68096822f116408b419588de22ca0c9c135060a04c208dc819097d026e08d809a82cb080c0b04123829e048a0b0c37f029e18dc0918b1b095903c608d80f082bf180c3418372819b081c08d80cd0c72194c110415d8cc62224357415986f605620adc11b03490216345867101090566009815c829305bc5cf40f78652158a062c5d70d4501c60628013002201c40068194818b01c40628a0e80bf0afc227805f0a21031607b80c500e228a4081c499145d03de038829f029103160388a0f018a01c407b800d13ee1f2c0818a310bd611bc5038249047a0862081c071146600341bd8103035a057a0a4ca330726081c07b811b08fa28c426c8a33057e113c30282f90449031607b8071001a031426c845708de119c51684af140d031607b8071001a0314518814906f6175c0f7414990d62114516837f140d03160388a33032628c2038c0c500e203dc53b846f036623f44598181028a091c410411986ae144a062c07101ee003406280110026033c422814902320dec114846f16f104661038393050a0dbc11b86830d1606040f086030bc206bc05a8b0101da079c45f89cf02b62662067ca4f11d2070c4d040c5823601c407b800d057e031414f815906f60464237814916f20e4c10381a3019d046608d82bf0231056607b800d02b206cc0a48181046e0a120acc00d149e2a24546823d072611d44d040cf94ce24c40b08159019e07820a4c93714d22dc40ac886f019f091c16540c5823601c407b800d057e1f2c06280cf16f211bc08cca8d0726081c0d18a8913a606ec1a88a82819f0dec00680f70f960afc1d48118818b003407b87cb023601c415f80cf018a2de42378a8d0726081c14281a3046e0e2a08cc12715d1033e0c981eb06b21a2c0f784771599031608d8a8b15d20e4c1038285034608dc0f089e480e301c40098011001a059410180710026004409b80f7001a10a42ed8b430f9608e41ce82130726199c1b78373018a033c16487950b8e21040cd826902f901c607b800d057e0524021803f00e20a6c10e8a9680e30afc00680f700e2052401d8119095e10a406687cb047108a65338931038626da0a4c119000e18ec2a981df0d161b6431c86030f9603bc550407180e20dec08c80f7001a0afc114814900862b1c4358acd152e03342144149857e003407b807106f608a401f82ad0292087608c8aa1019a0872156c1190f9610a40668adf100e2ba2114c1df153e2de42338a9a83bf04640ef414990d62a6a038c0710076010c0068149055a247c4d781c314be0edc257822882cb23f40b2414980e2010c07b800d055a2b1c435814908522a5a156c071007e0a7c10e8149857e19bc5a182d30632052210ec42904390a7e07b829b801a1f2a038c2bf0232001c3458071063203dc00687cb029304640ab836f06e20e4c1e18315159903de0a480f7146906564fb823d1335056e099813502b60652114c1a7057e0b4431d805f152d089650782ad1465057e503815f1459052607b8149141d08664cd8039007a272c1a88a28829303dc10c8149140d086607b8203145e125c0d3822483df19c434581ee81ef03dc11480f7001a08645358aa31276070c4dd801100760926101829e843303dc10c822982922a3a10cc01301ee2a8c0d382bf085212bc066863b15c22bb402180e1159e2bac1bd82d083930afc0088228822f135c29d850081ef069c006814901ee29dc54e88fd022e00440098165934e070c5294117892e069c00682bf022e2a7c0408aa1019a113a08bc1a7057e0dec245849504322a5a07bc0f704820f4400682bf0392045c040824900220592124c38f047329a449b81c31371072612083d106f61254342868b106217840f281c90397125c1804117801a0afc533893107522a2c0e18117002226da07bc1cb0026003415f8165010208e407b4149853606cc2378181049205220b2c24107a20e3c54683a5022e0d440218acc81ef072c009824107a20afc56e84670752045c07b8a8b02ca26221d4c043007e2b2c1a889e482c72c6c02c816303c5057e235815e82c7058c2b143a581ba279a1c7c207110509261408248837f175c0df438b90f2274a1b6cb070c4a06fa066c0cd0c750c3e1e7830e864f2d4c1b74143828605fa15cc2bf05710c160f3814b07490a7e08d800d057e0a7c074422184422caa066c3930bb62d0c066419387260dec0c9866a824f0e4c103811b01d2049c2ad8b1b016a033c35742e7840e0e4c30b42d78cce176c21442cb8c7a2072156c2bf0d110a7e58d867d0d9506b61c9836f04060b2a06bc0ed01ad06861e781ad052d045e08d811681ef046c15f80f701d2049c30a8b1b0341072e1bd81ca85330dec44b41cd854e10f415682490399048e3688122837f)) (q (ReplayFast.packedGroup 6 0x3407688b9016e120403e806f00da0cf40cd817d0302015c11b831301ae0f3c5584127801a07ac161860d053a060c0c2814b02fa26b409389db007e0eca093c127010e06320d8c2c307e20e7c22c800d0016287455c81eb0c1a0ecc14e8183007e05340be89db036229ea1f8c39f08ba003452d43e1863206821cfc00d15690b3e13480a685630ac41558199043d00b618e8695059e0dd4172802c82a7002c1f8412182a6002c0904367807e103206fc2c301bd049e0d481268543010c1b3426b831e0e7a125c49b0495033616180cc81e30b0c0784175830e05d2083c043020d075e1ec81d684c71164135411188de044212ec46104c50946160825083670b0412e41578582055a0cac53b09ae1164280826704d50516235811081ff0c5c20d82a1101603fc0da8180822306540d98833028a0f84088818087b72a341c98a84874b0f6418b414980e2274208bc2c3074900b608b85fb0059043e0f581850a9a003c30340a385e619a40a4816f014502be02e832b065e043c05783168793005c0c0435f85c60b7c1af81ce8147028c01b436b88660f22049c01f01260dac16f428b88c607e203bc17f0aea0ffc30c407580ea0a2c03b43cb8b621c021e4c3451091013e02783d904b50e66219843f07310f0601e8368876b0cac01942d58e0606ec5a4835f05a90c6e161831e859707ec24981ad0596141a14dc45108aa141a084c49909920c6c25341078212041c14d43b18656073a0fbc49b03ed0ebe0a58ba2864f0e4c1938666875701c44ba425f887e2e4a0afc20702bd069e12f81a6873f062c42d8020838710740e142d582e60b541ec8314873711b41cf4381892e0ca402c81ca86fb114418983170d4e0fdc25e80c90b5215b41ee436789360f4c1b44027804e04e201acba3006a028c0e24177846205da166c84d057b005c0be42b78b9e1c1a159c2df05c20d740e7428f829e0f22035ca6103d62b52013c06b004d0a36161803b001203a2141c28f05050a06146844482230a04088426184c20abe1238020854f0bbc5c54235846a0f02141c42101fd007e1b3801e84db097c141802084970f341b4424996362cf402c81e306e2089e273856284470c4c023831484331bb419441dd84960772108c1cf05c107de1e6836e83af09d41eb803283a3168c06883fd09e600cc1eb82ae802f005c12441c3802e070a0e7c0170599073600b8218834f005c1134193802e073a0bac01704d905ce00b83808253005c4564127802e226208ac0171059044e00b81d08223005c40f410f802e0ed2057c017108d02ae00b884e80bb005c4294025802e0092027c01706f9012600b8222808f005c26a4033802e1122010c0170579007e02b81d680372c2c18f401988c604c200bc8d5003e069c0888115038e224400c80171242006c47e4019803224da00fc01f00ba0c6400b83ab11aa247c495849904ba248200fc92111aa247c45b892b11220f3c00e401b8586049a00cc1a707ea117c2218437039a0e6410e401780320a9c159801f042211c400d8017034e01741d883af05b207da00fc1950033005c43e801f034e044408a81c7086e10f41ed802102f6006401980488033013c00d82b3056e00540b980470031013e15982a70419012621b843d034e044408a8017038e0f6c0108237021e22bc45488ab113e126407683cf0f9e1cec0358b58808f012410180468093006c46f800b1141011e00d88e10016228a019c01b034e0acc08a82b7022600c40198174803f21ec45f401b822204543668017802e0f2c45b801b0012229200dc1a7022a044c179816f006d005e1e58017116e110c21b82b3022a043c08882a70226007c108839b0035007e0d38463088610dc1598115021e04441538113076211c410683990037006c00f80ab0e96011c394401f822a04443ca80470e7d006e08a810f0222044c057874f008e1caa00bc049002e22144524017821e044c00f801700361d52024c3cb116e069c221844700920b5417d88170222044c053887f0252069c23188e9032623f2024c115021e0444027872d00921dca027c115021e013c02387368327080c0c941a7834e244a1d6c3930759103607688c106ad101e24c81a0880718bc1aa43f58f9607321f7c00f0715007e08a810f02261cd400f87268067045408982f300650fb617583b68217053c08543e7807e0a121e5c8b7001e23921d6c2c307590f260098120875b0eb41b943b385d6191a1d8cb7b03990ebe04c81cc875b001c34541cd886e073200ec32305a5006608a811300321cf400b875880330454089801d00321ca21d5c2c1123d069e0388920827f069c09f43a9834e1ea2142c1a705090ad60d382b480bf069c02f41c9834e072215cc1a7057109360d3824c8533069c14c43a5834e13ea0d1c1a7034504360d3810c870b069c1c2438b834e2c2212ec1a704b9055e0d381568047069c0114251834e09421c3c1a7112d0dbe0d3880886d3069c3774359834e154a1abc1a70b9103a60d380e886ab069c2664329834e2ca218fc1a706a90c160d386aa8603069c22742f9834e1812175c1a70c75001e0d3800685d3069c17542d3834e2c8206ec1a701b90abe26d82ae85a3069c30841c1834e0702166c383070e1122165c233059307540bb42ad88b612420edc3bb09c9024e0ed8092842f04a4095850883db) (q (ReplayFast.packedGroup 6 0xbc413640a989360f341e040a7884a12fa046c003091901fe1ba815680fb000c12483288007000c0e940758bae09c2001c003057e0b0c5598313062a105c037c00d06bd01561a080d280a70d0c02a405184460b7a001c00303a5012622a800509ca0aac1178870800b115414d80050a01000e001822a806f031c20082670c850016133840080070cc41618ad3136209bc18c804906560b0c5698331136201fc037805315b20f640e880371636112c0e782a715a2000c254808d098e223c56b4003858628ac4d8800500061aec2ec805100fa03fc3eb80750225023602483190586000c22584a9098e221c54282051656050c5808123046e09a40f38a610302029c0c780bf002d00de00282c30006112c31b85ed0d720144254807d098e073c1538ad1111e221c56b8a85040a1adc343814b13060bc405e803680a70b0c51583c313622b4c18c80050006112c2a580a9107610c40b184ab0afa2b5422f808d0c5617b402980d90712038c12e8a61056204940f385090142029c26b823505e61392046c45f04820b0c2258b1b0119058e12082c308961af435c85e100b2072c56a845f011b0e240b184d70d5e2b5a03fc2c3153101be18b8049868a0afc114804906ba0c4419881d10586073456881c313622b4c1d0831904fa260c0c28a610776012c161898313620cf44ef808d00fe01bc38987110e2e1c54204827f0a1e168415b8394830b0b0c0c2861f0c5a1764079834913bd09f60e882f1001a0aca0e6c1cd03a101be00282c3000601fc03785f10bd20144137c183030a02ac53041cd88b60bbc15941c386620d7418881d10706003416182e105e228ac141804b02270b0c4c189b1011a09bc4ef4049809208aa041c85b01050126195832f03860124089831683870b0416181c306622b120e1c25507f60b640e181cd062e0ce2137c0ed00fe1c3a136c2ed0065095600682e08463275c0768a0e84570afc114c2c31565074e16082c31589074619783b4813f027c16d41c7859e04d20dac41906d506a64248281088a130415286a680c7082435880630a2906961168231014d04f613e83b9006500960d481b5004a09b40bf4089804204a40448220824f126c1aa40f1835603c2090c2c100820baa08cc62d0c7209c2078c22d04d9015e02b869680f308a4064401f809620e41a488790372202c0be801f00f103ae22f845b03a610fc10e40e7840a109a068c0ed064d022e0068b4903761c0c13e83b900ab0d1c019400d81160154006846314a5022e02a800d08c627dc02a800d08c60444527820314c2117c533808b034a29ac073849914be10a41a885db139e03b405a838d0456087406880db0a860d6a073c055001a118c0888a4f14c20b0c149408b80aa00342318a6480f70cc441c4055801a015422d8a9b141e2a7447f88fb15320b0c0888a7700f6275c01f83ed0016003c4bc89a701160d5424b849915462a5c06bc32d06621c0c16e828701a70d14019408b81da00fc0a785df0c5e175c37a813b033606740cf8201030205f411b818301ae034c08583c504aa2d7a03dc05515320b0c54e8a0f06a22a5c0218499079e0d541b785df067a01ea039c5db07dd01b62968393040e046433540558222022c036814f00aa01ca036c08b150a01cc03680e71506126406f8a8d140e0f3c02181eb058602c44d0800d08b603ac19e80f103c6194c2ee807b01ae274a078c2370482060454781b703a60e640ba40eb864a0fc41c686771636153432c824103fe036c54740e780da01cc0f58a07150a0b0c05889a101160034198831507860d444e9803f01da04844b882dd03ae2a3c24b857d01e209045b440b18076049a045c00d08b62a1c03982570ca62d0c33c85dd0c9e180c101806d016207ac04580eb0582126402183b301ea003c073800d08b627844c2841f1365039e0218203001a116c07688b9016a0e9c4938ad1079e0c3c14b839106e2019c06a833f07d2039a075c00d08b62b1a045c07304ae193c2f986530162003422d80eb007e03b456882c3050a03d4007898513661c0c0458331067a0b7418a806f0f8201f40e340eb801a116c1a889e08163003422d8a2c80e701cc006845f08b62b72039c00d08be2a2c039800d08be28c2039c073001a117c56a4073829e01b4006845f05860dfc101826f0c6218dc1f5838d0726189458d860103ca08dc5748aeb136e06040db817480db003422f8ae300da1014544406d801a116c56d400d80da0a7400680b101d601cc1618473027a0e7c006845114b6053c50e8203080a0dfc076803f157218e458386cb0bb603d417c800f156e0fbc05a897f093226b41f58abb071a2ac41968abd0b460dac0e84191840a0cea095c0ed02bd03ae075807307ea04f41cf803f0406003421481430bb60a140c58191025622e44d680b700120cdc4bf43f5801a28721f8c499061d0fbe1c98207016901b6036829c827b04f41f7800d14f50fbe0068ab707de1264160829305390fbe006835115610e7e00689da8243048407a862c837f18bc0df429d801a2a520d8c20502a50636160849906a9049e0c283ee80db01b410180eb801a02c60888a7a80e70034559406d801a2acc1f8839f036211640068ab7143a2ae44bf86590c9e194c2f986030bba049c00789ad00da276c0438481031a02dc05d80b1025203ac039406d8002) (ReplayFast.packedGroup 6 0x26b203cca9500f22a72064c071157102fe025866d02a60f940c38197014a02fc0f580b101ce26e205fc1870502180c0ee407980f205641bd810d13ad029657480e7153d01e64db8159134d012e0a980790192004c007800b135a257c23389b3029e11b44dc804b13321ac407683de8097012c05283d9039e02fa074c20304b1032603c815308ce03a4236887903720d240258245019205f40cc81d9098503a60c3846d0312061c4d989e115be0a9414080e90c721b5c3018b3d01dd069e4ed81951569065e5728a9d03fe278a0c3c03b007e266203cc15308ce08ac0c3801300f2065c4ed8a9506fe03b431c85db0cce11b455d418788ce069c03cc275030e0d24025887903722e8403c84c283fb0d240fe41a788ce08ac0ca846d034d08ae54d822b00262ad4118c0a50116065a115c46d0433033456f419788a2065a0ffc03f01cd065e0cb83310445077655082310ccd069e4eb80cd13cd0226044812908a5054e54c8153034e2b54233840515a1069e0a981dd1362003c01d81ff034e2b420ffc03b001e11a456b80e783f2039a0eec45105aa2acc009846715a206541a889de834f053c141415383ba069c3368ad5007e00345bd8ad7153208140f581530566260c009800f156626c417981ba83df07ac07c41dd95a200345bc81bd95aa101454c41a787ca277a0cac03f0311040e00d810303090646007818983f20eda081c1891452006c4fb814f141e11b451982050206044a0c4c15b145906162378a0682b7119c00dc1110035052e1548292818f0dcc59e82788037006c503409d88be020202fc00f0549006e00d805f0295006e00d80c708be02720a5c9f7145a283c2028a3080bf056c00d80c71452017c4fb80e1141e062424d831b029609e42dd8b3d0dbe28c413c8b1b0cb207ac22d847311a625ac5178185057d06265078a4d03d608ac0c8415b8036031c514805f13f628f4508849b01c2069a02fc45b16f5006e02f8a2b003606240ad89f5144228342028a2482b728a411c8a350936056a0c4c05f003628a40c489f5144e2884506849b04cd06260638a2b00be006c51489f704ba126c1e6831b04f2189459e8a2d029e0a3c0ca86d50dbe0e34129814f093608d433c81ef04122c1c26b84df0dea044c0de81ff031214a4322859716fa077410c425d943629140a78a29040608ac08942399452280411c826d13fd006e00d8a1c8323080c07f401b80be28ac0638191002628a4115825d00360f3414c8a3084bb08ac009831b16161ad40168a2e8037292400d8a4c832328a45008239093627f415a823b046a00042e5866f0321069e0d38a3a838309cc1e541a785ee09e202fca1d13ee28a402f8a2d145e065624c820904ba283a093c20906da09da02fc0c7145627dc514805f002628a40e0801b1461017e29d801309b6017c1ba8263032a07d42d180170a460e6c0c084d3034d000e0018126857f000c32a40b1800602c2082c00302090a2e001828a856f000c1c0421980060862159c00307650aae0018366827f000c09f42a580060ea206ec00301b9077e00181de8137000c04d42598006096214ec0030db9068e00181a282f3000c0bc429b80060e1214ac00307d50a4e001838a8203000c08040238006008a141c0030d950506001814081eb000c07a428180060d6213fc00306ad03a600180e884fb000c1aa427980060ca213bc003063d08ee0018304846b000c180420980060be20fcc00305d5001e0018006839b000c16841c380060ba2018c1710061064624c801b005a27fa00dc00309320dec00d869482b7000c201823a81f3000c0ad40c7940e28cc06389f7145203e4104415584961984126414b84fa19a203ac62f00e903e607c814b13ee031c514822b02aa28d412683750cd225aa0aac00304ee0be20a5c0f9018e27dc0a58a29147a28dc508849b029e070a0a5c0031452052c51e8a3b1422126c0aa414b945228f4508849b039a052c4b640c781f227dc06381911486026452584051431064606389f701f228a404c8279029e07e40c8823484f329040018a3f142612640aa41f99482291c0fc8a16818f28cc07c89f7145209fc5188a2f018e2c6c13c8a0e84ff116c5bc427180060a5207cca3301f209c4515427d86ea0932138c003145228d424d8329167a09be1c986de84db126c14c426780060be412ecb0706fd0826001822b05f22c1c1048397145909460a7821a8457126c24c8a4883a701c450e41c1948e0dec02f40f981f228ca02fc05f04a20704183880e81f3281c51481d301f227dc0388a210456288a07cc1d3145227dc50e866d145e03e451841d39452074c4fb8a2d145e07e4507423b945a28c450781eb051d074e50f8a2913f619b4009823b093228540e98a468477000c17c8b07141e000c102823a82ab07ac102815484772c0c0cd87bd166508d65098a150457053c114c4990437082408941f9840a12640f1c14f0225074e10282fc81f3126418e80f8839b05340e1c205022504960928642818307ec24980e301820492017c1fb0926038c0178124830b15f40f1818509d208ec0de821a830b000c011857d0632197c276416388c6135c0fd838904c60b2a0a5c2f301c504961c482cf0bf1048e0f580d28227000c26740ff8006055206cc00303f1034e00583f2818f000c24c8328817f0f641eb8255017b)))) (q (q (ReplayFast.packedGroup 6 0x29602180a481eb003407a4077878e01da086c2b70552008a029c0530749041e1ba8b488207125c532410194e2125c53740f980f22a4a077c13f0d4a0aca076c49715e103162f080c480cf010c101806681cf002415240d180720024068406781da09041e98066800707bc00140d18506034407c40db82660b2409a40d183ce0eba066c1f1173d032624c849b14e9031e10381a2800b114400240bb805e058a04fc32b013d00de1ff8036805f00bc0d640b5801a2de2013c11d004d022623082ca80ff081c14a402d804e012c52f807f0096040c01680890726179c0f7868a8113003401380b480ff009c530402d94a6009e025802d00fe009c57780270192031c03f802d0406036c57d4027809601fc56280c9018e01fc013837f080a0034005800f002626c410a80cd011202ec1ea822d04662acc56a84d901dd03362eb80d081930334016804b158e032406340d1831a264a066c165018f2a6403fc04b0206039c101807f005a009c06383cf01a20e4c066811306e503d6005808681df0e2428340e78096040c03f80ef029e039c07a40ef805a2a6a073c3930d6218cc2f340d5879e02961c3866106d101fe03f802704060294063c37f0c6e2c6c1a981e4814b012c0168ac6812f12640634087836619840ab402d804e0354007800b010e260c01689b0810f025c06a80870096040c005800d10d6039c05281531315039e009800d10d6040455d40d5812e021c064c04b0206010c0ef40978096040c0438043012e009c0778007001e002c4d4802d12f5025e043804b020600344358043079e01c455083ad0016088a043c04b100e01fc562800d03fe021c56581eb03622604334837505cd021e0388ab080ff012c54b407382e209ea02dc1c904f900c6334805b025900b610a8087011202ec01840278096040c01689df005a0324009804b004e01cc02183cf13ae27844ed810d037500b6064804b004e01cc01681a70016004c02183cf00fe080c076837f080a18e431b85db0bba2d0c58d88b901aa0dc458081e9012d01fe1e7800d01da057c03f402d9532039c0a780ed005a03d600687cb1541039e025802700e603b407a83930cce2d4c2f340c98096009c03980c90096009c039800d01ce041c0ca81210ca618e40ae87cb15f9041e0ca800d0f960862073c02701ce009c0258073008609fc30a81210d6618e42a583cf020e0eb415580dd049e03d40a786f5072e067c0ce82010486196c23d843481eb009c068c00d00ff1f2c56f4073952e2774562800d01da074c3e5863900e62b32016c3df0d61009e02580d1005a009c03f800b13be25944ed80a513ad01fe03f814d008607e431c800d13ae1adc43589e680ff00b44ef896500fe276a013c04b01a204ac021800b0502180c2df80070cf603d431c814d005a00340a5820b043a0f3c0ab837504aa0b8c1728319004e0c2a0a5c00d15321f2c0ee412b8096034401681fd044608ac0958187130504ae00683cf02961f2c095898a829721ac0a5422b801a2acc1e787cb01da057c55d422392f22a5454c812d0cd20c641ba8407153907f6021812103fa082c10e815706ea19a44038079131108763298639001a21ac0ae8ad68417010c03c8807157107f64bc8a95153201fe03f8668805b01c44ef80710026010c01640d193ba003401f80d1029a03d431c8a970d6e1f2c56640d1801a07f456289810cd20dd406881ff90d62b320fecab100e22b120f7c5d70bc205720e9c37f158d06ee20289e4821b117c1c489e3021a0b8a052c0a50295069e568837f032f175c0c68ad2830f012c22d82f310d62b140718ad715a601ac102849901fd03ae17980e315a902763e5809d043a097c0754175802e0586229802082a70f3c089839306e5052e1e7812d0cd20c641ba81a106e2126457281138d1617843418b070d6e047c354410d86320b4a080c013040a2adc06dc49901b503be0c68aaa81cf0654568402d95a62a6424c810100f2048433886bd15aa18e432984d902ba2b5c016889d15650326021818913c1016e1ba83e08097016c530805b009628aa02dc05b019201be198831507b201bc38140a589b6227202dc05b014a27da06dc0ff023e044a052c3510149032602d81d2816308140b040a580b602944cd89cb001e00e40738079031228cc51880e11459029602d8a0e811700e4003405b809602fc058805b014a10fc045405b80b602c6058804b139e03b416b800d016902fe0388a5a816b1f2c53440b18096294a052c0a506260c5c1ec8192814b0d1c0298193050d01e60fc865303d6052c2a6404b82a6012c03c8013001e002c05280b112fe25e404c83310e06262418a83d906be116c20289848163054c02580790026003c00580a503fa054c02580790026003c00580a501ae276c54a820301da109c2ed83ef016a2aec1c681750512036a052c9ad12be269c04c89b7080a095c4d9865308b619a45a18b7b06ea1afc4dc407980960f9403c804b02a602fc05280b1007e278420289d6817f026403881a681730cc411181ba8163062414280b9153502964f2819515b901e6025815300f20f9405280470162276c54a803f03dd02c60ac820b0161029633689e5007e029426d889d0191011e1988703062a116c02382de8163001c0424079809619b40a980bf09b622741f280c900f205640f58ab70162) (ReplayFast.packedGroup 6 0x117c1a2808100920402001c00106a2000405c8045000600a400d803107a20102014c01b00620f44014849704822a72001c0010562000c0228137009a119c334805909ba0dd41a285a9062e018426283c3033606dc10685250a560e1c1b886810b761a0c583868b027200e4003812b047d00e6007811f09d6272424b89c6800700040488045000600040488045056204dc026846700b213742d48345062e01845d684c50786134c0db803906ea0dc4345838700ea05740af800f011500e65c581ed0575000e001811300be00e413e405f892e08fc54e8ae302ae26d201cc075037e2612001c00300be00e44ec815d024627c201cc00f00720a940c481191329017e4d589630246272202cc45b00660142020c23504fa08ec1c3862f0bae20c402081bf0dea003c0cd8067136d01064d9805f13c100a624b823f01ba26d200dca2d1396266c09581908003011401480010036117c040804115de2bd45528af3040a03b40f14041808a000400d845f010200a40208acf029e2a5c566837f0726018c10d86390ab21a7a020c45f01022be45538af7040a0e4c1078a2880370114000801b1596101454b401b8052000456340038036053c001401b84e22652001c27d011a18bc03a819b0f06023a000c029008a010422f808100022b6454c800315ad0006163831900d6006c24d824b015209f400081bf1365006e02c806b01c60bc416383190712117c19a8049003501ae5708aed029e08a4573405981c60b1c1b182fb08720ef402c82c706320e24002801a80b326345518ae115da002c058401b8542006a020c029008a01040de8ad0808301140148031093609e402c827d0bc208d45a1831b0c4a0f34162824d0dbe0e8c020814f011a06fc0cd800100ce092c0fb8933125e2b8c1a7832108162e5a033c17d0302060c11b82270215010656e8257153500c65518ae1080a2baa014c029158a00a401883890cd20384022898315ae2a640a681970d6d00a60188045008203841c4866901c60b941638981159a2a5c0a6800b040a1adc31c86370baa2c6c01486a9016e050c0f382ce808300c41638319071219a4070804500ce0f3424d846708b601040dc887902fa08dc0c180cd0c3a262c04e897880830da4138804112c9019e5768aa3131a08140a6813b0bae0634573403180620114033866901d60dd456c8a9900d6095c32685bb09da15f45694067806201144c18a9900d6034a018c04500622a5c5658acf03d6034c12b89810c9a19a42dd837509da15f45644031808a019c064803102b5019e033849b01a1019e233845b01a20f3403381b910f205f411b8183019a18744bc8989012a261a066c62d0c5219e441885650b2e131419e834b06120c641af4067819a25e44b2806702b503465518aeb02462632066c45b0016021c0ad40c98936126457340c382a62b3a052c04113cd023e4be8997011e265202bc00901dd0116532801d808a015c00e8351026e019400e80ab0306017418c89e900462792032c02f0206033201ac16f05e600d202bc09706a2015c530845f010229ac52f8a53013a29a202bc0c900ca015c5358279167a08ec41885cb14c6297c4718a67079a15f41378387056e0dcc2b0810906f20ddc1c881c080cb025c0648879046e0a7452a405794be29ac1e6845b019202940ad404580ca025c2318045018618f402b81671096008400e805d10b6059435380a3868a005c261401d88c6034424b80d9152e118c00e4057826e033407382ff00ba02ac18c83310306028c24b80571319028e23180a3004609f454f80c515d1028e23180a304fa031457640e781a2125c2318235025a08f407340d1824a2b3a066c493035a03340ea8176818701140328097027a030c03280d1092e118c06c8a9681cf26bc073898082cb0cbc19580bd042104f60618065159e034623684630c7a017405581710656061c0e8813d084a0efc0e381f1002e09ac25f40c3825a0492022c065012e040c02284dd00990116032809701a2125c0c981950186118c0328045047a03cc4de898f145200240bc40c380ca025c231863d08d202fc11e801701e628a41e8824102ca062c01085ab098a12fc1b0834d04b6030c171848706ea06bc099419581e62a5a0c9c12d01a1059623182cc825b125c231828b003b2a641e6801d047a269a068c125025a118c11e8065008a03cc4c880d1137d04b655480f3817e118c31e801700ba02ac019832b031609ac1a282248147118c554897d00ba02ac11e823b0632060c4d585c501e5015e0e689ba808b04b402280570145049624c828b1545040e1c480e3035a0b1c0fd8489006e028200ec03d003901ee03d80b8819b07ec09240bf82da0332024c4510091025e5308111012e293a04ec1ef0d1609ba04bc0bf0206012c52f8a5313ee025c0b28a68812f012c52f83cf013a0e3404b8a648207294c535810301d1061e02883b105c105c623685a906d500ce195832f039e0a9c019416583de063453240dd801e0372080c317062606d419581a8819303240804091866209d4381831501220d141fc83dc82c7075c18a8317068a064a0afc961092e258a0aec969092e259a0abc03900f1054e24b8ac881ef03dc2a6414b877e0bea09ac071157902e600680b8818f0e4c063412b807200fc4cd412180721102089c00f0016257a06ac04301a9)) (q (ReplayFast.packedGroup 6 0x840028029001a115a014c56b0ad2159c01c401780660c0c04b8029002e0084013817f046e29ec013897114ee2a2408780d7134100a600b8021000a009c53d802701322a2a00bc3030042014400982c500e205fc1818b6d02fa06ac002819b004e29e45488a0913aa2a4c01481c3100e005a028c0130042009c26f805300260b14042815902920a6c50140338042009c53b8021004e2a2401980208053009c5bd8b7907b60e74028802880670d4404b8005004e003405a8b7b08ae0f6c1ce8033005201640c081b701f601460288a8480b30e7401383db000a0d441228b6d02f615bc25f88b103b22e840cc817502c601444ba82f500e50146109814900e20f8a019c00d000a0d44028832b00ae0c5c01b834502f600cc053405786560f6418880331091014e02b8a09007e2752013c0110095008602c8053004204440298011004d01660298059107e0f2202cc053048a01640c582bc80b3091415740538046014a02bc0f914f1014e088804d80921264541404982222a22013c973093225da011c02714be0324008802709322992002c049000200142378049004608c44d0800f08da2a34026835114ee274c0638a06804711bc026804908a22a24541818509320352002c00508de293a00cc17b003203c4321400588de01240298a8308da015c54780ab00ba00140c183191512008c545405788de29dc23784550092014c5418a0708da2a341a880af07b6084c06587bf13a5014e2378467150e014c237846d009a11542288a89093208d45a18a8d07b6081c0a080df0d7e03fc29586211515014e2378a76809b11bc54280010093015c026804900a611b40088a5d004e2b0c5608abf092e094202bc04d08da2aec026804900ae004452d80271579015e0268a1d07a22adc24b811680a701342338ab4809b119c0388ad1009201c40268053004e2b640df804504f9014e038804900222982026c01100262982024c04908de011a024c46f1509011e0388a7a808b125c569403d82fa130c0ec803c807306044288316806f060402383168053281450480691415009612083d101ed0016055818f00ba0cbc19580050d3a09ac014400580ba00dc055818f065e0cac230800508aa04041a2805502e6020c1dd80a103e600e2002c0ab00ba0cac2128045031e0cbc2308457004a07cc0ed826b014605cc002402988ce00a41a2805502e60a9a022c0ab031e01741958461009209ac0518173008901260b5869a808f12ec03b402588c2190c0128ba2808b0b8c17082f103a1010624b8ab6807b0c4c11283650985006e51a8497145d00460008011152a006c00080110406287455b829515790046006823d001a01c400d804100620114008803b007901164e284971381010603880d91352016c508403d83be2abc24b8aaa806328f424b8a38804b036c04482330159006e012801b153100960388024805b000454a402580022a5400dc01b00022acc101812f084e26c415c8a2a803700940a38001005a006c4da8011007a077a016c01b156d009603880011562080c0978427028626b40c5818f06a205d44ed82a5001225fc010c00d1095006e24c80e8802f0cf41be40078c7a059c425802080030004016801b0002001c0128030800f0004231823d008e01042318001000e04dc54c87cb002e118c11e89a712f200240228499153901160438a0e8083001c54b401d852e1b843a340078002118c003823d008d001e0008031026e000400d8041002e118c11e8007003a08140228499130e26d44f1803d00ad01164c089dd135e2b1c0a88009027d007657284991599001e231827d0092001c06280a48037000423180bf0c7a006c0228021003a091c23385a7036e12fc01484d1069a10bc20b8858800f0314003898b001226e2024c0c515990096231805d065e0cac0558049031605940e781c50296071c0f8802504c20602024c43100a5011e231863d037221e41668247031605d442581f11746024c11040458c7a02fc00d812902c1010600084630f9500c6055818b00ba09a419580af08c618f40ba82a303e22e8c0d281cf01f60f641a285a50845005e231884b0c7a059c00b8021048e169c109829101fa032c22a88228053005c262401d88c618f405f805d065e02ac02c818b04d60f641308858800703240614001826e0004032800108c6047400e800306a200a443c823715922b9c5718a9d053e126c03e402995e22bfc555849b01b1000e000811d003a2b4c0018001023a00742318a2f15922b9c02181548037062c0b481308007000400d8029023a007402e83310156060c18c80028053017419580ab084a118c31e884b02ca09ac051401b81e60002001c9b513c607344c3400180020d440008003058e20ec197845f0712027c071801b00820004018800380020d4400080b90052000c0228ad915a22b4c4d88497001e049a014c00300020164022804708b6014418c834508ce0c5c1e18419098a066c0248029024227b44f789eb020a2732024caad155e043455540298136003c4e189c5138204144ce40038002000c1a882c710760cbc071845f0712027c014803100830bec21883bd01060014050826503ea00e600b80a702f900c602c82c71076117c1c48b4901c60d1423383170562106426284bd0356005c0f680b280530b1c19780e30712006e33482f1017a) (q (ReplayFast.packedGroup 5 0x14003801d001a1f2c5bc8a8d00da2a2a009c0070222293a008c00700910026008800d10d6004c00c8007028a000c00e83db12e22a34503820700362a0c03d89a100760a3400483ad0ab62c6c23f401b800e00640a28a89140e004c4b8800307b6003400d80230646033a009c013003219a41ba82f30022001c0a2801d00060034527801f151607ac173886b1519007e0718018802700d400c40118032001c0a2801f0022293c01a89708023009c0a2800700222a2c0128019003a000c0068a0704820f4454480210afa002c14680131506041c4d0401180320044013c01f000e051452740118d3a0042012c145000e2a3a00fc007028a2a3c0a280071512281c0038145003a000c12083d1071e005c1998a8a8033000c0038145008d001e003801d04062c0c0cd87bd00320072003cb07000d00760888a77000601c40164017801a020454640039532000c0888a84802300bc060400f940e2a3c008818314ee09045448a8507a201c41c78a7b151a017405d8319151615f401086b9001d00462a5821f001a18f2005c01115162a1400e86f1092607ec0d6802500860f4c005857b169e26841918017003e0dd410b84d707b5007633c8b43093a007453d401180860f4c01381cb0de219e45a18011063a29ec00e8a84804f090453b402580860f4c23182b514f500060008024803b000400e4023800203d2010c0010491007e000802a803700040f0401980020a7200bc0010341005600080de80270004446401180020c32007c0010955002e0008562800f0004104400381d2000608880010006005400f800f0016001c001800114f629dc4e98a07002200fc00289a1013200245458079012e02ac231805d0316063c1978175002605b4099822f055a03940278055062d004e055818f08c6115c014809900ba151c19588490066045400c88508023002c0378002801f01c40038a848017001c088800e800f0044001804b000e011456c4007800600440258001000e002c08c8015003e08fc1f3801a800f00440018001002a007c04b400382220134001801100450006003800302220004003800f951e125c54440018002125c54e80130022003c03881df002e000424b8007006200fc4f54001800e2b6400380010269004e0008041006d003e0108497002e025c00980070222003c0138037800e000455e4027950202e44d24021802e025c0078013022200844d1807b14f9008600b80970026000455b4017800e0d4400140078222005c0108027007206040db8037001a001c1d5896e806f0014231805d006e115c2b480568073008400b8247004e003400389708067046c01e4017802e) (ReplayFast.packedGroup 2 0x10012001c0888a8680030444000801300060014003801d001a002c54785eb0f962a2c00a8a8c801700442a58007003a281c0078a830482002a000c011000e00740888019151e0004545801700fe281a000c0030222001c00e857d0002281a00cc0030222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20840 : (runProg 6 (evenMask 217) (s20840,get4 s20840 0) p20840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h35 h50 h51 h57 h69 h73 h74 h75 h85 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5303,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u11 Z1368 11),(R Z7410 u77 77),(R u11 Z1368 11),(R u11 Z1368 11)⟩,(R u112 Z2389 112),Z3399⟩,⟨⟨Z377,Z5849,Z377,Z377⟩,⟨(R u96 Z1599 96),Z7596,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2670,Z3697⟩,⟨⟨(R Z774 u77 77),(R (R (R Z6500 u35 35) u89 89) u99 99),(R Z774 u77 77),(R Z774 u77 77)⟩,Z1879,Z2993,Z3880⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z6848 u35 35) u99 99),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2176,Z3165,Z5071⟩⟩,⟨⟨⟨Z158,Z5507,Z158,Z158⟩,⟨(R u32 Z1430 32),(R Z7447 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2437 112),Z3454⟩,⟨⟨(R u74 Z498 74),Z5978,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1642 32),(R (R (R Z7703 u35 35) u89 89) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z3762⟩,⟨⟨(R Z905 u50 50),(R (R (R Z6574 u35 35) u99 99) u105 105),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1932,Z3046,Z4617⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R (R Z6962 u35 35) u99 99),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2242,(R Z3236 u55 55),Z5143⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5674,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1485,(R Z7476 u77 77),Z1485,Z1485⟩,(R u112 Z2482 112),Z3514⟩,⟨⟨(R Z616 u75 75),(R (R Z6136 u35 35) u99 99),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7752 u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u119 (R Z2836 u117 117) 119),Z3827⟩,⟨⟨Z969,Z6626,Z969,Z969⟩,(R u119 Z2006 119),Z3087,Z4848⟩,⟨⟨(R u32 Z1209 32),(R (R Z7017 u105 105) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2287 112),Z3317,Z5192⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5738,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R (R (R Z7532 u35 35) u99 99) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2557 113),Z3615⟩,⟨⟨(R Z694 u10 10),(R Z6358 u89 89),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7786 u35 35) u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2958,Z3861⟩,⟨⟨Z1022,(R Z6726 u118 118),Z1022,Z1022⟩,(R u112 Z2064 112),(R Z3126 u57 57),Z5053⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z7139 u35 35) u99 99),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R (R Z2347 u77 77) u105 105),Z3339,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5309,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u11 Z1380 11),(R (R Z7416 u77 77) u105 105),(R u11 Z1380 11),(R u11 Z1380 11)⟩,(R u48 Z2405 48),Z3432⟩,⟨⟨Z385,Z5864,Z385,Z385⟩,⟨(R u96 Z1603 96),(R (R (R Z7600 u35 35) u99 99) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2674,Z3704⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6512 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1892,Z2997,Z3884⟩,⟨⟨(R Z1119 u21 21),(R (R Z6853 u35 35) u99 99),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u74 Z2182 74),Z3176,Z5097⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5540,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1444 96),(R (R (R Z7453 u35 35) u77 77) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2461 48),Z3491⟩,⟨⟨(R u11 Z518 11),Z5998,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1647 96),(R Z7711 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2757 u50 50),Z3767⟩,⟨⟨Z920,(R (R Z6580 u35 35) u99 99),Z920,Z920⟩,Z1950,Z3051,Z4739⟩,⟨⟨(R u85 Z1177 85),(R (R Z6985 u89 89) u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2254 48),(R u119 Z3254 119),Z5147⟩⟩,⟨⟨⟨Z260,Z5694,Z260,Z260⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7482 u77 77) u118 118),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2487 112),Z3540⟩,⟨⟨Z627,Z6158,Z627,Z627⟩,⟨Z1730,(R (R (R Z7771 u35 35) u99 99) u118 118),Z1730,Z1730⟩,Z2852,Z3832⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6668,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u119 Z2019 119),Z3104,Z4904⟩,⟨⟨(R u32 Z1218 32),Z7035,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2308,Z3321,Z5211⟩⟩,⟨⟨⟨Z309,Z5746,Z309,Z309⟩,⟨(R u96 Z1559 96),(R (R Z7537 u35 35) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2603 113),Z3619⟩,⟨⟨(R Z721 u77 77),(R (R Z6414 u35 35) u99 99),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1834,(R (R Z7794 u35 35) u99 99),Z1834,Z1834⟩,(R (R Z2968 u50 50) u57 57),Z3866⟩,⟨⟨Z1028,Z6747,Z1028,Z1028⟩,(R u112 Z2073 112),Z3143,Z5059⟩,⟨⟨Z1309,(R (R Z7144 u35 35) u99 99),Z1309,Z1309⟩,(R u48 Z2359 48),Z3372,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5368,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z7437 u77 77) u89 89) u105 105),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2410 48),Z3437⟩,⟨⟨Z404,Z5871,Z404,Z404⟩,⟨Z1624,(R (R Z7613 u105 105) u118 118),Z1624,Z1624⟩,Z2678,Z3715⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6532 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1899,Z3009,Z4027⟩,⟨⟨(R u85 Z1127 85),Z6862,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u11 Z2202 11),Z3184,Z5122⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5586,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R (R (R Z7458 u35 35) u77 77) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2473 112),Z3498⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),(R Z6012 u118 118),(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1652 96),(R (R Z7733 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 Z2822 119),Z3774⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6590 u35 35) u99 99),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1957,Z3056,Z4763⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7002 u35 35) u99 99) u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2261 48),(R u48 (R u32 Z3274 32) 48),Z5167⟩⟩,⟨⟨⟨Z270,Z5705,Z270,Z270⟩,⟨(R u32 Z1523 32),(R Z7512 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2506 113),Z3559⟩,⟨⟨Z638,(R (R Z6308 u77 77) u89 89),Z638,Z638⟩,⟨(R Z1736 u50 50),(R (R (R Z7776 u35 35) u99 99) u105 105),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u119 Z2872 119),Z3852⟩,⟨⟨Z999,(R Z6680 u118 118),Z999,Z999⟩,(R u48 Z2035 48),Z3109,Z4916⟩,⟨⟨(R u96 Z1232 96),Z7097,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2314,Z3325,Z5236⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5785,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1575 32),Z7545,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2616 113),Z3641⟩,⟨⟨(R u11 Z737 11),(R Z6432 u118 118),(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1859,(R (R Z7798 u105 105) u118 118),Z1859,Z1859⟩,Z2979,Z3871⟩,⟨⟨Z1035,(R (R Z6809 u35 35) u99 99),Z1035,Z1035⟩,(R (R Z2108 u9 9) u57 57),(R Z3152 u117 117),Z5063⟩,⟨⟨(R u74 Z1347 74),Z7171,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2363 48),Z3382,Z5266⟩⟩⟩,⟨⟨⟨⟨Z153,Z5453,Z153,Z153⟩,⟨(R u32 Z1419 32),(R (R Z7442 u77 77) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2430 112),Z3447⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5942,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1631 32),(R (R (R (R Z7698 u35 35) u89 89) u99 99) u105 105),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u49 Z2687 49),Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6552 u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1924,Z3032,Z4123⟩,⟨⟨(R Z1147 u118 118),(R (R Z6892 u35 35) u99 99),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R (R Z2237 u75 75) u99 99) u105 105),(R Z3232 u55 55),Z5137⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1472,(R (R (R Z7469 u77 77) u105 105) u118 118),Z1472,Z1472⟩,(R u112 Z2477 112),Z3505⟩,⟨⟨(R Z591 u10 10),Z6080,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1656 96),(R (R Z7738 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2832 119),Z3814⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6596 u35 35) u99 99),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R Z1974 u118 118),Z3078,Z4778⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R (R Z7007 u35 35) u99 99),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u112 Z2279 112),(R u112 (R u96 Z3300 96) 112),Z5184⟩⟩,⟨⟨⟨Z293,Z5720,Z293,Z293⟩,⟨(R u32 Z1533 32),(R Z7519 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2550 113),Z3566⟩,⟨⟨Z671,(R Z6328 u77 77),Z671,Z671⟩,⟨Z1755,(R (R (R Z7781 u35 35) u99 99) u105 105),Z1755,Z1755⟩,(R u113 Z2924 113),Z3857⟩,⟨⟨Z1016,(R Z6688 u118 118),Z1016,Z1016⟩,(R u48 Z2048 48),Z3119,Z4940⟩,⟨⟨(R u96 Z1242 96),(R Z7127 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2335,Z3331,Z5253⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5813,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1579 32),(R (R Z7581 u89 89) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2648,Z3668⟩,⟨⟨(R u11 Z743 11),(R Z6496 u89 89),(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R Z1866 u99 99),Z7807,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2988,Z3876⟩,⟨⟨Z1041,(R (R (R Z6830 u35 35) u89 89) u99 99),Z1041,Z1041⟩,Z2142,(R Z3157 u117 117),Z5067⟩,⟨⟨(R u74 Z1352 74),(R Z7403 u77 77),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2378 112),Z3393,Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5304,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u11 Z1374 11),(R (R Z7412 u77 77) u89 89),(R u11 Z1374 11),(R u11 Z1374 11)⟩,(R u48 Z2402 48),Z3424⟩,⟨⟨Z378,Z5852,Z378,Z378⟩,⟨(R u96 Z1600 96),(R (R Z7597 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2671,Z3699⟩,⟨⟨(R Z775 u75 75),(R Z6504 u89 89),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1880,Z2994,Z3881⟩,⟨⟨Z1095,(R (R (R Z6849 u35 35) u99 99) u105 105),Z1095,Z1095⟩,(R u74 Z2177 74),Z3166,Z5072⟩⟩,⟨⟨⟨Z159,Z5508,Z159,Z159⟩,⟨(R u32 Z1431 32),(R (R Z7448 u77 77) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2453,Z3456⟩,⟨⟨(R u74 Z501 74),(R Z5986 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1644 96),(R (R (R Z7704 u35 35) u89 89) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2750,Z3763⟩,⟨⟨(R Z906 u50 50),(R (R (R Z6576 u35 35) u99 99) u105 105),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1934,Z3047,Z4619⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z6966 u118 118),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u48 Z2243 48),(R u119 Z3248 119),Z5144⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5679,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1488 u21 21),(R Z7477 u77 77),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u112 Z2483 112),Z3528⟩,⟨⟨Z621,(R Z6142 u105 105),Z621,Z621⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7753 u105 105),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u119 (R Z2837 u117 117) 119),Z3829⟩,⟨⟨(R Z984 u81 81),(R Z6632 u105 105),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2007,Z3088,Z4854⟩,⟨⟨(R u32 Z1210 32),(R Z7019 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2295,Z3318,Z5197⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5743,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),(R (R Z7533 u35 35) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2558 113),Z3616⟩,⟨⟨Z695,(R (R Z6365 u35 35) u99 99),Z695,Z695⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7788 u35 35) u99 99) u118 118),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2959,Z3862⟩,⟨⟨Z1024,Z6730,Z1024,Z1024⟩,(R u112 Z2067 112),(R Z3130 u57 57),Z5056⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z7140 u35 35) u99 99) u118 118),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2349 48),Z3341,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5312,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,(R Z7420 u77 77),Z1395,Z1395⟩,(R u48 Z2406 48),Z3433⟩,⟨⟨Z392,Z5865,Z392,Z392⟩,⟨(R u96 Z1606 96),(R (R Z7602 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2675,Z3706⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6516 u89 89) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1893,Z2998,Z3885⟩,⟨⟨(R u85 Z1122 85),(R (R Z6854 u35 35) u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2183 u105 105),Z3180,Z5104⟩⟩,⟨⟨⟨Z185,Z5541,Z185,Z185⟩,⟨(R u96 Z1446 96),(R (R (R (R Z7454 u35 35) u77 77) u99 99) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2466 48),Z3493⟩,⟨⟨(R u11 Z519 11),(R Z6002 u105 105),(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1648 96),(R (R (R Z7713 u89 89) u105 105) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2759 u50 50),Z3769⟩,⟨⟨Z922,(R (R (R Z6582 u35 35) u99 99) u118 118),Z922,Z922⟩,Z1951,Z3052,Z4745⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z6991 u89 89),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u48 Z2255 48),(R u119 Z3255 119),Z5152⟩⟩,⟨⟨⟨Z261,Z5695,Z261,Z261⟩,⟨(R u32 Z1520 32),(R Z7486 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 Z2500 49),Z3542⟩,⟨⟨Z628,Z6162,Z628,Z628⟩,⟨(R Z1733 u50 50),(R (R Z7773 u35 35) u99 99),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R Z2864 u55 55),Z3842⟩,⟨⟨Z989,Z6670,Z989,Z989⟩,(R u119 Z2023 119),Z3105,Z4909⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7073 u35 35) u77 77) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2311,Z3322,Z5217⟩⟩,⟨⟨⟨Z310,Z5749,Z310,Z310⟩,⟨(R u96 Z1560 96),(R (R Z7538 u35 35) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2605 113),Z3620⟩,⟨⟨Z724,(R (R Z6416 u35 35) u99 99),Z724,Z724⟩,⟨Z1844,(R (R Z7795 u35 35) u99 99),Z1844,Z1844⟩,(R (R Z2970 u50 50) u57 57),Z3868⟩,⟨⟨Z1029,(R (R (R Z6784 u35 35) u77 77) u99 99),Z1029,Z1029⟩,(R u112 Z2074 112),Z3144,Z5060⟩,⟨⟨Z1316,(R (R Z7153 u105 105) u118 118),Z1316,Z1316⟩,(R u48 Z2360 48),Z3375,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5389,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z7438 u77 77) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2411 48),Z3439⟩,⟨⟨Z405,Z5872,Z405,Z405⟩,⟨(R u32 Z1627 32),(R Z7615 u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2679,Z3719⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6534 u35 35) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z3023 u51 51) u57 57),Z4031⟩,⟨⟨(R u85 Z1129 85),(R (R Z6864 u105 105) u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u11 Z2205 11),(R Z3208 u118 118),Z5127⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5597,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R (R (R Z7459 u35 35) u77 77) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2474 112),Z3500⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z6020,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1653 96),(R (R (R Z7734 u35 35) u99 99) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 Z2823 119),Z3799⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6591 u35 35) u99 99),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1959,Z3074,Z4773⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R (R Z7003 u35 35) u99 99),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R u112 Z2269 112),(R u48 (R u32 Z3280 32) 48),Z5173⟩⟩,⟨⟨⟨Z272,Z5706,Z272,Z272⟩,⟨(R u32 Z1530 32),(R (R (R Z7513 u35 35) u89 89) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2508 113),Z3560⟩,⟨⟨(R Z639 u9 9),(R (R (R Z6313 u35 35) u77 77) u99 99),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1737 u50 50),(R (R (R (R Z7777 u35 35) u99 99) u105 105) u118 118),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u119 Z2873 119),Z3854⟩,⟨⟨Z1005,(R Z6682 u118 118),Z1005,Z1005⟩,(R u48 Z2039 48),Z3113,Z4926⟩,⟨⟨(R u96 Z1236 96),(R (R Z7098 u35 35) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2315,Z3326,Z5242⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5788,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z7551 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2628,Z3656⟩,⟨⟨Z739,Z6440,Z739,Z739⟩,⟨Z1860,(R Z7801 u105 105),Z1860,Z1860⟩,Z2983,Z3872⟩,⟨⟨Z1036,Z6810,Z1036,Z1036⟩,(R (R Z2109 u9 9) u57 57),(R Z3153 u117 117),Z5064⟩,⟨⟨Z1348,(R (R Z7400 u77 77) u89 89),Z1348,Z1348⟩,(R u48 Z2364 48),Z3384,Z5267⟩⟩⟩,⟨⟨⟨⟨Z154,Z5459,Z154,Z154⟩,⟨(R u32 Z1420 32),(R (R Z7443 u77 77) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2431 112),Z3449⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5951,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1633 32),(R (R (R Z7699 u35 35) u89 89) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u49 Z2698 49),Z3759⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1927,Z3035,Z4147⟩,⟨⟨Z1148,(R (R (R Z6937 u35 35) u77 77) u99 99),Z1148,Z1148⟩,(R (R Z2238 u75 75) u105 105),(R Z3233 u55 55),Z5138⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5657,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1473,(R (R Z7471 u77 77) u105 105),Z1473,Z1473⟩,(R u112 Z2479 112),Z3506⟩,⟨⟨(R u74 Z605 74),(R Z6084 u118 118),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1657 96),(R (R Z7739 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 Z2833 119),Z3816⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6598 u35 35) u99 99),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R Z1976 u118 118),Z3080,Z4779⟩,⟨⟨(R u119 Z1192 119),(R (R Z7008 u35 35) u99 99),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u112 Z2280 112),(R u112 (R u96 Z3306 96) 112),Z5185⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5724,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z7522 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2551 113),Z3589⟩,⟨⟨Z679,(R (R Z6332 u77 77) u118 118),Z679,Z679⟩,⟨(R Z1759 u97 97),(R (R (R Z7782 u35 35) u99 99) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2930 113),Z3858⟩,⟨⟨Z1017,Z6704,Z1017,Z1017⟩,(R u48 Z2050 48),Z3120,Z5001⟩,⟨⟨(R u96 Z1244 96),(R (R Z7128 u35 35) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2343 u77 77) u105 105),Z3333,Z5254⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5815,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z7588 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2650 u50 50) u51 51),Z3670⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R (R Z6497 u35 35) u89 89) u99 99),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R Z1869 u99 99),(R (R Z7818 u105 105) u118 118),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2989,Z3877⟩,⟨⟨(R u85 Z1070 85),(R (R Z6832 u89 89) u105 105),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2144,Z3158,Z5068⟩,⟨⟨(R u74 Z1353 74),(R (R Z7404 u77 77) u105 105),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2385 112),Z3394,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5305,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1375,(R Z7413 u77 77),Z1375,Z1375⟩,(R u48 Z2403 48),Z3427⟩,⟨⟨Z379,Z5859,Z379,Z379⟩,⟨(R u96 Z1601 96),(R (R (R Z7598 u35 35) u99 99) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2672,Z3701⟩,⟨⟨Z777,(R (R Z6508 u89 89) u105 105),Z777,Z777⟩,Z1881,Z2995,Z3882⟩,⟨⟨Z1114,(R (R Z6850 u35 35) u99 99),Z1114,Z1114⟩,Z2179,Z3167,Z5077⟩⟩,⟨⟨⟨Z161,Z5526,Z161,Z161⟩,⟨(R u32 Z1432 32),(R Z7450 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2457 48),Z3488⟩,⟨⟨(R u74 Z504 74),(R (R Z5994 u35 35) u99 99),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1645 96),(R (R Z7705 u89 89) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2754,Z3764⟩,⟨⟨(R Z907 u50 50),(R (R Z6578 u35 35) u99 99),(R Z907 u50 50),(R Z907 u50 50)⟩,Z1937,Z3048,Z4717⟩,⟨⟨(R Z1173 u55 55),Z6970,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2248 48),(R u119 Z3251 119),Z5145⟩⟩,⟨⟨⟨Z247,Z5681,Z247,Z247⟩,⟨(R u85 Z1501 85),(R Z7478 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2484 112),Z3530⟩,⟨⟨Z622,Z6148,Z622,Z622⟩,⟨Z1712,(R (R (R Z7769 u35 35) u99 99) u105 105),Z1712,Z1712⟩,(R u119 (R Z2839 u117 117) 119),Z3830⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6656 u118 118),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u119 Z2017 119),Z3101,Z4875⟩,⟨⟨(R u32 Z1212 32),(R Z7021 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2302,Z3319,Z5203⟩⟩,⟨⟨⟨Z300,Z5744,Z300,Z300⟩,⟨(R u96 Z1556 96),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2574 u118 118),Z3617⟩,⟨⟨(R Z697 u10 10),(R (R Z6366 u35 35) u99 99),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1818,(R (R (R Z7789 u35 35) u99 99) u118 118),Z1818,Z1818⟩,Z2962,Z3863⟩,⟨⟨Z1025,(R (R Z6739 u35 35) u99 99),Z1025,Z1025⟩,(R u112 Z2070 112),(R Z3131 u57 57),Z5057⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7142 u35 35) u99 99),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u48 Z2351 48),Z3352,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z7434 u77 77) u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u48 Z2407 48),Z3434⟩,⟨⟨Z401,Z5868,Z401,Z401⟩,⟨(R u96 Z1607 96),(R (R Z7603 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2676,Z3708⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6524 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1896,Z2999,Z3886⟩,⟨⟨(R u85 Z1124 85),(R (R Z6855 u35 35) u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2189,Z3181,Z5110⟩⟩,⟨⟨⟨Z186,Z5558,Z186,Z186⟩,⟨(R u96 Z1450 96),(R (R (R Z7455 u35 35) u77 77) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2471 48),Z3495⟩,⟨⟨(R u11 Z522 11),Z6008,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1650 96),(R (R Z7715 u89 89) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2818 119),Z3771⟩,⟨⟨Z927,(R (R (R Z6584 u35 35) u99 99) u118 118),Z927,Z927⟩,Z1954,Z3054,Z4751⟩,⟨⟨(R u119 Z1181 119),(R (R Z6992 u35 35) u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u48 Z2259 48),Z3260,Z5160⟩⟩,⟨⟨⟨Z262,Z5696,Z262,Z262⟩,⟨(R u32 Z1521 32),(R Z7487 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2501 49),Z3553⟩,⟨⟨Z633,Z6166,Z633,Z633⟩,⟨Z1734,(R (R Z7774 u35 35) u99 99),Z1734,Z1734⟩,(R Z2865 u55 55),Z3848⟩,⟨⟨Z992,Z6672,Z992,Z992⟩,(R Z2025 u99 99),Z3107,Z4910⟩,⟨⟨(R u32 Z1221 32),(R (R Z7075 u77 77) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2312,Z3323,Z5224⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5752,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1573 32),(R Z7539 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u119 (R u113 Z2612 113) 119),Z3632⟩,⟨⟨(R u11 Z735 11),(R Z6424 u105 105),(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1857,(R (R Z7796 u35 35) u99 99),Z1857,Z1857⟩,(R (R Z2971 u50 50) u57 57),Z3869⟩,⟨⟨Z1030,(R (R Z6786 u77 77) u105 105),Z1030,Z1030⟩,Z2084,Z3147,Z5061⟩,⟨⟨(R Z1330 u10 10),(R Z7155 u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2361 48),Z3376,Z5264⟩⟩⟩,⟨⟨⟨⟨Z141,Z5414,Z141,Z141⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R (R Z7439 u77 77) u89 89) u118 118),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u112 Z2428 112),Z3445⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5883,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1628 32),(R (R (R Z7688 u35 35) u89 89) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2680,Z3733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6536 u35 35) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z3025 u51 51) u57 57),Z4039⟩,⟨⟨Z1133,Z6873,Z1133,Z1133⟩,(R Z2210 u35 35),(R Z3210 u118 118),Z5132⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5603,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),(R (R (R Z7460 u35 35) u77 77) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2475 112),Z3501⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z6026,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1654 96),(R (R Z7735 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2830 119),Z3810⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z6592 u35 35) u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1968,Z3075,Z4774⟩,⟨⟨(R u85 Z1188 85),(R (R (R Z7004 u35 35) u99 99) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2273 112),(R u48 (R u32 Z3283 32) 48),Z5178⟩⟩,⟨⟨⟨Z287,Z5707,Z287,Z287⟩,⟨(R u32 Z1531 32),(R (R Z7515 u89 89) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2512 113),Z3561⟩,⟨⟨(R Z640 u9 9),(R (R (R Z6314 u35 35) u77 77) u99 99),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1749,(R (R (R Z7779 u35 35) u99 99) u105 105),Z1749,Z1749⟩,(R Z2892 u118 118),Z3855⟩,⟨⟨Z1010,(R Z6684 u118 118),Z1010,Z1010⟩,(R u48 Z2044 48),Z3114,Z4927⟩,⟨⟨(R u96 Z1238 96),(R Z7100 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2319,Z3327,Z5247⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5801,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1577 32),(R Z7560 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2645,Z3665⟩,⟨⟨(R u11 Z741 11),Z6444,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1864,(R Z7802 u105 105),Z1864,Z1864⟩,Z2984,Z3874⟩,⟨⟨Z1037,(R Z6811 u105 105),Z1037,Z1037⟩,Z2136,(R Z3155 u117 117),Z5065⟩,⟨⟨(R u74 Z1349 74),(R Z7401 u77 77),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2375 112),Z3385,Z5272⟩⟩⟩,⟨⟨⟨⟨Z155,Z5480,Z155,Z155⟩,⟨(R u32 Z1425 32),(R (R (R Z7444 u35 35) u77 77) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2432 112),Z3451⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5956,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1636 32),(R (R (R (R Z7700 u35 35) u89 89) u99 99) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2736,Z3760⟩,⟨⟨Z883,Z6566,Z883,Z883⟩,Z1930,Z3041,Z4211⟩,⟨⟨Z1154,(R (R Z6939 u77 77) u105 105),Z1154,Z1154⟩,(R (R (R Z2239 u75 75) u99 99) u105 105),Z3234,Z5140⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5658,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1476,(R (R Z7473 u77 77) u105 105),Z1476,Z1476⟩,(R u112 Z2480 112),Z3510⟩,⟨⟨(R u74 Z606 74),Z6092,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1658 96),(R (R Z7740 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 (R Z2834 u117 117) 119),Z3817⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6600 u35 35) u99 99),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1977,Z3081,Z4787⟩,⟨⟨(R u32 Z1203 32),(R Z7009 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2285 112),(R u112 (R u96 Z3309 96) 112),Z5186⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5727,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R Z7524 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2552 113),Z3613⟩,⟨⟨Z680,(R Z6340 u77 77),Z680,Z680⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7784 u35 35) u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2942 u89 89) u105 105),Z3859⟩,⟨⟨Z1018,Z6712,Z1018,Z1018⟩,(R u112 Z2058 112),Z3121,Z5007⟩,⟨⟨Z1255,(R (R Z7137 u35 35) u99 99),Z1255,Z1255⟩,(R (R Z2344 u77 77) u105 105),Z3335,Z5256⟩⟩,⟨⟨⟨Z353,Z5816,Z353,Z353⟩,⟨(R u32 Z1581 32),(R Z7592 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2660,Z3672⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R (R Z6498 u35 35) u89 89) u99 99),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1870,(R Z7821 u105 105),Z1870,Z1870⟩,Z2990,Z3878⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6838 u89 89),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2159 u10 10),Z3163,Z5069⟩,⟨⟨(R Z1355 u89 89),(R (R Z7406 u77 77) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2386 112),Z3395,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5306,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u11 Z1376 11),(R (R (R Z7414 u35 35) u77 77) u99 99),(R u11 Z1376 11),(R u11 Z1376 11)⟩,(R u48 Z2404 48),Z3428⟩,⟨⟨Z380,Z5862,Z380,Z380⟩,⟨(R u96 Z1602 96),(R (R Z7599 u35 35) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2673,Z3703⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6510 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1891,Z2996,Z3883⟩,⟨⟨(R Z1116 u21 21),(R (R (R Z6851 u35 35) u99 99) u118 118),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u74 Z2180 74),Z3175,Z5083⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5537,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1440 96),(R Z7452 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2458 48),Z3489⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z5996 u35 35) u99 99),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1646 96),(R Z7706 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2755 u50 50),Z3765⟩,⟨⟨(R Z908 u50 50),(R (R Z6579 u35 35) u99 99),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1943,Z3050,Z4734⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z6983 u35 35) u89 89) u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u48 Z2249 48),(R u119 Z3252 119),Z5146⟩⟩,⟨⟨⟨Z258,Z5692,Z258,Z258⟩,⟨(R u85 Z1507 85),(R (R Z7480 u77 77) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2485 112),Z3536⟩,⟨⟨Z626,(R Z6150 u118 118),Z626,Z626⟩,⟨Z1723,(R (R Z7770 u35 35) u99 99),Z1723,Z1723⟩,Z2840,Z3831⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6664,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2018,Z3103,Z4900⟩,⟨⟨(R u32 Z1216 32),(R Z7028 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2305,Z3320,Z5210⟩⟩,⟨⟨⟨Z308,Z5745,Z308,Z308⟩,⟨(R u96 Z1558 96),(R (R Z7536 u35 35) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u119 (R u113 Z2602 113) 119),Z3618⟩,⟨⟨(R u74 Z714 74),(R Z6408 u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1830,(R (R (R Z7790 u35 35) u99 99) u118 118),Z1830,Z1830⟩,Z2965,Z3864⟩,⟨⟨Z1027,(R Z6743 u118 118),Z1027,Z1027⟩,(R u112 Z2071 112),Z3132,Z5058⟩,⟨⟨Z1307,(R (R Z7143 u35 35) u99 99),Z1307,Z1307⟩,(R u48 Z2352 48),Z3357,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5362,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1408 u89 89),(R (R (R (R Z7435 u35 35) u77 77) u89 89) u99 99),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2409 48),Z3436⟩,⟨⟨Z403,Z5870,Z403,Z403⟩,⟨(R u96 Z1608 96),(R (R Z7604 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2677,Z3710⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6528 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1897,Z3005,Z3983⟩,⟨⟨(R u85 Z1126 85),(R Z6856 u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u11 Z2193 11),Z3182,Z5116⟩⟩,⟨⟨⟨Z187,Z5583,Z187,Z187⟩,⟨(R u96 Z1452 96),(R (R (R (R Z7456 u35 35) u77 77) u99 99) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2472 112),Z3496⟩,⟨⟨(R u11 Z531 11),(R Z6010 u118 118),(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1651 96),(R (R Z7717 u89 89) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2821 119),Z3773⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6589 u35 35) u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1955,Z3055,Z4757⟩,⟨⟨(R u85 Z1185 85),(R (R Z7001 u35 35) u99 99),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2260 48),Z3264,Z5164⟩⟩,⟨⟨⟨Z265,Z5704,Z265,Z265⟩,⟨(R u32 Z1522 32),(R (R Z7492 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3555⟩,⟨⟨Z634,(R Z6300 u77 77),Z634,Z634⟩,⟨(R Z1735 u50 50),(R (R Z7775 u35 35) u99 99),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2866,Z3849⟩,⟨⟨Z993,(R Z6678 u118 118),Z993,Z993⟩,(R u48 Z2032 48),Z3108,Z4915⟩,⟨⟨(R u96 Z1229 96),(R (R Z7086 u35 35) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2313,Z3324,Z5230⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5760,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1574 32),(R Z7541 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u119 (R u113 Z2614 113) 119),Z3639⟩,⟨⟨(R u11 Z736 11),Z6428,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1858,(R Z7797 u105 105),Z1858,Z1858⟩,Z2978,Z3870⟩,⟨⟨Z1031,Z6808,Z1031,Z1031⟩,(R (R Z2107 u9 9) u57 57),Z3150,Z5062⟩,⟨⟨(R Z1333 u10 10),(R Z7157 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2362 48),Z3378,Z5265⟩⟩⟩,⟨⟨⟨⟨Z152,Z5448,Z152,Z152⟩,⟨(R u32 Z1414 32),(R (R Z7441 u77 77) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2429 112),Z3446⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5930,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1629 32),(R (R (R Z7697 u35 35) u89 89) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2686 49),Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3031,Z4047⟩,⟨⟨Z1138,Z6882,Z1138,Z1138⟩,(R (R Z2236 u99 99) u105 105),Z3211,Z5133⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5624,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1466,(R (R Z7468 u77 77) u105 105),Z1466,Z1466⟩,(R u112 Z2476 112),Z3503⟩,⟨⟨Z565,(R (R Z6066 u35 35) u99 99),Z565,Z565⟩,⟨(R u96 Z1655 96),(R (R (R Z7736 u35 35) u99 99) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2831 119),Z3813⟩,⟨⟨Z936,(R (R Z6594 u35 35) u99 99),Z936,Z936⟩,Z1972,Z3077,Z4775⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R Z7006 u35 35) u99 99),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u112 Z2274 112),(R u48 (R u32 Z3284 32) 48),Z5183⟩⟩,⟨⟨⟨Z289,Z5712,Z289,Z289⟩,⟨(R u32 Z1532 32),(R Z7516 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3564⟩,⟨⟨(R Z644 u9 9),(R (R (R Z6316 u35 35) u77 77) u99 99),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1750,(R (R (R Z7780 u35 35) u99 99) u105 105),Z1750,Z1750⟩,(R u113 Z2921 113),Z3856⟩,⟨⟨Z1015,(R Z6686 u118 118),Z1015,Z1015⟩,(R u48 Z2047 48),Z3115,Z4932⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7119 u35 35) u89 89) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2329,Z3328,Z5252⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5806,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1578 32),(R (R (R Z7579 u35 35) u89 89) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2646,Z3666⟩,⟨⟨(R u11 Z742 11),Z6448,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R Z1865 u99 99),Z7806,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2985,Z3875⟩,⟨⟨Z1040,(R Z6813 u118 118),Z1040,Z1040⟩,Z2139,(R Z3156 u117 117),Z5066⟩,⟨⟨(R u74 Z1350 74),(R (R (R Z7402 u35 35) u77 77) u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2376 112),Z3388,Z5280⟩⟩⟩,⟨⟨⟨⟨Z156,Z5505,Z156,Z156⟩,⟨(R u32 Z1426 32),(R (R Z7446 u77 77) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2436 112),Z3452⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R Z5970 u77 77),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1638 32),(R (R (R Z7702 u35 35) u89 89) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2748,Z3761⟩,⟨⟨Z897,(R (R Z6570 u35 35) u99 99),Z897,Z897⟩,Z1931,Z3045,Z4235⟩,⟨⟨Z1165,(R (R Z6950 u35 35) u99 99),Z1165,Z1165⟩,(R (R (R Z2241 u75 75) u99 99) u105 105),(R Z3235 u55 55),Z5141⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5671,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1482,(R (R Z7474 u77 77) u118 118),Z1482,Z1482⟩,(R u112 Z2481 112),Z3512⟩,⟨⟨(R u74 Z607 74),(R (R Z6134 u35 35) u99 99),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7749 u105 105) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u119 (R Z2835 u117 117) 119),Z3823⟩,⟨⟨Z967,Z6624,Z967,Z967⟩,Z1981,Z3082,Z4843⟩,⟨⟨(R u32 Z1206 32),Z7015,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2286 112),(R u112 (R u96 Z3310 96) 112),Z5189⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5733,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z7531 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2556 113),Z3614⟩,⟨⟨(R Z693 u10 10),Z6350,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7785 u35 35) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2946,Z3860⟩,⟨⟨Z1019,(R (R Z6722 u35 35) u99 99),Z1019,Z1019⟩,(R u112 Z2061 112),Z3125,Z5028⟩,⟨⟨(R Z1275 u9 9),(R (R (R Z7138 u35 35) u99 99) u105 105),(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R (R Z2346 u77 77) u105 105),Z3337,Z5257⟩⟩,⟨⟨⟨Z354,Z5834,Z354,Z354⟩,⟨(R u32 Z1582 32),Z7595,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2664,Z3675⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R (R Z6499 u35 35) u89 89) u99 99),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1871,(R (R Z7826 u105 105) u118 118),Z1871,Z1871⟩,Z2991,Z3879⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z6839 u35 35) u99 99),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R Z2162 u10 10),Z3164,Z5070⟩,⟨⟨Z1360,(R Z7408 u77 77),Z1360,Z1360⟩,(R u112 Z2388 112),Z3397,Z5298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20840 ok20840)
