import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32180 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8043492068447412797464) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 9371909862027747311674) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443449557) (lf 97867541839922) (lf 16443449557) (lf 16443449557)) (lf 9372063017957968232630)) (node (node (lf 12013756563) (lf 8043537107742221467678) (lf 12013756563) (lf 12013756563)) (node (lf 12819325083) (lf 9372026973210245202010) (lf 12819325083) (lf 12819325083)) (node (lf 6241869909) (lf 909824990659559474) (lf 6241869909) (lf 6241869909)) (lf 8523800671)) (node (node (lf 1302559) (lf 9371864816135868874792) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 1157554856136638478) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 1107975678622351386) (lf 16577781959) (lf 16577781959)) (lf 3457325)) (node (node (lf 128104447385737) (lf 9298276001523035996206) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849485) (lf 1157536168196784198) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 8707809056576439468082) (lf 1974385) (lf 1974385)) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 7600770212876601507868) (lf 110511187435657) (lf 110511187435657)) (node (lf 846777897163571364) (lf 8855401035659521736776) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 945866981549686858) (lf 14430134471) (lf 14430134471)) (lf 9445854497302812360920)) (node (node (lf 12282175623) (lf 7379535385880762466334) (lf 12282175623) (lf 12282175623)) (node (lf 12685107381) (lf 141296774742030) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1062960572129968202) (lf 14832738461) (lf 14832738461)) (lf 2105585)) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1062938033081122842) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608430249) (lf 1107976778805067814) (lf 128108608430249) (lf 128108608430249)) (lf 3506497)) (node (node (lf 15906250925) (lf 9298113875234985246772) (lf 15906250925) (lf 15906250925)) (node (lf 114912858300615) (lf 1157559258209747018) (lf 114912858300615) (lf 114912858300615)) (lf 16846315699) (lf 3424633))) (node (node (node (lf 1171471) (lf 6862999529118679597084) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 8855401038958056620110) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 945833996469288974) (lf 14564384921) (lf 14564384921)) (lf 13946306040904549089338)) (node (node (lf 12416393353) (lf 8855364983772758523934) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 141303754063990) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 1108019658147938420) (lf 17114587343) (lf 17114587343)) (lf 3440913)) (node (node (lf 1324087980348211239) (lf 8855256906177794457646) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399367) (lf 141303083204716) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1044946175231066186) (lf 1941613) (lf 1941613)) (lf 3293515)) (node (node (lf 12819226767) (lf 9371864823832450269238) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 1108015261510713452) (lf 14027448525) (lf 14027448525)) (lf 136905641074869) (lf 3506557))) (node (node (node (lf 927837191354310790) (lf 9150422815860589019164) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622761) (lf 9150666041026793046100) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139091) (lf 91270472106022) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 120409073901723) (lf 9371729708147047514152) (lf 120409073901723) (lf 120409073901723)) (node (lf 499761) (lf 141303083008108) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 9002758783581515202574) (lf 1810649) (lf 1810649)) (lf 3359007)) (node (node (lf 1384489) (lf 8855364992568851546158) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 1098969579348983846) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 131957301805228) (lf 1126035157779693686) (lf 131957301805228) (lf 131957301805228)) (lf 3473761)) (node (node (lf 16174686381) (lf 9298276005921082507318) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 127552745177192) (lf 118211795902611) (lf 118211795902611)) (lf 140204444672243) (lf 9371729694952907980816)))) (node (node (node (node (lf 11208302727) (lf 9371765728147973521432) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177462849682) (lf 9371927876426256826426) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587207) (lf 127554355789928) (lf 48934106587207) (lf 48934106587207)) (lf 2039929)) (node (node (lf 3557007385) (lf 7379481342685233922078) (lf 3557007385) (lf 3557007385)) (node (lf 16845856947) (lf 9298276037806919712880) (lf 16845856947) (lf 16845856947)) (node (lf 6241820701) (lf 1098976175009464370) (lf 6241820701) (lf 6241820701)) (lf 140204310257855)) (node (node (lf 10551960966121102983182) (lf 9150512894450206359592) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14228750536) (lf 90170288513050) (lf 14228750536) (lf 14228750536)) (node (lf 1908841) (lf 7453232287984164061210) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 8560118009301034107016) (lf 8855256909476329340980) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 1157554859894734918) (lf 15906611405) (lf 15906611405)) (node (lf 1153054011597586608) (lf 8707809067571555745862) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3441009))) (node (node (node (lf 900803498022609030) (lf 8855148809891132719132) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1098981675319574692) (lf 9371927884122838220872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16577650887) (lf 1107996568135319626) (lf 16577650887) (lf 16577650887)) (lf 2056315)) (node (node (lf 14429708435) (lf 7896044219945569435678) (lf 14429708435) (lf 14429708435)) (node (lf 12685058221) (lf 108862456791110) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 1044950571666964562) (lf 8523604059) (lf 8523604059)) (lf 3285391)) (node (node (lf 270353) (lf 7896134299634698403884) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1107974029354909722) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835670185) (lf 1044932981091532850) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 12684992653) (lf 8855419039062914973748) (lf 12684992653) (lf 12684992653)) (node (lf 113813078204559) (lf 1157552661676752978) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867093) (lf 3539321))) (node (node (node (lf 43433863667727) (lf 9371756723147742019612) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 8855419053356566134862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 1107963583054921742) (lf 16711885001) (lf 16711885001)) (lf 140204578660539)) (node (node (lf 972878685320454280) (lf 8043744273325080887326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 88521021947930) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 7748326143371455447054) (lf 778329) (lf 778329)) (lf 3277077)) (node (node (lf 100617059377319) (lf 7600896323561772761134) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 141303754293366) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 1126010968523882570) (lf 62129722466349) (lf 62129722466349)) (lf 3490125)) (node (node (lf 3288719377) (lf 9150512902146787754038) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1108019659557224564) (lf 14027432137) (lf 14027432137)) (lf 1117027414004367540) (lf 3473791))) (node (node (node (lf 10035389090458612408334) (lf 8043699236229295472668) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16711622825) (lf 8855419057754612645974) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 115459727917138) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792889672658288700)) (node (node (lf 981886983952629915) (lf 9150404808059149271080) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 137449759146106) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 9076743918260092289038) (lf 1777873) (lf 1777873)) (lf 3211559)) (node (node (lf 97318121824421) (lf 9150539919346505515054) (lf 97318121824421) (lf 97318121824421)) (node (lf 13826097355) (lf 1125991177113255974) (lf 13826097355) (lf 13826097355)) (node (lf 7584178255) (lf 8707773021182350671910) (lf 7584178255) (lf 7584178255)) (lf 3162467)) (node (node (lf 32439284441139) (lf 8855337977568157040698) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 137448349827194) (lf 120410953375891) (lf 120410953375891)) (lf 140204444672215) (lf 9371864802941729341456)))) (node (node (node (node (lf 13355835527) (lf 9372080980121890029592) (lf 13355835527) (lf 13355835527)) (node (lf 7852171315) (lf 9298276008120105762874) (lf 7852171315) (lf 7852171315)) (node (lf 12618104422856315822162) (lf 137449960439930) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 113643749955258445145505848)) (node (node (lf 696349) (lf 6862999530218191224862) (lf 696349) (lf 696349)) (node (lf 4094124077) (lf 10805674113) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 945864782794866758) (lf 14832853205) (lf 14832853205)) (lf 2105473)) (node (node (lf 10671579279) (lf 9150548923247225389096) (lf 10671579279) (lf 10671579279)) (node (lf 1630279) (lf 1157522971104264218) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 7748434236359582302234) (lf 66527500509225) (lf 66527500509225)) (lf 3522871)) (node (node (lf 1425580) (lf 7822257255745224917044) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 1126008769299300422) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8707908148962381332554) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 95118293082253) (lf 6641584557038233780252) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 9372081006510169096264) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 1099005861554978920) (lf 8120901717) (lf 8120901717)) (lf 68727732002907)) (node (node (lf 14429905031) (lf 9297996769550045495326) (lf 14429905031) (lf 14429905031)) (node (lf 16980091053) (lf 115459526557778) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 1126015364959780946) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 1319057) (lf 7600869301964008489006) (lf 1319057) (lf 1319057)) (node (lf 963883583378350214) (lf 97867542044722) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1117020816129196200) (lf 909835987386449990) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342663)) (node (node (lf 130304812884133) (lf 9372062981116543303732) (lf 130304812884133) (lf 130304812884133)) (node (lf 999913480378728590) (lf 1126015366369067090) (lf 999913480378728590) (lf 999913480378728590)) (lf 1675407239156768852) (lf 3244411))) (node (node (node (lf 113809185431687) (lf 9150404801462079504412) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639541) (lf 9150666037728258162766) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 801725405462937626) (lf 51133398278219) (lf 51133398278219)) (lf 1144052860663316666)) (node (node (lf 50031738724379) (lf 9371927861033094037534) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 141299190693938) (lf 12819292319) (lf 12819292319)) (node (lf 729121) (lf 801730903155294222) (lf 729121) (lf 729121)) (lf 3473689)) (node (node (lf 127004935774343) (lf 7600959373956556062766) (lf 127004935774343) (lf 127004935774343)) (node (lf 14564270217) (lf 1157533967026012198) (lf 14564270217) (lf 14564270217)) (node (lf 13429734148749316948012) (lf 1126015366570393682) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277139)) (node (node (lf 7583703081) (lf 9371909859828724056118) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 1157562559697469558) (lf 14027399313) (lf 14027399313)) (lf 69827109511255) (lf 6862891436130552741904))) (node (node (node (lf 114908697043081) (lf 8855419025868775440412) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751533025091634) (lf 9150666042126304673878) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003407855771) (lf 135250937217142) (lf 138003407855771) (lf 138003407855771)) (lf 139105067180253)) (node (node (lf 4093878299) (lf 8043618178033072422952) (lf 4093878299) (lf 4093878299)) (node (lf 1548473) (lf 1157516373229092878) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 747687708432056346) (lf 1712289) (lf 1712289)) (lf 3326247)) (node (node (lf 128104984289447) (lf 9150548926545760272430) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495245659191222346) (lf 1157540564901183538) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 7583948847) (lf 9224434977634488516646) (lf 7583948847) (lf 7583948847)) (lf 3309923)) (node (node (lf 168229171806259) (lf 8043708259921224646714) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089988771796639890) (lf 801725405194502170) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 136905775308983) (lf 9150512881256066826256)))) (node (node (node (node (lf 92918464454791) (lf 6715326497336932417564) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915996995749) (lf 8855365006862502707272) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384967) (lf 1044932979212484658) (lf 14564384967) (lf 14564384967)) (lf 136905775554745)) (node (node (lf 10671562899) (lf 8043600158137004769310) (lf 10671562899) (lf 10671562899)) (node (lf 8389107765) (lf 137449759055994) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1107994369380499526) (lf 14832804045) (lf 14832804045)) (lf 1056881)) (node (node (lf 12819095695) (lf 9371927866530652176424) (lf 12819095695) (lf 12819095695)) (node (lf 179225630408775) (lf 945844442769276954) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 945847192219435046) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375425)) (node (node (lf 164930771091501) (lf 7822347327737772490804) (lf 164930771091501) (lf 164930771091501)) (node (lf 5302214671) (lf 1044946175029739594) (lf 5302214671) (lf 5302214671)) (lf 16846348531) (lf 3252619))) (node (node (node (lf 112160656195725) (lf 8043555121041219354652) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639143) (lf 9298276018015710412876) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 693632417336082446) (lf 8120901657) (lf 8120901657)) (lf 69827243630651)) (node (node (lf 963870386017157254) (lf 8043699237328807100446) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 8523341883) (lf 141303082975340) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 1126027459587686504) (lf 14967070879) (lf 14967070879)) (lf 3383707)) (node (node (lf 12080971941) (lf 9371756733043346669614) (lf 12080971941) (lf 12080971941)) (node (lf 1646665) (lf 141300801503306) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 1098987171736354886) (lf 7315742795) (lf 7315742795)) (lf 3539273)) (node (node (lf 4228243471) (lf 8043681236124437119030) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 1157560359734657128) (lf 5436448785) (lf 5436448785)) (lf 136905641320629) (lf 3391869))) (node (node (node (lf 783713206245908614) (lf 7600896313666168111132) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639157) (lf 9372062995410194464846) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1062934183850901530) (lf 50033349713947) (lf 50033349713947)) (lf 68727732084845)) (node (node (lf 102814874558611) (lf 7600842277067709333544) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 141301338177618) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 1044925283033743374) (lf 1827033) (lf 1827033)) (lf 3293467)) (node (node (lf 1035927981531660455) (lf 9371864819434403758126) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033081294923) (lf 1044926383820439590) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057627309) (lf 1126027461198299240) (lf 132507057627309) (lf 132507057627309)) (lf 3318163)) (node (node (lf 11879702673) (lf 9371927874227233570870) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 97865931227186) (lf 185823237144659) (lf 185823237144659)) (lf 1684415537923154006) (lf 7895918111459421437968))) (node (node (node (lf 7674638256168252833928) (lf 9150666010240467468316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107355) (lf 9372062999808240975958) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 945847190608822310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884)) (node (node (lf 846764701413228684) (lf 9371783751342576058408) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515697) (lf 1157536164438687758) (lf 1515697) (lf 1515697)) (node (lf 1982694) (lf 945846092036718618) (lf 1982694) (lf 1982694)) (lf 3506473)) (node (node (lf 97318121808009) (lf 9371927869829187059758) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 1157559256599134258) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367212622) (lf 8560199075189475590194) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3178861)) (node (node (lf 102816485367955) (lf 8043735281518988918842) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852433491) (lf 1098962980601495578) (lf 7852433491) (lf 7852433491)) (lf 140204310323383) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 1196166) (lf 6641584554839210524696) (lf 1196166) (lf 1196166)) (node (lf 133603213598867) (lf 8855419042361449857082) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482325) (lf 108862658117702) (lf 16443482325) (lf 16443482325)) (lf 9150697582724241866934)) (node (node (lf 14161240211) (lf 6862963501421172195358) (lf 14161240211) (lf 14161240211)) (node (lf 16845889723) (lf 9298276025712291807322) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 945853787678588978) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186634616894)) (node (node (lf 34636696870927) (lf 7896134297435675148328) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 1157559254183215118) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 1125990077131866138) (lf 16577781927) (lf 16577781927)) (lf 3506477)) (node (node (lf 6789194545579406164104) (lf 9372062977818008420398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 945864784204152902) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194665) (lf 9224317890641246437426) (lf 7584194665) (lf 7584194665)) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 7822131141761518780444) (lf 110512261177481) (lf 110512261177481)) (node (lf 9002857885867424759972) (lf 9150548940839411433544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650899) (lf 1044946173352017994) (lf 16577650899) (lf 16577650899)) (lf 9445854497302812229816)) (node (node (lf 14429659271) (lf 7527109338470707314718) (lf 14429659271) (lf 14429659271)) (node (lf 12685107373) (lf 11007172744) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 1098989369148997706) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 270367) (lf 9371765739143089799212) (lf 270367) (lf 270367)) (node (lf 113812943986823) (lf 1157554856941944858) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803273) (lf 891810593760657458) (lf 136905372803273) (lf 136905372803273)) (lf 3522881)) (node (node (lf 12684992677) (lf 9371900851529957670964) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 1107996569813041226) (lf 114912858300559) (lf 114912858300559)) (lf 16309182643) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 7822230220953321111580) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388723) (lf 9150548944137946316878) (lf 16577388723) (lf 16577388723)) (node (lf 14564368585) (lf 1044913188271620110) (lf 14564368585) (lf 14564368585)) (lf 140204713140467)) (node (node (lf 14563877001) (lf 9150512888952648220702) (lf 14563877001) (lf 14563877001)) (node (lf 8523341871) (lf 137449759113338) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 1126034056657453172) (lf 14966972575) (lf 14966972575)) (lf 3457297)) (node (node (lf 161631296618535) (lf 9150404811357684154414) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270279) (lf 134151425761396) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930667) (lf 1062960573740580938) (lf 68727060930667) (lf 68727060930667)) (lf 3342667)) (node (node (lf 105015105872015) (lf 7896134305132256542774) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1157560360003092588) (lf 14027448521) (lf 14027448521)) (lf 139104664330421) (lf 3539325))) (node (node (node (lf 1187857) (lf 9297996768450533867548) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 9298239993616737894484) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 97867541872690) (lf 138003542139083) (lf 138003542139083)) (lf 68727329366077)) (node (node (lf 120409073868947) (lf 7822230227550390878248) (lf 120409073868947) (lf 120409073868947)) (node (lf 466993) (lf 134151224262772) (lf 466993) (lf 466993)) (node (lf 1810641) (lf 7748434229762512535566) (lf 1810641) (lf 1810641)) (lf 3408159)) (node (node (lf 57727649128487) (lf 9150512897748741242926) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246157188956235) (lf 1157559255793827878) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138554371571884) (lf 7305712385186817523750) (lf 138554371571884) (lf 138554371571884)) (lf 3490145)) (node (node (lf 11879653521) (lf 9372062982216054931510) (lf 11879653521) (lf 11879653521)) (node (lf 133605361361107) (lf 129751768432748) (lf 133605361361107) (lf 133605361361107)) (lf 136905775538391) (lf 9371765723749927010320)))) (node (node (node (node (lf 13355786375) (lf 8043618169236979400728) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376486105234) (lf 9150666026733141884986) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426915254343) (lf 129753379045484) (lf 65426915254343) (lf 65426915254343)) (lf 66528440393833)) (node (node (lf 5704491033) (lf 7600842271570151194654) (lf 5704491033) (lf 5704491033)) (node (lf 16845856923) (lf 9372063014101892137072) (lf 16845856923) (lf 16845856923)) (node (lf 8389369933) (lf 1107983374264221746) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 10551960982613844549658) (lf 9298086847040151207976) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1671368) (lf 90170759266330) (lf 1671368) (lf 1671368)) (node (lf 66528037642313) (lf 7748380193164053757978) (lf 66528037642313) (lf 66528037642313)) (lf 3309875)) (node (node (lf 12550791341) (lf 9150404814656219037748) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 1098987171535028294) (lf 14832738445) (lf 14832738445)) (node (lf 1153054011597390000) (lf 9224434995226674561094) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 9150296715071022415900) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1098981675520925860) (lf 9298239987019668127816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571270) (lf 1126010966644834378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827377979499)) (node (node (lf 14429905043) (lf 8043618172535514284062) (lf 14429905043) (lf 14429905043)) (node (lf 12685058205) (lf 141300532838470) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 1062964970176479314) (lf 6376087583) (lf 6376087583)) (lf 3318163)) (node (node (lf 1319071) (lf 9372026947921477763116) (lf 1319071) (lf 1319071)) (node (lf 127007486173319) (lf 1157560354500165658) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465800) (lf 1062947379601047602) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3227975)) (node (node (lf 15906349229) (lf 9150566944242804670516) (lf 15906349229) (lf 15906349229)) (node (lf 122609439694991) (lf 1157554860700041298) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867061) (lf 3187075))) (node (node (node (lf 1216014783430656015) (lf 6863008536317934354460) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655833) (lf 9150566958536455831630) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 1125977981564436494) (lf 14564270233) (lf 14564270233)) (lf 138005018534075)) (node (node (lf 1269787) (lf 8855419026968287068190) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 141297580081178) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 8707556835206096961550) (lf 761945) (lf 761945)) (lf 3375385)) (node (node (lf 96218610196615) (lf 8043618181331607306286) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638077641) (lf 137449960644730) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 1044950573277577298) (lf 68726792233005) (lf 68726792233005)) (lf 3162451)) (node (node (lf 3288702993) (lf 9371873831031705026614) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1157560360539963508) (lf 16174948557) (lf 16174948557)) (lf 1135041812513849524) (lf 3506559))) (node (node (node (lf 1225023082331373585) (lf 9371864809538799108124) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1531963) (lf 9150566962934502342742) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 127554355822696) (lf 122610245001371) (lf 122610245001371)) (lf 114852675792889672121417788)) (node (node (lf 981886983818403986) (lf 9371765736944066543656) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564849) (lf 141304022532218) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 9224317870850037137422) (lf 2105561) (lf 2105561)) (lf 3227943)) (node (node (lf 101716168335525) (lf 9298113871936450363438) (lf 101716168335525) (lf 101716168335525)) (node (lf 14631403723) (lf 1157562554328760358) (lf 14631403723) (lf 14631403723)) (node (lf 7584178223) (lf 9076707902657212792870) (lf 7584178223) (lf 7584178223)) (lf 3195235)) (node (node (lf 1378133375436881971) (lf 8043699252721969889338) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361344659) (lf 693632417067646990) (lf 133605361344659) (lf 133605361344659)) (lf 140204444672183) (lf 7896134284241535614992)))) (node (node (node (node (lf 1368199) (lf 6198817663272125448220) (lf 1368199) (lf 1368199)) (node (lf 7852204085) (lf 9372062984415078187066) (lf 7852204085) (lf 7852204085)) (node (lf 135804250415315) (lf 945847190340386854) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955257345633878072)) (node (node (lf 5704687645) (lf 7822230222052832739358) (lf 5704687645) (lf 5704687645)) (node (lf 4094124061) (lf 141296773898254) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 1044943974597197894) (lf 14832853197) (lf 14832853197)) (lf 1056895)) (node (node (lf 12819095707) (lf 9371909852132142661672) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 891801247240732698) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098120) (lf 801732004143317030) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359035)) (node (node (lf 1523884) (lf 8043618184630142189620) (lf 1523884) (lf 1523884)) (node (lf 44535523139655) (lf 1157562556476244038) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 9224434997425697816650) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 112711552868493) (lf 6862945485923151052828) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544570728486) (lf 9371900864724097204300) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385241) (lf 1108013060809736296) (lf 5973385241) (lf 5973385241)) (lf 68727732002875)) (node (node (lf 819742003801768070) (lf 9371783745845017919518) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 16980091037) (lf 141301338144850) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 1062977064804384872) (lf 14967070935) (lf 14967070935)) (lf 3482023)) (node (node (lf 99517413531813) (lf 7822230230848925761582) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 141299190890546) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117024664621220008) (lf 945864784405479494) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3424585)) (node (node (lf 8707709976289488437388) (lf 9372080995515052818484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480378695822) (lf 1157562557281550418) (lf 999913480378695822) (lf 999913480378695822)) (lf 1675405039931916340) (lf 3277179))) (node (node (node (lf 96217938911367) (lf 9371765730346996776988) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825541145) (lf 9298239990318203011150) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905947) (lf 891797398010511386) (lf 52232909905947) (lf 52232909905947)) (lf 1135045111048782010)) (node (node (lf 50031738740763) (lf 9150666011339979096094) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 108862456823878) (lf 17114325175) (lf 17114325175)) (node (lf 1056849) (lf 891802895702867982) (lf 1056849) (lf 1056849)) (lf 3490073)) (node (node (lf 100617059360903) (lf 8855337970971087274030) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012041) (lf 1157536166049300518) (lf 15638012041) (lf 15638012041)) (node (lf 13429788191944845393964) (lf 1062977066414997608) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293523)) (node (node (lf 7583703057) (lf 8855419040162426601526) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 84671791693850) (lf 1728595) (lf 1728595)) (lf 69827109511223) (lf 8043483056850111528976))) (node (node (node (lf 6493974569610265067656) (lf 9150566931048665137180) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11585104751533025091610) (lf 9298239994716249522262) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407790235) (lf 137449960472698) (lf 138003407790235) (lf 138003407790235)) (lf 9445872513900345131196)) (node (node (lf 6241361947) (lf 8855274917277769089064) (lf 6241361947) (lf 6241361947)) (node (lf 1548465) (lf 1157522970298957838) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 801730903960600602) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408169)) (node (node (lf 101716168335497) (lf 9371909855430677545006) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802504266) (lf 1157552659529269298) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8523702351) (lf 8707755013380910923826) (lf 8523702351) (lf 8523702351)) (lf 3342691)) (node (node (lf 102816619602099) (lf 9150512904345811009594) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970819895442) (lf 945840593270620186) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 140204310421719) (lf 9371873810140984098832)))) (node (node (node (node (lf 110510650499207) (lf 6862900449926877265948) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702322573477) (lf 9150512912042392404040) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068499) (lf 1062947377721999410) (lf 135804653068499) (lf 135804653068499)) (lf 136905775456473)) (node (node (lf 12282175635) (lf 8855256897381701435422) (lf 12282175635) (lf 12282175635)) (node (lf 4094009373) (lf 10805674120) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1126008767890014278) (lf 16980353237) (lf 16980353237)) (lf 2105599)) (node (node (lf 14966579343) (lf 9298239969427482083368) (lf 14966579343) (lf 14966579343)) (node (lf 179226167279687) (lf 1157540563290570778) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803303) (lf 1044926384021766182) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 1351139265865973805) (lf 8855364995867386429492) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 6375989319) (lf 1157552661139882058) (lf 6375989319) (lf 6375989319)) (lf 16577880275) (lf 3277175))) (node (node (node (lf 112161729937549) (lf 9297933718055750565916) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819292339) (lf 9372062994310682837068) (lf 12819292339) (lf 12819292339)) (node (lf 14564384981) (lf 90169484083214) (lf 14564384981) (lf 14564384981)) (lf 69827243499579)) (node (node (lf 963870386419859590) (lf 9371864810638310735902) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 4228309039) (lf 134151224230004) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 1099008060846669932) (lf 14967038159) (lf 14967038159)) (lf 3211535)) (node (node (lf 12081004709) (lf 7379517380278345973806) (lf 12081004709) (lf 12081004709)) (node (lf 57729796874311) (lf 115459728089170) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007723) (lf 1107994370991112262) (lf 1007723) (lf 1007723)) (lf 3195211)) (node (node (lf 11879702671) (lf 8855337975369133785142) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 1126027460996972648) (lf 7583965257) (lf 7583965257)) (lf 139104664576213) (lf 3416479))) (node (node (node (lf 927828394321764486) (lf 7822257242551085383708) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639145) (lf 9372081009808703979598) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1098962980869931034) (lf 67626072694811) (lf 67626072694811)) (lf 68727732084829)) (node (node (lf 120407060603027) (lf 7895990182247599030312) (lf 120407060603027) (lf 120407060603027)) (node (lf 516153) (lf 127554154496104) (lf 516153) (lf 516153)) (node (lf 1827025) (lf 1107975677817045006) (lf 1827025) (lf 1827025)) (lf 3375389)) (node (node (lf 1035923583082487942) (lf 7822347324439237607470) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 58829979623499) (lf 1157552658723962918) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127393965) (lf 1108015261712040044) (lf 139104127393965) (lf 139104127393965)) (lf 3375457)) (node (node (lf 16174686383) (lf 9150666024534118629430) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 108861047504966) (lf 185823505580115) (lf 185823505580115)) (lf 1684415537923153974) (lf 8043492064049366286352))) (node (node (node (lf 1269907) (lf 9372026939125384740892) (lf 1269907) (lf 1269907)) (node (lf 16845873339) (lf 9372081014206750490710) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029609626) (lf 1044926382411153446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2089087)) (node (node (lf 990895282853224602) (lf 7600959370658021179432) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 945844441963970574) (lf 1515681) (lf 1515681)) (node (lf 16577798375) (lf 1044925283839049754) (lf 16577798375) (lf 16577798375)) (lf 3522857)) (node (node (lf 128104984289445) (lf 9150666020136072118318) (lf 128104984289445) (lf 128104984289445)) (node (lf 14832738507) (lf 1157560356110778418) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740367212590) (lf 8707773027779420438578) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3244397)) (node (node (lf 133603213615283) (lf 8043744288718243676218) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564368595) (lf 1107970179856252954) (lf 14564368595) (lf 14564368595)) (lf 135805189939383) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 9597689991) (lf 7600842268271616311320) (lf 9597689991) (lf 9597689991)) (node (lf 837769598330101906) (lf 9150566947541339553850) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1098999269854716114) (lf 111061681373258) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9372063017957162926262)) (node (node (lf 14161436819) (lf 8043555122140730982430) (lf 14161436819) (lf 14161436819)) (node (lf 138001528610971) (lf 9372063002007264231514) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369947) (lf 1044932979480920114) (lf 8389369947) (lf 8389369947)) (lf 140204578889951)) (node (node (lf 52228882915343) (lf 8043708250025619996712) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 1157560353694859278) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 6567788572444494970906) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 8560118009301034123428) (lf 9372080992216517935150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906513101) (lf 1157540566243360838) (lf 15906513101) (lf 15906513101)) (node (lf 111225898279994892218925104) (lf 8707773038774536716358) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 7895918118056491204636) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925874) (lf 9371909869724328706120) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804653068487) (lf 1062960571861532746) (lf 135804653068487) (lf 135804653068487)) (lf 9445854497302006923448)) (node (node (lf 14429905049) (lf 7600896314765679738910) (lf 14429905049) (lf 14429905049)) (node (lf 12685107357) (lf 91270270746662) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1107996568403755082) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 270365) (lf 8043618180232095678508) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 1098966830100152346) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 909824992270172210) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 11611185293) (lf 9150548929844295155764) (lf 11611185293) (lf 11611185293)) (node (lf 114912858267791) (lf 1157560357721391178) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056519836713138) (lf 3473785))) (node (node (node (lf 43432789811215) (lf 8043591149838238384156) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 9298122896727891165262) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 1062927586781134862) (lf 16711885013) (lf 16711885013)) (lf 139105067229371)) (node (node (lf 14564139161) (lf 9371873817837565493278) (lf 14564139161) (lf 14564139161)) (node (lf 8523341855) (lf 141304022499450) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 1126035156169080950) (lf 17114587295) (lf 17114587295)) (lf 3490065)) (node (node (lf 161631833489447) (lf 9297978763947629002798) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638012103) (lf 141303620075636) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 1098989370759610442) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)) (node (node (lf 855780697969049742) (lf 8043708257722201391158) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 1126029660020228204) (lf 16174948559) (lf 16174948559)) (lf 1135043461982863572) (lf 3359103))) (node (node (node (lf 1225005489071464462) (lf 9371783744745506291740) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 108862658150470) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658419804)) (node (node (lf 837756402579759250) (lf 7379517376979811090472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96718788214909369626001440) (lf 141303619879028) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 7748542316153569624078) (lf 2105565) (lf 2105565)) (lf 3490079)) (node (node (lf 10920940896786848227366) (lf 9298086850338686091310) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1486246157188972619) (lf 1107976778603741222) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135039063399170220) (lf 7748434242956652068902) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3514795)) (node (node (lf 16174686377) (lf 9372080996614564446262) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 134149814943860) (lf 120410819158163) (lf 120410819158163)) (lf 136905775538359) (lf 8043618164838932889616)))) (node (node (node (node (lf 1171591) (lf 9371864807339775852568) (lf 1171591) (lf 1171591)) (node (lf 1089973376620322962) (lf 9298239979323086733370) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 52232641470535) (lf 134151425556596) (lf 52232641470535) (lf 52232641470535)) (lf 113643749955258445950943288)) (node (node (lf 434201) (lf 8855220868584682405918) (lf 434201) (lf 434201)) (node (lf 9224227824150620029082) (lf 9372081028500401651824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241755165) (lf 1125997772773736498) (lf 6241755165) (lf 6241755165)) (lf 1153061709118423230)) (node (node (lf 86441664369572614550798350) (lf 9371873823335123632168) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1736904) (lf 90170289299482) (lf 1736904) (lf 1736904)) (node (lf 66528037642281) (lf 9224119719063502241818) (lf 66528037642281) (lf 66528037642281)) (lf 3326259)) (node (node (lf 12483674284) (lf 9297978767246163886132) (lf 12483674284) (lf 12483674284)) (node (lf 15906480269) (lf 1157559257941311558) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011328954544) (lf 8707809069770579001418) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 9297870667660967264284) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1062964969908043858) (lf 8120901719) (lf 8120901719)) (lf 69827377979483)) (node (node (lf 14429708423) (lf 8855274911780210950174) (lf 14429708423) (lf 14429708423)) (node (lf 16980091061) (lf 111061480046666) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1098993767195508818) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 1319069) (lf 9298276000423524368428) (lf 1319069) (lf 1319069)) (node (lf 127008023044231) (lf 1157562553523453978) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465768) (lf 1107983375874834482) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260743)) (node (node (lf 15906218125) (lf 9298239976024551850036) (lf 15906218125) (lf 15906218125)) (node (lf 999913480378728646) (lf 1157559258746617938) (lf 999913480378728646) (lf 999913480378728646)) (lf 66528305913909) (lf 3195259))) (node (node (node (lf 1216014783430770703) (lf 7896026204447548293148) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639543) (lf 9298140911126400680014) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 90170289389594) (lf 16711884953) (lf 16711884953)) (lf 1144052860663513306)) (node (node (lf 32437673631771) (lf 9150566932148176764958) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 141298385387558) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 9076491716680959082510) (lf 761937) (lf 761937)) (lf 3408153)) (node (node (lf 127005338443943) (lf 9297996778346138517550) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399305) (lf 141304022728826) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314408012) (lf 1062964971787092050) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195219)) (node (node (lf 7583703085) (lf 9371900852629469298742) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 1157562559563251828) (lf 14027432081) (lf 14027432081)) (lf 1135043461982617780) (lf 3539327))) (node (node (node (lf 79724190736521) (lf 8043708243428550230044) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232283) (lf 9298140915524447191126) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855819) (lf 129753379078252) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792886373586534460)) (node (node (lf 981886983952621714) (lf 7379535391378320605224) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564833) (lf 1157509776159227918) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 9003056021156922195982) (lf 1777825) (lf 1777825)) (lf 3260711)) (node (node (lf 92919941079177) (lf 9371900848231422787630) (lf 92919941079177) (lf 92919941079177)) (node (lf 14631420107) (lf 1157533967831318578) (lf 14631420107) (lf 14631420107)) (node (lf 8523751503) (lf 9224281855247157641254) (lf 8523751503) (lf 8523751503)) (lf 3228003)) (node (node (lf 168228903354419) (lf 9371864826031473524794) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954121427) (lf 90169484050446) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 136905775440087) (lf 8043708236831480463376)))) (node (node (node (node (lf 1630343) (lf 6346391615862070296604) (lf 1630343) (lf 1630343)) (node (lf 7852236853) (lf 9372080998813587701818) (lf 7852236853) (lf 7852236853)) (node (lf 14564384979) (lf 909824990391124018) (lf 14564384979) (lf 14564384979)) (lf 136905775554793)) (node (node (lf 696373) (lf 8043591150937750011934) (lf 696373) (lf 696373)) (node (lf 8389107771) (lf 141303082745889) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 1062958373106712646) (lf 16980353243) (lf 16980353243)) (lf 1056893)) (node (node (lf 14966579355) (lf 8855419032465845207080) (lf 14966579355) (lf 14966579355)) (node (lf 1468220762757857351) (lf 1157533966220705818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 891803996690890790) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506491)) (node (node (lf 1523886) (lf 9297996781644673400884) (lf 1523886) (lf 1523886)) (node (lf 5302214727) (lf 945866983227408458) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 9224480033421971603530) (lf 16443662547) (lf 16443662547)) (lf 3277173))) (node (node (node (lf 112711552966797) (lf 8043537106642709839900) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 9371909871923351961676) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 1126027459319251048) (lf 8120901705) (lf 8120901705)) (lf 68727731871803)) (node (node (lf 963857191877623942) (lf 7600959365160463040542) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4228341815) (lf 127554154463336) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 1099005861823414376) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 98967590600869) (lf 9150395804158429397038) (lf 98967590600869) (lf 98967590600869)) (node (lf 1035945575462789254) (lf 141300533067846) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893035) (lf 1044943976207810630) (lf 893035) (lf 893035)) (lf 3457353)) (node (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1157554862176436328) (lf 5436465169) (lf 5436465169)) (lf 1675407238955171892) (lf 3309947))) (node (node (node (lf 113811198697607) (lf 7379535384781250838556) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639529) (lf 9372026966613175435342) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 909811796520026138) (lf 67626341195803) (lf 67626341195803)) (lf 1144052310303523002)) (node (node (lf 1270064576834273307) (lf 9372026940224896368670) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819226783) (lf 141300801306698) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 909817294212382734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522841)) (node (node (lf 127005875364007) (lf 9150485876150976970798) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 945847192018108454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091597) (lf 1099005863434027112) (lf 139104396091597) (lf 139104396091597)) (lf 3342675)) (node (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 11007000712) (lf 50033618231379) (lf 50033618231379)) (lf 66528440148023) (lf 6862900443329807499280))) (node (node (node (lf 7674638256168252850316) (lf 9298140883638609985564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107379) (lf 9372026971011221946454) (lf 12685107379) (lf 12685107379)) (node (lf 9224371956933029675210) (lf 891803995080278054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 10478164998020239958042) (lf 9150422822457658785832) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 891801246435426318) (lf 1548449) (lf 1548449)) (node (lf 2900074) (lf 891802896508174362) (lf 2900074) (lf 2900074)) (lf 3424553)) (node (node (lf 128105521160359) (lf 8855419035764380090414) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254456089575501) (lf 1062947379399721010) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 8523702319) (lf 9224263847445717893170) (lf 8523702319) (lf 8523702319)) (lf 3178857)) (node (node (lf 100617462112403) (lf 9298086856935755857978) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113170) (lf 1044919785072951322) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 135805995245751) (lf 9372026932528314974224)))) (node (node (node (node (lf 110512261111943) (lf 7379409283991684235292) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025317) (lf 9298086864632337252424) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 945864782526431302) (lf 14967038163) (lf 14967038163)) (lf 136905641238745)) (node (node (lf 14429659283) (lf 9150404802561591132190) (lf 14429659283) (lf 14429659283)) (node (lf 8389107757) (lf 17248125064) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 945866981818122314) (lf 14832803997) (lf 14832803997)) (lf 2105597)) (node (node (lf 122608365592719) (lf 9372026945722454507560) (lf 122608365592719) (lf 122608365592719)) (node (lf 179226167328839) (lf 1044923634571608090) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789404841) (lf 1062940782531280934) (lf 132506789404841) (lf 132506789404841)) (lf 3440961)) (node (node (lf 1351139265865973805) (lf 8855392017465150701620) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5302181903) (lf 1157554860163170378) (lf 5302181903) (lf 5302181903)) (lf 16577880243) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 6862972507520915324956) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322675) (lf 9372081008709192351820) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564384969) (lf 891790800940744718) (lf 14564384969) (lf 14564384969)) (lf 67627146502203)) (node (node (lf 963870386419810438) (lf 7896134291938117009438) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4228309023) (lf 141303619846260) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1108015260101427308) (lf 17114587351) (lf 17114587351)) (lf 3375377)) (node (node (lf 1368103) (lf 7600878309163263246382) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321030) (lf 141301338374226) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 876619) (lf 1126008769500627014) (lf 876619) (lf 876619)) (lf 3244363)) (node (node (lf 12819226791) (lf 9150485880549023481910) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1157562558757945448) (lf 5436416017) (lf 5436416017)) (lf 139104933028053) (lf 3441021))) (node (node (node (lf 927837190414786694) (lf 8043618171436002656284) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639129) (lf 9150566961834990714964) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1107970180124688410) (lf 67626072629275) (lf 67626072629275)) (lf 68727732019293)) (node (node (lf 120409073885339) (lf 8855220874082240544808) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 141302814572648) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 1125990076326559758) (lf 2105567) (lf 2105567)) (lf 3391773)) (node (node (lf 1035927981128999046) (lf 7896134300734210031662) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328519692063703115) (lf 1062940782329954342) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 138554573168844) (lf 1126029660221554796) (lf 138554573168844) (lf 138554573168844)) (lf 3408225)) (node (node (lf 11879686313) (lf 9298239977124063477814) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 111060070760522) (lf 185823505596499) (lf 185823505596499)) (lf 1684412239320891446) (lf 7379481334988652527632))) (node (node (node (lf 1466515) (lf 9372080982320913285148) (lf 1466515) (lf 1466515)) (node (lf 138001394393243) (lf 9150666044325327929434) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224362949183415074970) (lf 1062940780920668198) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8523833463)) (node (node (lf 8117414157133615939724) (lf 7896107275837910876200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105529) (lf 1157540562485264398) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 1062939682348564506) (lf 15638257863) (lf 15638257863)) (lf 3375405)) (node (node (lf 101716168319113) (lf 9298239972726016966702) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480331) (lf 1157562555134066738) (lf 15906480331) (lf 15906480331)) (node (lf 1648379043382935598) (lf 9076707909254282559538) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3309933)) (node (node (lf 133602810945683) (lf 9150548933142830039098) (lf 133602810945683) (lf 133602810945683)) (node (lf 14832804051) (lf 1125984578365767706) (lf 14832804051) (lf 14832804051)) (lf 9372063017957968363734) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 1122439) (lf 7822230218754297856024) (lf 1122439) (lf 1122439)) (node (lf 1089973376620331187) (lf 9298140900131284402234) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761367) (lf 115459727884370) (lf 1761367) (lf 1761367)) (lf 9372058511608756486326)) (node (node (lf 237593) (lf 6862972508620426952734) (lf 237593) (lf 237593)) (node (lf 12550824091) (lf 9372081016405773746266) (lf 12550824091) (lf 12550824091)) (node (lf 6241869853) (lf 1062947377990434866) (lf 6241869853) (lf 6241869853)) (lf 140204578889919)) (node (node (lf 52231030431771) (lf 8855364989270316662824) (lf 52231030431771) (lf 52231030431771)) (node (lf 14295867593) (lf 1157562552718147598) (lf 14295867593) (lf 14295867593)) (node (lf 1108013067185733798) (lf 7305658335394219212826) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3195187)) (node (node (lf 8560118009301034123400) (lf 7527091336166825705524) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432077) (lf 1157552660871446598) (lf 14027432077) (lf 14027432077)) (node (lf 1153054011597586640) (lf 9224281872839343685702) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3408241))) (node (node (node (lf 756688309946753158) (lf 8043492070646436053020) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1098979476296319140) (lf 8855419050058031251528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038151) (lf 1098989368880562250) (lf 14967038151) (lf 14967038151)) (lf 9445854496202495295672)) (node (node (lf 12282224787) (lf 7822257243650597011486) (lf 12282224787) (lf 12282224787)) (node (lf 16980091067) (lf 141298385354790) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 1126010966913269834) (lf 6376087639) (lf 6376087639)) (lf 3252619)) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 127007083520135) (lf 1157559254988521498) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789159081) (lf 945853789289201714) (lf 132506789159081) (lf 132506789159081)) (lf 3162439)) (node (node (lf 15906218149) (lf 9298122882434240004148) (lf 15906218149) (lf 15906218149)) (node (lf 122609439695047) (lf 1157562556744679498) (lf 122609439695047) (lf 122609439695047)) (lf 2007157) (lf 3506553))) (node (node (node (lf 43433863553039) (lf 8855247889082935050268) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 9371909873022863589454) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 1098956383800164366) (lf 14564368537) (lf 14564368537)) (lf 139105067032763)) (node (node (lf 119309428007049) (lf 8043735266125826129950) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325111) (lf 141296774774798) (lf 12819325111) (lf 12819325111)) (node (lf 778333) (lf 738675010813771790) (lf 778333) (lf 778333)) (lf 3522833)) (node (node (lf 161631833538599) (lf 9371765740242601426990) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490512009) (lf 135250937389174) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 1107996570014367818) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)) (node (node (lf 3288719405) (lf 8855364996966898057270) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 1157562559026380908) (lf 14027448465) (lf 14027448465)) (lf 1135043461982863540) (lf 3383707))) (node (node (node (lf 10035389090458612408334) (lf 8043681221830785957916) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 111061681406026) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792889672658419772)) (node (node (lf 981871590655615122) (lf 8855256902879259574312) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564861) (lf 141303754096758) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 9224281842053018107918) (lf 1810593) (lf 1810593)) (lf 3522847)) (node (node (lf 1333122668064800809) (lf 9371873826633658515502) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 120410416455883) (lf 1157560355305472038) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751531) (lf 7748542329347709157414) (lf 8523751531) (lf 8523751531)) (lf 3539297)) (node (node (lf 1466419) (lf 8043681238323460374586) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 135249326571638) (lf 133605361377491) (lf 133605361377491)) (lf 140204444672231) (lf 7600959357463881646096)))) (node (node (node (node (lf 11208351879) (lf 9372026936926361485336) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9372026955618059157562) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 135250937184374) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445950812216)) (node (node (lf 5704687641) (lf 9371729702649489375262) (lf 5704687641) (lf 5704687641)) (node (lf 4094124085) (lf 9372081032898448162936) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 909835985775837254) (lf 8389369885) (lf 8389369885)) (lf 1153061708849987774)) (node (node (lf 10551960982613844549646) (lf 8855401018067335692328) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1736908) (lf 1157516374034399258) (lf 1736908) (lf 1736908)) (node (lf 62129453998121) (lf 7453286331179692605466) (lf 62129453998121) (lf 62129453998121)) (lf 3359031)) (node (node (lf 12483674284) (lf 9371765743541136310324) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132620) (lf 1157560357452955718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818463007429755056) (lf 9076743951245441122378) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 9371657643955939688476) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307680295) (lf 9372062992111659581512) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401625) (lf 1126015364691345490) (lf 5973401625) (lf 5973401625)) (lf 69827377979451)) (node (node (lf 14429905055) (lf 9150422816960100646942) (lf 14429905055) (lf 14429905055)) (node (lf 12684992669) (lf 141300801273930) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1108000966450266194) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 1319065) (lf 9372080991117006307372) (lf 1319065) (lf 1319065)) (node (lf 1035945575865450695) (lf 141298385584166) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1080992019110232232) (lf 1125997774384349234) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3293511)) (node (node (lf 130304007577765) (lf 9372026952319524274228) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 1157560358258262098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329169461) (lf 3219847))) (node (node (node (lf 96216999387271) (lf 8043600157037493141532) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825639449) (lf 9371927887421373104206) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 747682209934393370) (lf 1794139) (lf 1794139)) (lf 1144052860663513274)) (node (node (lf 50029859676187) (lf 9298140884738121613342) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 97867340546098) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 747687707626749966) (lf 1056857) (lf 1056857)) (lf 3424537)) (node (node (lf 127005875314855) (lf 9371783754641110941742) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143177) (lf 1157522971909570598) (lf 15638143177) (lf 15638143177)) (node (lf 13429788193594314407980) (lf 1108000968060878930) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227987)) (node (node (lf 3288670225) (lf 8855401025763917086774) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 1126035157578367094) (lf 16174948553) (lf 16174948553)) (lf 2023543) (lf 5829873768000938803216))) (node (node (node (lf 114908697059465) (lf 8043735265026314502172) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924949019) (lf 9371927891819419615318) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 134151425589364) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245805)) (node (node (lf 1286173) (lf 7600896320263237877800) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 747686058359308302) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 9003074035555431710734) (lf 2105553) (lf 2105553)) (lf 3309863)) (node (node (lf 128104447402149) (lf 8855401021365870575662) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1157536166854606898) (lf 1679437) (lf 1679437)) (node (lf 8523751471) (lf 9224317884044176670758) (lf 8523751471) (lf 8523751471)) (lf 3260771)) (node (node (lf 168229171789875) (lf 7896134307331279798330) (lf 168229171789875) (lf 168229171789875)) (node (lf 981902380739747986) (lf 90170289356826) (lf 981902380739747986) (lf 981902380739747986)) (lf 136905775440055) (lf 8855364976076177129488)))) (node (node (node (node (lf 13356032135) (lf 6641539521041959993372) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 9371864833728054919240) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 945853787410153522) (lf 135804250415303) (lf 135804250415303)) (lf 136905775554777)) (node (node (lf 1243039680132513816) (lf 6863008537417445982238) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 4094074909) (lf 134151224172660) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1098987170125742150) (lf 14832853149) (lf 14832853149)) (lf 1056889)) (node (node (lf 122608365592731) (lf 9298140890235679752232) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468220762757857351) (lf 1157536165243994138) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 909818395200405542) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3350935)) (node (node (lf 1417261) (lf 9371864822732938641460) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 1157540566511796298) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 9224435001823744327762) (lf 16443662515) (lf 16443662515)) (lf 3211639))) (node (node (node (lf 94568470151309) (lf 6862963500321660567580) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639155) (lf 9372026965513663807564) (lf 12416639155) (lf 12416639155)) (node (lf 5973286937) (lf 1126029658342506604) (lf 5973286937) (lf 5973286937)) (lf 69827243630683)) (node (node (lf 963870386419859602) (lf 8043681222930297585694) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 4228341791) (lf 141302814539880) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 1108013061078171752) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 11544101029) (lf 9297969756748374245422) (lf 11544101029) (lf 11544101029)) (node (lf 1035945575865442438) (lf 111061681578058) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 1062958374717325382) (lf 8255283307) (lf 8255283307)) (lf 3490121)) (node (node (lf 3154436111) (lf 9297996782744185028662) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 1157559260223012968) (lf 7583965261) (lf 7583965261)) (lf 136905641320661) (lf 3375485))) (node (node (node (lf 113811198828687) (lf 7527109337371195686940) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 9298276019115222040654) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1044919785341386778) (lf 67626072694859) (lf 67626072694859)) (lf 2072701)) (node (node (lf 1270064576834289691) (lf 7379481348182792060968) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325167) (lf 115459526590546) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 945846091231412238) (lf 1827037) (lf 1827037)) (lf 3277083)) (node (node (lf 819750800968704134) (lf 9371846805035894243374) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 1157540564095877158) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1108013062688784488) (lf 139104396091565) (lf 139104396091565)) (lf 3539287)) (node (node (lf 11879702697) (lf 9298140897932261146678) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 91268861460518) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69826975031351) (lf 7379409277394614468624))) (node (node (node (lf 7674638256168252850312) (lf 9371927859933582409756) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393267) (lf 9298276023513268551766) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 909818393589792806) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513899808129212)) (node (node (lf 121506572230797) (lf 9297996775047603634216) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 1157533965415399438) (lf 2105533) (lf 2105533)) (node (lf 1990887) (lf 909817295017689114) (lf 1990887) (lf 1990887)) (lf 3457321)) (node (node (lf 128104447402121) (lf 9298140893534214635566) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432139) (lf 1157554858552557618) (lf 14027432139) (lf 14027432139)) (node (lf 8523472943) (lf 7748542335944778924082) (lf 8523472943) (lf 8523472943)) (lf 3211625)) (node (node (lf 133602945179827) (lf 9371873833230728282170) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 1062934183582466074) (lf 1744981) (lf 1744981)) (lf 140204310323415) (lf 9372080975723843518480)))) (node (node (node (node (lf 92919001391241) (lf 7526983236581629083676) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702859460773) (lf 9371873840927309676616) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 1126008767621578822) (lf 135804116164807) (lf 135804116164807)) (lf 136905641238713)) (node (node (lf 14429708441) (lf 9371765731446508404766) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 88520216608782) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 1044946173620453450) (lf 16980353229) (lf 16980353229)) (lf 2105593)) (node (node (lf 8191210140627843104910) (lf 9372062974519473537064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 1157552657918656538) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 1098969579550310438) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 11879686309) (lf 9150539922645040398388) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 1098989370558283850) (lf 6375989263) (lf 6375989263)) (lf 16846315731) (lf 3408249))) (node (node (node (lf 918828892453732493) (lf 8043564128240474112028) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12282388647) (lf 8043744299713359953998) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 909805199450259470) (lf 16711885015) (lf 16711885015)) (lf 13946297033705294348346)) (node (node (lf 1261056277933719577) (lf 8043708244528061857822) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341879) (lf 135250735857782) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1126029658610942060) (lf 14967038111) (lf 14967038111)) (lf 3408145)) (node (node (lf 30239724216359) (lf 7896026214343152943150) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237858288402505) (lf 141302814769256) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 8255266891) (lf 945866983428735050) (lf 8255266891) (lf 8255266891)) (lf 3260747)) (node (node (lf 11745419407) (lf 9371846809433940754486) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 1157559260491448428) (lf 7583965201) (lf 7583965201)) (lf 139104933028021) (lf 3473789))) (node (node (node (lf 927837191354318991) (lf 8855274910680699322396) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 9298140914424935563348) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 1125984578634203162) (lf 121510733439179) (lf 121510733439179)) (lf 68727732019261)) (node (node (lf 102815008776339) (lf 9150368779262130241576) (lf 102815008776339) (lf 102815008776339)) (node (lf 499769) (lf 129753177751660) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 7748380186566983991310) (lf 1826977) (lf 1826977)) (lf 3490077)) (node (node (lf 1035927981531652230) (lf 8043708253324154880046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486237360290627659) (lf 1157554857747251238) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554573168812) (lf 1108019659758551156) (lf 138554573168812) (lf 138554573168812)) (lf 3440993)) (node (node (lf 11879686289) (lf 9372026953419035902006) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 115458117271634) (lf 120410953392339) (lf 120410953392339)) (lf 1684415537855774774) (lf 8855220860888101011472))) (node (node (node (lf 1728659) (lf 6862945487022662680606) (lf 1728659) (lf 1728659)) (node (lf 12819325107) (lf 9298239996915272777818) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956382669815962) (lf 891810592150044722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 69827243728959)) (node (node (lf 990895282853224588) (lf 9371846801737359360040) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1450145) (lf 1157552657113350158) (lf 1450145) (lf 1450145)) (node (lf 15638257831) (lf 1098968479367594010) (lf 15638257831) (lf 15638257831)) (lf 3391789)) (node (node (lf 128105521160357) (lf 9372026949020989390894) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 909835987185123398) (lf 13758980237) (lf 13758980237)) (node (lf 1648386739964330030) (lf 9224281861844227407922) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3211631)) (node (node (lf 102816619585683) (lf 9298122885732774887482) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416787) (lf 91270472073254) (lf 16443416787) (lf 16443416787)) (lf 9372063017957968363702) (lf 6862900447727854010392))))))
set_option maxRecDepth 524288 in
private def p32180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65429a81c509ea1dbc354875107ba101c2078b6d002a382a711cb711c43168427c4ab38d3a1a6c27b864f05122aca70bc37f061d2ace0f584e509ba261c23b844f15662dc45bc86a10d3a0fe41ed87510d521dbc27a853516ee15741c18ad09b331a8434e8e169567261c0f5844f09ee1a7434f85c705ee2dc417e8221156606d46cc8190956713dc34e869f0b8a0fdc1ed874d0d4a1ba46cc8143125b058409b41eb89ca13744c38477089e1a7c34e869b03ce2acc27b864f04d624b47098bad0b8e07ac1168231175e14043008b85080e388471186ef0d561cbc18e839106d20dfc56c4e2185fa0bdc0da81911c420882712c5831755388e0a18161167a388409b41eb89ee1a7434f85c7041e07ac38386a50dd2388a4e3c5770ade271a711c147036a064459e8e21834a2b62709c4f703ce1a7c34e82fd05ee384c1ee83db080e0fdc2e28e2103e21c1c35286e9028a05846fa8b449c431a7c34d822d046218045e54e1389ee1a7c34e869b09d613943a687530d4a1aac394870b03e207bc1168231041e171c5e585010c022e342038e129c3f0fdc1078a569c3b101c1ee4dfb881e37e26fbc3551bcf001c0014dd58b5616a452bc1ef1bd20f6a4d6c7590ea524b627284dd08ee09ac0f382f71bee169c22786a10d3e1a7434d82fd125a1c2438586a90d561dbc3a983db09ea14d44d68a5715162a3c2b485af14b226c41b382230aba375252bc9ad0b4e1a7434d82fd05ee16b42d48225136526b62d386a10d3a0bf417b85670ae6295c2d685a9044a26b252bc3f70d421a7c5288a3986ce0c3a496c26b09ca137423b844f0d421a7c34e869b03de37ec70e8e1f15122a3c2b7856d1302295c0c583670abe24b451c85491bcd387e2d68e1a9c33386427a4e1d8b5e386e27a83db1c331dbc70ac7830ea137ee10786a10d3e1a7434d85351c2a38642b58e1b1bf6260a70dc5a70d3a1a6c27584e50b5a16ac2028a669c331a8434f869d0d362a2c2d58a8c9c2b14d42d386a10d3a13ac27285670aea38542d685ab080a298a70ac20f0d421a7c34e897b1bf7062c2af813b168137de2d384f70d421a7c34e869b1bee14045c28e07045a18042038e150e521a943b58dfb09e9385e0d3855e9c2b13ac2728e1386360ce4708c4050619381e350869d1bb237ee29a8bab0abe069c59e4df783ce04f4350869f05fa0bbc1248baf046207c438387090d4a1aa437487290f2e1dbc6fb8ba90c16176c6fd89da9bef1a8434f869b09fa2e140a2814702c214cc19c83190ae215dc4ef4ab3930e079c27284dd08ee04f4350869f0d3a1a6c17e82ef09f2164c2cc864b049237dc5d78bad04622acc5c28e071c1e182c5d4852b0a5a0ce40b081450dd21bbc35286ab0e0e1cbc0f6831b0b5617444f24e0784621a8434e83670aba381c5d54ab3827a0bbc1808ab3075238360e2819495672acc7064e0f8d421a7c34d89e313b615b44e44e0d802a0cca559c347156537fe1a2852a9bef139426e84770d421a746ff8df71c0e37f45df4e078a6a13d43b586a5032a1ba47034e0b87520cda6fbc4e509ba11dc6ff813d03ce0bbc17e82491bed3826350869d1bf937de2278df70d521bb40ca8e07836a051a6fbc69f0d3a1c243a881ed1bee0f6a702c1411c0713d437487af0ed537fe2278231179637fc35487511c030fe41ed4dff8d421a743b784f50a6a2f0c6fec37d0ab937ee2b384f49bf30f740f88de98ea61d643854de3836e051a4c3c59f130e13e26f0c2311bb313d46ec81f09bbb1a7c34d8d9d884617f24c3c69d0d36167c327846d0512113c350898716de14f46ce8b771ba615726cecb6f0a7a113c27a876d1bc21a9c1b7873d1b3a0c2c1878327131b0f9400149878b3e11b434e869b0c9e37742278de904d614d46fc89870b3e11b434e869b0c9e0a242278de904d626346f14df78b5a37be2d789e0931b083c135813902c205144c4c6e90d4a1c1c0f849878b3e11b434e869b0c9e0a246ee844f1bd2150427284ef027a09ac6f18def071e0bdc29a82fd05de37dc1128df9130e09242fd807f07e1261e350869d130e26242a2898c9bf308b41188df91bb62f2a6fcc59f0d3e1a6c21186009bef37742278de90a821394277813d04d6378c6f7838f07ca0c0417e8df700060c2c290801d030d37de17e82f71beb089409c4ddd8d3e1a746ee4df3828e36843834df183da1c1c35286e9028937be34f869d05fa0bdc0d2813b1bba08926f1c5351bc6376c5a24ded846207c26f5c76f09e937a6350869d1bd22e742af81a7167137a6350869d0a7a37141b7855d1bcf2d046eacae109ca0c0c17b81a51ba937966ec84f49bc71a7c34e82fd05ee08842e34de18a7237126efcda30e7937761ff85c49bb7084427a81ef1bb31dbc6ebc7830e11375607d803c9ba70dbc6e24dd18bae260a6e7c5d514b1373634f869d0436171a6e5cdc106c9372627a83950ee20d946e3c7590e8137166e083629b8700440014dc19b5a1cf26dfc31d1b7b36bc39d441f8d3e1a6c20f85fc9b771a8434d897512f215b41b24db980fa36de00680029b6b00140014db389ea0c746d8c76b1b5f1ebc3944dad8d4e36ae3b684f49b531a7c34e893112c616ac4b24da7949e15bc5244da588420fd26d1c7990ed936863d786e89b3f0e5418e4d9d96de2db429e8d9b872a0d926ccc1a515a1) (ReplayFast.packedGroup 6 0x1ee43c48585099a0efc33687e3053e00cc75649d18d361a7c4f1842d086210e44e889cd10120f8475880029d8b1a7434d869f13c6279417e82f70b4e16ac4c78d9904553afe06488089d7b13bc1818301006601e23d6c6a10d3a157c75b869f05fa0bdc0b08ebd0b2a171c27c813304420214106826b167e13fc27d830105fa0bdc1778b2f16923a8c3d68b4a9d7b1a6c75f86a10d3a157c17e82f71d8a3af44c747ad828a14ec37486ed0d4a1aa43d6879b0c82177c764c44f080e0fd2762c69b0d3e278c4df84350d421a742ae855f1d6e15044f286910b560a6412886130f3e1abc3dc866d091e214c01a8ae49d7f1a8434e855d0abe1a6c34f89e313ca0bf47628ebf0a4213e42d18e5b131e16ac763c6a10d3a157c0d68ae49d7f1a6c350869d0abe15747628eb70d3e278c4f282fd176e16ac4c78e5b010a3afa762c69f0d3a1654761c3070b893b062d58b449d7f1a8434e830105fa157c0998189003a000a75bc69b0d42277c34f89e30a1626fc34e8eb70aba0e34183869d0d36279434f89e3139a16a45724ebd826608aa36ac6b70da93aee01a8eae9d731a7c34e830105fa13e42e385050266061275bc6a10d3a15742af869b13be1a7c4f1850b137e143447582fd05ee0c1c2e285cd0b2e04cc1104eb597362ef434d84e509ba11d45d4845713b13ace5de8b9b08ae2ea2758c4eb06060bf400380c89d5f139418182f701fd3ab607f88529d570bdc17781eb05193a8e2cf8ea29d5314f427a4ea7872a2e4a6e6c5971b993a9670181469d471a7434d864d08e207aa71ac6f11c6a0c6a750c421066d3a7e00a83369d3b020c0014e9b8d421a742ae4e998d3613042794e978a4a189a73cc1dd026639e274ac1dd0266060a41dce95052a0a4441d4e95906e0a744314e938d2e10b425384d49cd310b434b824d0576175417286111cd21c72748c4dd07653a3e17784dd023d036606c80029d1b04b407d4e8b8b3a0832744c4d50d061f143ad4e87855604b406d80fa9d0b05240e24e8388861012738c443061d28e61e18a388b1f1a842c74a39896a3a047388a39088613ca740c49109260c3a73fc71b05c939f62c1857c9ce30f0c73884f29cf70fbc1f8859f08f5222673d8047008a222273dc8b50086254273cc183031213fc0af4e778296071273ac133031139ce2c885fe9ce30d0c1d74e6f8646000a736c1d70319180630084f70c0939ae35b87669cd31ac43d0419985ca066438d86ff8f761bfa3b1c12d094200d407e46b58d6a1d8c26a4749853a122c2a5819d06ea1c0c3b287488f8b1f1c3e24e679aa211646a44e65830e005c1aa4e6388921892730c5290c4d2d2e5a58b4d0609397e2cc84f89cbb164c27c4e5b82660aa41114e59897211da72bc0170005395628284f88d771aec3d7873a8e9f1a9c3a747b58eb21ed2389c7c70e25394e14481949ca30b943c5878d0e3d393e06b86d70d521cfc1b24e4d8e9e392e3cc87b09c93069401b4e478b3a13e23bcc7ab0ef139161bf80388d471a8c3bc854c9c87380c0a14ddd8ed613d247ac6a10d3a1a6c52d856f14a523ce350869d0d3626144bf854512b118f627284dd010a020423c463988b62cf2319c4ef06060c0401980748c631a7434d86310c6618e431e8a8691db1a8434f88f511da142c47946378b363772318c69d0d3618dc5048631142918de31b862b140d390604280029c5f38bc18c472f8eb21cba356c6f107ba1ab43aa4e3f800600140c34e298d421a7c7144e3d86ca38ee6de83189c731ab43784e378de20c7471ac6ad0e6138ce3d786ba931326240a34df3846237cc6f64e318d421a7c295852d0672058418c81431c5f1cbc3ac86ee9c5b0ce41854e2b8d421a7c287851113b538a6287851114e1389e03f8002967b103c428c31d07ba1cf639487af0e991a9e3cc873c83d71a7434d81eb0ca2193427b85930b32167c2d0826b0d4e2dc45d78ded0e121aa43b786ab128e2eaa355cd9916791a9e13588510e9e1d443a986a70d521aac39e876f0e16251c7118ded16ee1a8434e855d1c120dbc7058b6f0a7a0d8a711cbc31b322d224a3c53509e921461358851128e2de41188bca928f251c1188b2b1c462e947048bc30a6a376a711c4591c01251e34f869b16f6251c70583dd0baa175c54249479c120db45bb83910a6a13d43b586a50efe22742eb840f0afe2db40db83a915e522761fc83d890a309ac177813d05fa092444e885107ba0f644a38e0907f22de45598bbe928f382c4a38ba108b22c9a705cb6f08b22c424a3c6a10d3a07c438386a50f2e177c2ee85a91bb2159c4ee489d8d3e1a745bd8bcb165622745d2845913aa37544eb489d9c122acc5e1485185ee09ac09e84e50606251c704836b06da0dfc07e889d10a22c445918ab38a6a376244ec69f0d3627542e889d890a31a8434f830105de0f5455985d113b621442b780cf1286227402b81c495671a6c27584e5139710144e6494784d61a8434e869b1566383c2e889d913be272c4f28571128e062c2af89230a8e2e7422c8b229567101c27784dd075a0ec40088335068a0d1c5598b17162214f46f04ab3957a1a8434f869b156627544ed89e308b2159c6f08b6e95671a6c30585d1173611644ec4987868a10aa0f5c4e509ba261c23b8e0903d62acc711844f027a0c0417784f90b3216843258b7b16ee)) (q (ReplayFast.packedGroup 6 0x261c4cb403189de0c041818077008203bc74d869b0d3a28f43508a370d22139417b8031124e07342a3829d152a067437e87010d721acc37087bf01f619b406584c70212044445d454380c63b44077c69f0d3628ec3508a3709d6139418182fd05ee03bc285850d142e24042a18133132e03fc435898f130f03244c3498f804a261e044880c91e713bc275830105fa007473246f7802e061a2a1c69b0d4228dc74d869d147a06e6493854715c103be34d84e506060bdc0dc80ef01fe21aa0dcc54315ba248c34d8e9b0d3e28ec34e8a3d0d4213ac2728533037216a4519840506a62a9c55c8ea30cb22b12379c28b03d506e656e86a10d3e1a6c51d890104aa14cc49181b88a872b74491869b0d3e28ec35084e506060bdc2d380ff10d603bc480853304aa06e634d869d147a0bdc272830301fe21ac14f848f024a150c3f486a10d3628dc1df81d10d3a28f4348830105de059c37986f50d5e1ac43dc86c10e3a19b403482e5008206e40e288f28a871a8434d8a3703a21a7c51d869109de0c0c18080790042059c40686f708721acc3d2861281df1a6c2a1899715ba3a6c34e8a3d0d4228dc2778303060204cc0c0892700f203ba491c6a10d3e13fc0b7852c8a872b7474d869f0d3628ec34e8a3d0d420bf4177820f0b56150c5df8dcd0b8e2ddc27b85910a5a2f0c0b786a993822d7a2a1c69f0d361a7451e820f15ba1a8451b84ef06060c0417e82ef0a86263c6e685c709ee16442ca852d0a5606040b7807904921fa43c3812903a613d4107869d0d3e173434d86a1146e28f42a38927053228ec27584dd0ede1aa43a8892303d227b40c588f31cd2261c51a492387ee2dec4918b70938309244dfc2310f0d263e34f869b14761a7451e85ab15c9248e2ea83d88ed31da427a48eb89ea377c1b0489f810610123c5c6b30f152126007807681df03bc0cb8547007e2b82404c08f011621223f1c00f00051eb618082fd1c7d1e1e350869f0d3a1a6c34889e513be278c4e689bf077610d42858787124607342a385850f131e243588733067d1e1e34d87870d42277c34f89e3139a26fc28587ad0d3a279417e82f71d0e16ac4c787e3138215145da822b0d421a7c09985328fc71a6c34f89e3113e202412b8127139a26fc21a86a113be23ac01987e303a63b2c76948eb8d361a7c4f1869d13ca3a1c2d5898f113e202412b86a113be27344df850b086a0eec3d6830105ee06cc099833f11d61ce40e886fb82ce1adc37d4e878d361a7c4f1889f1012095c35089df139a26fc4ecc50b086a0eec34887358c261e943598735067d227e3c38ed709d613942028eb11c4d214e0c081368f0f1a6c35089df0d3e278c4e689bf0a1610d41dd869d13ca1a4427584e506060bf42d38eb50a5613dc2e3889f124607342a3829d0b0a1e1c3c486af0d621ee43d0866d0c26123c242825710a627644048e871bce032244fceb50d3e1a7435089cd0a5613dc2e385330b4e1eb434d830105fa0bdc09981b3113e202476f8220913f1a6c35089df0d3e278c4e689bf0a1610d41dd869104ae184c3d086b1113e049c360885300621f8c0e9806a913f1a6c35089df0d3e278c4e689bf0a1610d434e89e50d223ab444f85450fc600cc4e04edf9d623b6e03e80029d6b1a6c35089df0d3a27943d6869f13c627344df850b176a15144e085471246169c76b843509d60c0c17e82f707fe3b6c1bf8033006a3ad43f188530b26227c2e3825504ae23ac40481330192088476ec07d1bcd3b6e34d86a113be1a7c4f189cd137e142c56e4ed980f6379a76bc9cd06193b460d2803a9d9f03ec55ec07b0005227e34e869b13ca0a7c24786a113be0efc0e981290d3e278c34883030c261e7c3d086af0d621b74360875f01ea019c26a80cb020a0104747889e939b1eb434d869f13c61a844ef869d13ca0c0417e89cd0a1214344758ecf157206242a38545124627040998307131e17342d58abc9d9f1a6c35089df0d3e278c4e6850d11d6008c3f1802510123b44767869b0d42277c1df869f13c63b5621c81271d9b01ac765c6c10d623afe36780be939b3afc76689cc9d7f1a6c34f89e309d60c0c17e82571da23afa4e6c69b0d3e278c4e684310d3a27942d486a113be3b2c2a289c10a8e248c3d6869106020bdc30987a10d621b0476a8ab71d7a2af43f181d30b9a171476984f7036604cc2964ed58d361a7c4f189cd08621a744f285a90d22184c3d286b30dee1e8435886c10d42277c76585451382151c49187ad06020bdc7678ed303660d4c5db81670b9a04cc4754ed380661f8c0948ec49d971eb47654ed184aa095c475802510113b3e0e881d311d6008c3f14ecd8f5a1a6c35089df0d3a279418389c10a8a3b2e55c835317693b161df806a8f5b1a6c34f89e30d421a742ae87ad086210d44e68307137d3ade22e8b969397074c1df85848f5b1eb4350869d0aba157c34d84e506060bdc4e58eb710a600d407f4eb79d6e150434d869f13c61a844ef869d13ca1a44275830305fa123c14f866d1d5a1ee4171825504ae1abc47588090f0e03242c28025077626fa4e5c69b0d3e278c34e89e509d613942d385a913953ab614f848f0c2619b43cf89d18f761ee23d6c6a10d3a15742af8eb70a821a6c34f89e313be279434884e506060bdc3d688eb04aa074476289d10c261e7c3d086af0d62) (ReplayFast.packedGroup 6 0x23543c382bd05ca073c48e80251539066634d86a10d3e2a2c044880f04a21a7454685ab0f3e1a443078eb101b2000a06dc01f0042088a06cc69b0d3e1a84545809d013629d42ea878680cb1a6c35086b7101e06644d7870f0d361a841cd88d500ca1adc407812709ca0c0c17b80fb0196036414c8003141e1edc06d82b70d722a0437084ab02150a6634e869b0d422a3434f8a8b033226bc2d5829900ca1a4406c8003141e036c54084850c6a19a20ccc19900ca3b6a358cb1f0c162caa120c69f0d36140c120859d0bfd06660cc82fd05ee08840e3c1a5026d066634d86a107361ac403286b709de1394181830105fa0bdc110822502da04cc4958199038e057c059807b01f600dc0df8076942f1a7c34d8e7292ff1a7c34e83ff053b16542e241c787361adc35880650d3e1a7427584dd09ee141428185c507fe10ac05d41998d3a1a6c3508a8d053a0e6c46a86b10d3e2a2c35b880f04ae049c348814912fe0b040e38198901302ac001471185ca02fc38e86cf8f461b3a1cdc0651db601941cd80a700050e6e3c380650736000a387c08910f51b0e38e82e487371a6c34f86a115160e6c2ea80a914e90e6e03d86b1027a1a6c34f86a115161adc407825708721a74546869109ca0c0c17b82ef073603ec2d3887b0c1e123c14f879d0f3e1ae4357870f0f7208cc33482b50c520a3450746b180ca1a8434d869f1516000c03e807b0d62235405380a90f0e29d430085d516562d9c5bd81eb1d562f44359c26f141d1ac634d86a10d6e203c34f8a8b04ae10e409386b10d5e1b3405f46b18d3a1a6c3508a8d05ee0194001807b09ca0c0c07d887b053e123c35b880f0736169c03f81270d22137436e87b901ea19a4067862908f22a021cdc69b0d4213ac272830305fa0bdc03e807f00f6089420280fb101229920e4c4fd1bfd06e6042822480cb019400684ef06060c04003807680cb001c006801509de1c4474880650d361a843fa869f15161adc4078439024e1a74546869114aa06e44bf804703922bdc033839b072a1b0c57c86b306fe1d84018848b09a906e618082ef1ced019634d86a10fea000435b880f024e24740e780070372285c35886c100d601941da804114aa39bc3884a178d361a7c3508a8b04ae10e40938ebe93db1b3c3d186c08e231a6c35084ef06020c0c03b87f509ba0ed41dc8a5500620dfc1d746b79d62000c126c6a10d361a74546869f15161a4404c89ed013a026c03e807f00f6235443d8a750f0e180421685d5049a0af45958baf16f6033c0668dd5141e183c75587a904661adc38847c78f8e1c3a4f6c4e506060bdc03d80fa931f1d9436942bb8a1e2ada111c6a10d36088c28582ba84471a8434d82231459256618082fd1ce924be2868ab6924f135436787a30ebd240635986c291ff0e5452c486b8f8e1b82352c6a50e520c62424c7af0f2d20361378dd88fd305b409c46fd87b237a40f646a98d3e1a6c17e82ef0492164428084290bf9152e18082f7007206ca0facb891756103c5e140a18d421a7434d80a103ea2a322a4cb7717860bf417786a88577144448e42238a1a23fa0fac549125d0286350869b014106e6350869f0a661a6c545891d145a144455b40a18a8a152c49540318142088c2d386fd0a1200c434f869b14761a8451b869103723ac440681270872184c3d086b10d8207d442487e903a63b120fac1b90dfa088c01886a10d3a0bdc180869f05fa0bbc29684f709fe171c11081f503e6003470641f585ee0bf401882230d3e1bf434e86a10a5a13dc2e382210d3628dc48081d1147614242d380a10d2206e4758880d0872184c3d086b10e3a049c0008a3d131e151c49384e506061e1c106818b050e256407d82bb10d60a7c17241b98dfa088c01886a10d3a1a7c17e82f7000606e429684f70b8e01f411041b980621a6c3508a370d3a28f44c78547124e000c37e822305ee0c040dc869f09de139418182fd13da165c04085c701f607d401c830b06a601dc0c181bf1cf127b637e822300621a6c34e82f706021a7c51d84eb09ba0bf411085c70b22164c2ca830b068a0d4c2158183146a27943c385d51691279617b82ef0292278e03d8997851a0652050c0310d361a7c51d82fd05ee094412689970f0e028400181f50441088e4f1822300621a6c27584e505fa0bdc1158edf080a265c406808f1465278e11180310d360bdc272830305fa168c04280031d6208ac406899704160a1c07d808910d52126277830306020bf400c88490305028634f869b1476095c126880d01421e1a111c69b0d3a28f4018869f14760bf417b82231d82265a4efc013000527365d084571799270617e82f70441263e74d80311681261e1a9830a91771a8434f84ff02ee14b20dcc69b1d361a8451b869d147a0bdc1808031036606e2380c6b70d8d1bf634f869b14761a8451b86fd120214340188b3e8dfb00c418082fd03121a7c34d8a3b0d4228dc37e8a170a162cfa37ec69b0d3e28ec3508a37004600943f4880d0252074c077c3bf00d610e412b8eca806300c409b81a501dd150e18a81cd9b6213d2018c30b0d3600c401185430fd100c6077869b0d3e28ec34e8a3d09de13ac272830306020bf417b80310b4e16ac2d48997146604cc2028225010a00ec001800d00ed00c6077869b09d60c0c17e85430fd200c4435803d0266))) (q (q (ReplayFast.packedGroup 6 0x1a6c34f8a8f00d61b1c392873908a628c428584350679114e1a380ee80c7018c54e441f8b36107a031c69d0d36152c518830305fa13ac064881100c603bc1b8869f151e019409383450da6114a2a5c69b0d3a0c0c17e84eb0192204434f8a8f0a960192077c0ef15421834555454b88720efc0e981290a1601ac19f86c70e4a1ce2093c01f0d3a1a6c18184eb09ca0bf417b80c901f62044001808301023a0c1128a67011e26ca077c69d0d361a7c54780650a96142c2868a3112420744012802310221fdc09380ee8da7007c34e869b05fa0bdc43e808b0112299c4d98307045604cc01f469190fa02244d9454b8a960d4c34841d180ca1a7434d81d103a6248401187f68a97152c348caff170e183634e869b09de13741ce860c8a971a7c350853302ee13bc26e830105de152a1b8c00706e118361d98a5a8a970ecc0e2854a86e300541b884ef06021834350869f09ba0bbc29983b31cee152e34e869b14b6152c03243718d361a74032869f151e18341b88a308c1b183434d869d0d22296a362c7650d891a4634e869b00ca0c041778571130a004c0e2460d89de137419183b280371a8434f830309de0c0403b801b003214ca033c1d3077e019a2a5c571130900c618184ef060201e40028074803f007c2a5835305ee0bf400f854b0d421a7c29981810d3a14ac27b85c704421a6c0188edf102100c634f869d0d3600c4518454b8d3a1a6c34f8a8f06060bf427580c9102210e412b85a7003e142434886130f4e1d9436980bf824e02fa1ddc69f0d3613ec2fe42518b2217f200fc25105ee13941818ecf003d0946003869b0d3a1a7c54783bb00c9007e34e869b0d3e2a3c032801f04a20eee1dd8a3111e6114e497892084a31a7434d869f151e007c758881104ae21f42d380650d2209442a58a3087771a6c34e8eb110221a7c018ca8f04ae169c4ec8064803f1a6c34e887d024a169c34f8a8f00ca1a440188a310776142c21a84530a960cfc171825504ae1ccc49088110f46007c360806b0fed114e032869d0d361a7c54783718a162ada018c97f0d361a7401889b310fa04942d3869f151e0194348830309de13ac27284dd05fa094406483551022027c12b84390c1a28f401e83b7091a2564490850d1752184c3cf87a10f761e8c00187450ebe01ec1b884d5163e0d5c2298477150d183634e869b101d094634e869b0d3e2a3c128825504ae2484012881084a31a7434d869f151e0194128881108721834286892100461fdc0e983bf0e69203e183808b14cd1cd60928ecc8c1b1a7434d869f151e09444088439024a169c34886130f4e1d9436980be84a30d1c4bf81250b4e1a7434d869f151e01943488021004a1fdc49081d3077e14345d48b8704a218343d087a30d8201aa128c69d0d3613ac26e85cf081e10ac53d40318d3a1a6c43e85a70d3e2a3c0328691041e09442e680891022152c51883071d3600c22a5c3bb0a1610d439a403186060bf427580c90d3a1a7c2e683070042009409c854b007e00c23fac5910f7313ec27c409f957a027a050c421016900c6350869d014200c238dc34706151c3e143820c8dbf1d9436f46dd8b2213e20fcc1110389027e34f869d05ee0bbc04f86dd051a165c2e381f900051b762c984f903d6141456640fd8b062d7a04fc4e505ee0c0c07e869b0dc21b7404f84f7032a1c3c565824d849a21dc43280d3105d1c3e1818e8f00ae0cdc371c0a90005093612688b3019e2822051c583163d027e37086dd09ca0bdc18180fd00ca1a7c34e869b09de0c041778193032a171c2e284f90a02141427e81c51d721adc04f8dcd034e0e3c2a480310a8a2b2c43e8a8701a2285204fc0a3060e270476f802d013e088c56e46e18d3a1a6c2c9864e8dbb139426e84790b2a1a7c34e898d0b891ae631e80028d6f0ea41b646b38d3a1a6c32846af8d3a1a6c27284dd08f611dc2cf864e873739442c242bb868e00aa14cc0650d3e1a6c509850d11f1093606880cd11a1028e18082f7014506661d8833281b72d6c5dc823116e5027e032869f0d3628bc15d891e80cb1a8434d84e506060bdc032809f01fe21ea050c5650141028e74d81b2813f027c6f380a2813f1a6c350809f05fa0bdc126807d101e088404489ae81430284570409f8146036c350869b0d3a2a3434f8a8b09d6139417e82f7013e169c2d589af080a08940428de6813f027c35787b90dba1a7434d86a1151a0a7c24786910cd218a434e869b0d422a3414f848f024a019417b82ef01ea2b940658dcd051a1acc56840db8d361a8453286a10d36022c35b880e81b301ec14640a380ca2a7204fc69b0d42049434f8a8b0d9a027c407843904ae02fa04fc0650d361a7c3508a8b09de0c0c180809f0fea01e406d801f004214cc56e409f8d361a7c3508a8b014629d404f82550332247204fc69b0d42027c4d780a314ea1e7c75882fd0d361a7c3508a8b085a1a4417b80031dbe036411285a70c1d066618182fd09d60324758869b0d3e1a84545842d0eba1a74546848f024a1a440128a2d077a135425788d50132000a051c09d0146000a04fc6e30d361a8409280650d3e2a2c2778303060202244078199099210b453a809f014a23543c382bd021e010403a87f50d361a8434f8a8b033210d4516842d14ea022440782510e361a74546829f024a0194348809f014a) (ReplayFast.packedGroup 6 0x6d418082fd14f52376350869f11b92a561378b1e8dcf042427584dd05fa0bbc1248a3708561b9c547c00d14c91b9e27584dd08561d5c34d84e508f21b9c5478a9504622dac549cb5715262c3a54ac4dd09ca11e434d8b7d16222dc4549c67d081e116c5374a8f89ba139423c82f705de0a3434f869d17a22d9c5bd8baf1656116c1378a07140a2a1e6ea8e128dcf0bdc177828d032a06d417e82490dce0c0417e82f705de1e1c33e8a7b96d6051c37887170ee629b64a38bc71b322d2a3abc2ef05fa09245c98b8f16a226fc5b6457f8e5614ec33e87990f0215fa373cbd116ce2dec595826f1311042634f869b09de137418082f705de2c1c57b8af314ce07141d981950a7609ac146810915fa10b44dd8407095f2954300442d889e115c1b68af888231a8453d4109819606542e78a9309ee1a8434f869b07a6020c54385fb14da0fd457c80e1072a21f449f84af02121b9c3928757082210b4546ca5912c62a2e2b78a50927f1a8434d893f12b92a1e34f869b1503108c3004a7b9312271c3c34a6794ce2c1a517c1b51311289634f869b00ca29e42858a249443270c2e98a4293d31a8434f8a710ba6273a46dc22311b615bc487c6a1121d26365b98b871772036c6fd8ba891db088c350869f131a18bc4768a0b0a2227a24c6c6a10d3e1a744c6491b8d421a7409f856f123618b448a491f8e5e0c72487c90f1c522882111c69f0d360194111891f0a1e28ba4aac6411c9a0f7246dc6a10d3e236a4a9c50d0a1e255246ec97b11ba14444a94a758c5a2142536c4f708de0fd2533c2ef05fa09245788b0515e626fe33e89be94cb01ec08880bc92271a7c34d806514f21434489491d80f624724b8cdd916f5236e4b888db0a1a25ba52dc07d041929561168dd8935f1ca44d74a3d880e36ca4dec40f137738641ee48e58d421a7c4728e2b137614344de46ad97a22df45d98231081e1ab40a34a3b8b8e2d8a51bc00d1c4d28d65e88df316f923a65ad80db11cf26245b948e58d421a7c47388e90a162392519c4ef09d63b741aa4a2d86020bf476e81869213380c0a2490792a228b42b7890714a2144450c48fb920e242428588fa923f1a7c34d8223123d28c633e857e8ebf1a7c34d875e92a31a8434f896312c2142c4a84a2d8d3e1a6c1118a58927f291c2b78a408ebf1d7c51685d30ba224fa516c69b0d3e1d7c3c385d512e528ae006811100c1285639d857f141f1ebc3bf49f785fa0bbc12480db0f0d27d671b81469223142c48849d984622dc24e0cbcb12fe2eba4dbca6d0c5e29ba4d9c77309e926be203831c931b2a2448d851114550ede27784eb076d26165af8bc304622dda497c69d0f0e26d431689b6925718ec31a801e9243020448ec11101d923e646a8a4f0c5e2932479c3951711235634e869b13e227dc31689f4911b1a6c00f89790c6a253a3efc56d0fbe0114446457786de23aa2b8c5770ae2019244fc69b06020bbc5768b07072a117457b85050a020714582867d111701942b8897890fb1a8434d88c5118215bc445487b873223aa43bc45d10cb14fc6e2482f89ea36c418c481192a2287c2b78a18901f22243f345bb8b7613e23fbc1df00e91e8629e857d06c2371c3c2479f896e1a3a3afc9431ba225c239cc3c9092613ca39ac3d100e91b4e2e1849b0ce91b1e34e82650b7e188a07fc12d01fd1abe05e80b7000e098c0644691810a0fd2306c29f0cd5152e2cc87b8883f135c26d838e87c310f425d83c309e50eee17c82e90a0a07120e8c00d00b1049e0068abc80c71664327401f80c6007c6db40fb9c6a051200fc00101f61a7434d830309d60bf41dd83530192204400f8a670116049c43e401f803e13ac27281d08777007c27584e5061a074603f840481f7007c34e869b0d3e2a3c032830309de13ac27282fd05ee107c0e88a670776142c2868a3112420d5400e802500062044047808b136621f4112808101f50eee34d869d03a2299c34f8a8f003e2edc2d689b3083e018c27784eb05fa0bdc1fc822517520c3404283b7800600141aa41d180c607446db801f176e1a7434d84eb09ca0bf417b8405010a0eea0e8c41f00c6010400f869d0d361a7c547806509de13ac272850b0a1a28c44908355060e007401181d1147a000c3fb83b7025201a436387250ece10141f083e514f62a1c2418e92883f018c00880030a96107c00f84eb09ca0214708454b883e018c008801f09d613941868003113e019434e869b0d3e2a3c518850b00c600442a58eab16b614140df83350156057a2a5cb1f16e6018c34e869b142a09bc5de81eb16b610d60df8194883f018c0088347083e10d400144538d5e1aca21ac07b003e1a7434d830309d6139417e82f7019203ec11286911021107e34d869d003e0c0c27584e505ee107c04280811dbe101407d881114ce022c43e441f9b86018a1ddc22516e608444d941c98d421a7c0e440ef8a02107a031c0ef07760d141dd806301de1a7434d869f151e019418082fd167e1434490834703110eee031869d0d361a7c54780651462142c59f869f01de1a8421a437196062bfc3058b0484ab166c1dd41b984aa059a031c0ef06e2007c34e869b060613bc27584e506020bf417b80630fee01dc03a8347037110d627e852a83730c3418584050066000c0dc813a80c7018c03283bf03a604a407783110d3a)) (q (ReplayFast.packedGroup 6 0x141434f830309de0c0417e82f70c7a08b40a780a70136018402c83910062069409c8079044a00b42e2833907ee2b440f8870b0eb21d4c35283db17091a963528706806313741db869b09ee1a74327828b09ca193423b80d7001e06fc03083670a0a13fc27784eb00620d54185463d81ae06fc00781570a0a1a6c27b869d076e193c145864d03221374272847709d613fc18184ef060218f40b681a506aa01e46f9805c8c7b035c34d84f70d3a0edc3278289051619340df819109ba139423b84eb0d3e0bf417b82210b8e101418082f71c12385c0d9403181ae06fc0c8800f0d3613dc34e83b70c9a193c18082f700b200c403681b2876f035c31e800f076e000a31ec0d70a0613fc350869d0c790ede1db80d705ee0bbc0df89e2876f035c28184ff0d421a741db863d960e2bfc582867d00ca160c580855f035a2b1a1dbc3b7010a1f8c06b442d921e288c28688fc876f035c27b84e509ba0edc31e8479050e06540aa820c876f035c281850509d61374215869b09de0edc5838af707662c1457e842d0cfa103c53743b781ae003c76d40d789ee1a7434d80d70c9e1934144828b03d60cb438687170ee603f42368ea916a503f627284dd01fa11da196cb4f04d613dc34f869d1475035e06b8501076e0cb46e18a66865b0edc06b8ab3065a2b9a559c0d7076e14045594921841e171a196c32d09ca137406b83b7124211ec27e867d00ca370c514caff0b063824580492186020bbc1438dc31c19227e27284dd06020bbc23c8287032a36dc0e2432d876e035c27b889f07ea0cb4001489f81ae140449084fd0d3e1a6c44f836d06420ea45838aff160a2bf4576867d08b60194542850b1451227e06b83b7113e2b9e6e18b06913f035c2808921076e227c559cdc31609248618082ef050e065449081c4913f19f41db80d71402370c34d84ef09ba0ec457c889f149d28064eb8eb71635275e22d8457162d246634f869b00ca2a142868918876f035c280807d14ce0edc03f84e509ba275603d8478938b139426e847b010611d21dbc6b700fe0eda497c92f1256275a1dbc07b0a021a6c17b82ef051a0edc5b58b4f161e2d9c5ab826f0cfa26e622d8a08876f0bdc177828d0a020bf412484fd0d421a7c1db8bbd17a22cb45d98ba716fa1164118878713aa274c2b6850b138a0c844dc43b78326140417782fd049213f427b869f0d3a13ac27282f7076e04244eb80db0b0626146cc81ad0442171c202830d064a26dc57385d58d3e1a6c33e85d51509275e34e8787125e18bc4eb43b7925624bc1db8231165611745d243b79c162dc2084c6a10d3a019453f862f1405035e27b869f0d3a1a6c084864f0c9a09ac144828b089e07ac5788b4f161e380c27d8ab3076e035c51d80fd8e1a1c5c3b989471b61035e5ad8b5104d61a8434e84ef09ba0eb45a9853d072a0d9439d873f0f5e1e0c3bf86d701ae040450081b5031615f42af80fc95672d3c227869f0d36139426e807f08ee2d5c5598601080e02a41ee80310ea22d7c3c18e138a6a37aa559c26b045a029c0188ab316bd380e6db869b09ee1a743278289051607ac5a78b6716a21934227826b0d3e380c2368b57081e0f743a987590e1628ee0f7820f042228ea701c4e509ba01fc23b4dfb889e0f7250ec36f0615242e485850f14391cae58f872a9be70d9c18540318d421a742ae855f035a0d9c0c580610062017a6efc53b0cb2251c31f8e4b0ed937462c18db19c122d7a53dc18b0abd042653d8db9021136b66cc8b34969715bc2b689f4944f160c524491b844623942b7891b144e2d5c22d8b0e90231a8434d8810947f1a7434d8a45148e18b451f4a018322018402f80051d7a0c2a4ffce2f028d26de34e869b136e24ac500862d13fd15fe2bf831c963f1e643c04b1188b228fa575c05500052a4e34d8a9295731a8434d8ba5175e0e5422b8ab895cb1374272847917a22ecc2078acd06da0e4418e87290f5e1dac4a38e09178d2b365668ea7174d2b365e88bb3165a2e9c22c8b3c8dcf14ec33e86e6956f14fc22e836494f7042427784dd06020bbc5838af115ee29ec27d81c507662bfc0ca828715da2b342278ab704d614ec27d8aff0d421a7c34d8601045a13d43b5876d0f5e1e6439486e90f62051c0a286410ae215bc18c8ae18a222942566c6a10d360db457c839508ba2ae66d3895e956f101c0ca826b0a761a8434f844f09ea1dac3b687af0f321ca437487b1063a0c6c32085710ada25ec2888142936f1a7434d89b713f529ee0848b07160a2bdc34d84ef09ba0c0417781c50766065429d867d04d629ec1b68af9072a293c143845d15d929ee22786e78c8236b43d841098d3e1a6c08486e7146e003453d8b930a762adc300822d157a2ae2565c26b1bb12ae65b68b93101b203458a4ab7972614ec2038127170a2e4c5538b1494f7003455e8a7a955714ec27a4a9d8a7636ca53dca3709f61a7c34d84e509ba0bdc177828d08f229ec1168601080e2a743188db307220e541b68b97162e2a9e22d89ba953b0bdc177828d032a06d40068003013a2a745b5830105fa05840c281431b321bc45e38717154314d44d94a9d89de13ac54e8355004e01b45754a9d805a2b12513c6a10d3e289c53e8511122929ee17b82ef051a06540da84dd09ca11e453d86311d4a2d3c4068b0e94f70bdc177828d032a) (ReplayFast.packedGroup 6 0xc0418184ef0a0a0bbc0e2819109fa0bf40c281a500ea061c00580031b3206542808321065200a476f824900f63aac5b38b5f16b628942c189e8885b00c402080470a0a0bbc18081c5032a140427e869b01ae24fc19283b716b62ee40db89670cfa1bcc5de43b790221a8434f89c30445035e01880410a0a0bbc18081c50a0213f434d82fd06420ca42168b5b177206dc3af8973049219f44888bbc808f13ac26e83b70a0610ac277803100820ecc27f84f70d421a7c34e869b0606139417e82f713e623b4327864d051609ac23b8e8f008e2b9406b814d0316157c0fa81370b0614d411080650b8e23bc1ce8b8f16da175c6ec48ef85fa0bdc11086a10d3e1a745288a531d82266a06bc4dd0d3613dc34e88ed0c9e0a2c272864d08ee0c0c01880411d1e13bc1d983690d42064431980d70ae21f7c3f08045111d035e26e84ef006201041db83b30d3613dc34e88ed0c9e0a2c272864d08ee0da40c8863305ee1d8c28184eb08560c0c7478047002613fc57282fd11de053c05d80c902da035a477c01309ba13bc0188041076613fc350869f02ae23bc48349c391f62a1c4a848ef89de13ac1aa8ab3117b026c013404789ba13bc018804107660da428184ff0d421a740238155029a062c2af89c3148a244c1ce856d13d22e3a023c031008206444eb8633008e1fae45e80430fd523b626e84ef006201041db83b30a0613fc52d8195029a29d457288fd15c201ec55988ed044615b44774ae1876e140c53a88fd14b61374277803100820ecc34e869b09ca11e41b689ff140223e253ac3b714b606540a6815509d61374281842b09de00c402083b309fe139453a847913de01ec559842d148b0e745c349ef8d421a7c34e869b13de29045238a43148a240c286862f177929d626e84ef006201041d9869f0d360db44db89ff17a228865108a4694b727cc1db82f705de28ee1468a2780262af24e1c69f0d36291c52189c31252174c5e147d993ae011e02380490fb127ce1db84f713e606540aa8a5a93e7244427584dd076e140c21584ef006201041d984ff0d421a74272828708f20db44ff88e713e6062c2af8a3b15ca23f40fa8a01144d28ee51d8929178d27ce27584dd08561a7434d893f12ce25944af862d11f9239e26e84e508f213ac21586a10d3606d449f88fd1402369a1dbc03100820bbc18089f3038a0edc27b869f0d3a1a6c0ca826b14ea101c300822d11ce19341458eab169e03f40f848e78d361a7c4f98a75080e1804116803100820bbc18081c5032a09ac1db84fb05ee0a3403d8ab315ce2b8446b88e716b52b864f984fb15ce2acc570803094eb00c402082ef060207140ca83b709ee1a7434d8a750c9a0a2c2278eab16a22d5c549885094eb00c402082ef060227cc0e2819509ba13bc1d983b709f61a7434d82f7051a01ec5598ae71602235c5c38bbd17520e744b38a7512c9235e34f88d6960300c427d8ae1836e2b1e02082ef0602071426e84ef07661a8434f8b5b1526204411188fb150f15bc57048fb8d421a7c47d49f3806201041778301038a137427783b3076e0bf412484eb08561a7c34e869b032a09ac4f98757121618f447e839d036e1d7c4b3896312ca2dec5d7862d150d27ce018804105de0c040e28195076e0a2c5638eab1525242e02082ef0602071426e84ef076613ac2158757073a24fa477c8ed0d3e1a74485862f11de14344f94aed82c2390a47ecb9311fa2f4231ec63d16cd2b9e18082fd1bce061a494c6a10d3a2904522854712512b965c38bb9081e2ea2563c3b709ee1a7434d864d0516113c7558b5114462d9a559c4ef09d637da549c39d16a128b626e84ef006201041d9869d0d360db44ff896712ca257c6d4862d1799275e350869b12ba23764b7856d12e50ede018804105de0c041db81c509ba13bc1d984fb09ca24440ca828708f20db44ff8a2d11ba237e26e84e508f21a8434f896112c6257c46c8a010a1a2ef246ec4dd09ca11e4277804107661a8434d81b716a22d5c5b5839d13ae369a46bc8dd12a6237c28588d6876f0edc5c78031008213bc27284dd06020bbc4888bd1076607140ca828708f20db455c4a3b8d3a1a6c27284dd148e291451f862f08f20a1c4f7463d96a2103c5ab442d8d3e18f42164a23967a2d5a4f1c50d17690ede27584dd085600c402084ef09ca0c0417783b71b32244428383b3038a06440ca81a5050e11e41b6838f13c607cc09c8521061527fe1cc839d1701278e03e8031008213dc18184eb041208341438e8f0d5d244627b869d0d36243e144864e876f00c4020830105de07141db48fd881e2eca1dbc6a10d3e0c0417e81951ca60a1c1db822d03e6141c47e83390a663b740c148fd89ba139423c84ef006201041d9836d09ee1a7434f85c711fa2d445c08b8d036e0e646d448fd89ba139423c84eb085600c41ce8ae5152606dc4ff463d8d3e243c7148910876f13742728e53032a0a1c23c84eb085600c43af81b716a22a4c5b540d786020bdc7048e45036500c627b869d0d36035c28283b70c9a113c0188af70c7a11b457c86a58a7a372231ec3b70d3613dc34e864f051200c457980d70a062c142828af70c9a113c135869f15fa103c1ee87530eb21c2c0f7820f0b8e0844581403181ae003c001807f01ae06fc0c8800f0d3613dc34e83b70c9a113c327828904d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8602082ef060207143508b5b16be2d8c43e85831b52010c3f7415181ae00c402087d915cd029606b8047010a02940a88002814b011c04280d706020bf405284fd030e1f7e0058002814b1374277803100820ecc1778301038a0c0c0c88195050e3a3c3f380a513fe0da4319803100820bbc18081c50d421a6c3f580450fbe1f823f5c6a10d361f7c44740a58fce00c402082ef060207140c884dd09de0ecc06b81610d421a6c4b38961014a1fac27d8b670ace390a3f5c03100820bbc18081c5008e021406b82fd030a061c6e681331b52000c5db801d12a102963f38911006201041778301038a02923f3c571060600c402082ef060207140ca82871d1e064426e84ef0766011c04280d70d421a7c17e87eb100a13ec0c28187034a01d400187f1003a1f9c0db8b5a8fcf227c02187e70a161fba44fc8c10a1622d2402c1b716cd1fae181803100820bbc18081c5032a0a1c74781911222137427783b3008e021434f869b09ca24c423d83690c6620143f887f30ba2227c3f547f3918a010c3f947f19186010c3f84931808e021427b83f5113e2016018804105de0c040e28191008e021406b84f705fa082476e8e9484471a7c34d82231b9e1e1a111c5d10bae272207ec9d716b5029626e84ef006201041d9869f008e13dc34e8963044603f44a4895d03e602942e38a2d126220141ef808f12b5252634e869b12ce25944a480fd0c5e2dac4fa8b9281af035c4f9c9df00fe011a4b6c37f06d123ee2c18b8891db02144ef48e98012000a06bc03100820c0417781c501ad144654a88e8864f0c9c4fa450f8c16177206dc6a111f6036c288850d1431036e350869f14a2143c50d40d7808e00c402086a10d3e1a6c181819101ae23b427e850116ce2ee40db88d706420cb41cc8ba506d225cc3198e8f0fbe036a476c0d70062010427784dd11da25b45b384fb07662a4c1968b5a92db23b406b8195008e00c402086a10d3e1a7434d84ef09ba3a8c4b68eab076625cc4ff8967065a25944b089d709f614cc5c78bd1174a0ce42b3862d1c79275e01889ff008e3a8c34f869b0a0e2e1c5de8b9b0ace18b41b2873b0f5e1ca4374831d1bc6266e203822d0c0125b60238ea30062035c350869f12da13ec2998b8f17a20ce41ce853b105d23b606b8195006213bc27589f316a22d9c27d8a93158e0ce41aa83190e521ebc39d876b1dba23b24b6c96d0486141a4b6c0470d3e1a6c540850681af035c4b6899b0b9e0bf41778249008e0054720499b808e10843af496d81ae173c01880410d3613bc26e82fd05de25b41d98a9312ce258c33e824912222daa4b6c0d70b9e06540238031008213bc26e82fd05de25b41248eab0766258c4ff897388de0db24b6c0471d4600c406b8195008213dc350869f0d3a13bc27284dd050e02144cd8533076625b40f985c7145a11ec1b4889f008e13dc18383f092db1374277803100820ecc0238ea309ee1a7c34e869b0ebe258c4ff839d06da2e4c1ef867d0b8a007c4c1896d0b522e324b1c93d04471a7c34d89670ba6258a06bc19500621a8434f80d709fa14cc19c822313e62d4454983190e521ebc39d876b11db0edc1458aab16d50ede27b869d0d360bdc177828d0c9a25cc2278b530a7a0d92193c5d11391088e06b84fd09ba13bc01880410766065434d8303060224441438e8f13e62a4c5b5887d0cfa010c3f98edd00ed035e2e78195008e00c4020830305fa0bbc4cd89d7049227cc5ad857101ae23b41db828b064e0c94747807f0179035e190822301ad27ce0db803093af011c042899b13870054001499b8b9e141a4b9c04709ee241e34e869b11bf11b4326479b8f061e6a3d9c7830f65227e0588002865b1a8434f88d912c614344b040fd8d3e1a6c4b385d112c5036e03289830a1a2382023c0db080e011c282830109fa0bf419680fd030e002c1a3833081fb00c402080470a0a0bbc18081c5032a13dc34e869b11be227c326828b1d5603f244fc04705de141446f889f064e00c40208301038a065417b88ef957a0a32476c69f0d3615c40db8b5b16ce2dac33e806514b2143448648df865a00c402080470a0a0bbc18081c5032a140427e84e509ba2444143847906da23b40db88df07322e6c5d38ba50cfa280448c48ed96b62d9c5ab8b5316d6115c33e891891bb2af4755432d80620104023850505de0c040e28195032213f427b869d0d360c0c27782fd05ee0c84195889f030a061c0d2800300ea00a476f807b051a3aac32680fd81fa0cb244fc0310082011c28282ef0602071406d84070a0213f417e8223036e235c5dc875f045a09240a389110de22ef438b853b1365088e17e82ef16b62d9c11185d70cfa23945b58e5304911f6618184dd05de01ec08f46f388e607aa216cabd08f1036e0188041008e14141778301038a13f418184ef05fa06440ca842d01b606140c381a5001601d400186f311da0e443ec46f38606137417780df023d036e216839100620104023850505de0c040e2819504d6140427e86f3064a15c41cc88d717362ea41b6844f113e2dcc06d8df8913f011c282891100fa227a379c42d00620104023850505de0c040e286a10d3615c446e442d80620104023850505de0c040e2819109fa0c0c27782fd085a06140c381a50016000c03a86f3127e23b61928811813a00a2379c0310082) (ReplayFast.packedGroup 6 0x223c3d7876b1555227e052801b116a235c31b869f0d3609ac755807b0a7623e41b6844f1b6e23fc1ce8afd15e6376444f89ba91ff1a7c34d84f50ed61ebc394888f063a06dc203890e91f3235c755807b09de137447f48b591f2029445a8b93123707ac488c28b00c522d647c84ef09ba0eb4052801b027a18dc27288b500c62ecc23a8ba70a7a07e45de8b2d08b23a9c48841f986020bbc03d80ed03f20652488c6a10d3e1a6c5278a4b149214342b78e4280c71a7434d8062916b23e4052801b11ae1a7c34d826b1d560a2c5d38b7d1d4e14f445a48f992222e04052801b027a18dc5c28457170e139426e862908ea13bc1d6830105fa23e4461810911f615b46cc8185123123e64888b81014a006c09e88d70c6e2e1422b84e509ba18a423a84ef075a1a8434e82f705de09ac14688f913fe2bdc515818b0abe2e246ef86dd171923e65c384ef09ba0eb435088f911f62922488c8d7014a006c31b891111ab139426e862908ea13bc1d688c313fe0e545b78af9123a139426e862908ea1a6c5008b17021209bc2b68a089187235449588c29223137431484ef075a0bdc177828d00f624444ff83951b6e2be2488c62905ee0bbc146826b0a761a7c34d84f50ed61ebc394888f063a06d40db84071456243e2578af291f301ec27784dd075a13ac18082fd1b3206146fb80da91af006c05280478b3a1a7c34d804691871a7434d88f88a9301944fb85830a91029605288c3010613bc26e88d712e623fe6db83b291af04f417782fd014a006c27c85a304921654751869f09de13741d688d7174e2df45e88bbd179a3a9c118860b1391235e27784dd075a04f40528ea3003613e42d187570b2a14ec46b8ba511e70e54473c4f50ed61dc43d787590e521d0446dc3191c5a0dbc1b048d7827a0bbc17e82490d3e1a6c33e89f70f0e08c45bc8b6f0c1623fa461c8c31d5604f417780a506020654462ca370389230e052884d80361f9e2d184f88d5b2e3c5c38b9311f60cb633e8064814b13ac26e842b027a0c0417e82ef065a230c12480a5082310440ca40a5827a0bbc17e824909d6137421584e505ee07ac23c8757032a06d405281930fce2df45668b2d17a228d447e86ad06d608c4068876310991f9e26e84e503d611e409e82ef05fa0924350869f0c6226dc49787e716562ebc5bd826f08b62814501850d1c85014e04080ed00a6000a461c13d065a065417783011b720712196c4eb09ba10ac09e830105fa0bbc46182491d560cb4208ca8f03890cb609e8eab051613ac26e842b0eae0bbc17e824904d61044462836d089e0384071898d065a0e745478a66865b04f427584dd0856231417782fd04920c0451580bd14ce001c0db81870659231609e82ef05fa092427584dd085613bc5478e90882304f427584dd08561d5c17782fd049213bc1d688c516fa2f441188410918b139426e8475027a0bbc17e8249157219f43af87870ae21f9c49f48c3803613e434f869b09ca137400e82870b2e11e44618b8f170e2e4c58a8b85171a19f4305845b1509230e26e84e5003a0a1c23c801b09f2080c27788c511860db40c88aeb0765230e350869d118a157c00e8287003613e40fd82010406165c135813d06020bbc56688c3140207143d681350a7613d43b687990f6218fc59c8b450cb207d44798a9c918b1374272801d050e11e400d84f90402080c09e84ef031623143d7872911860db41c88e9106320c743d6833915ca23f448d88d6918b1374272801d08f213ac215813d09de1dac461836d1d221eb45558bbd11fa28cc46d48c389ba139423c84eb085613bc1d68acd15721d7c2b888e6918308440f748b59bb213d4116876b0c0a1ebc4d7489f845a101c302488f8d3e1a6c39486e9063a266c0a3487d96ce2d4434e869b09d613742158b570c7a0c7439487af0e0e1d341ee83d9089e21f40f7826b125619445b5487d87ee1a7c34e820f0b9a2d8c30585af14ed1fce497826b13111fbe34e869b05161bcc32847eb9bce2b023f3c40f13b11f862d685a9134d02c600d869f0d3617fc2fe80b110111d0e34f869d09ca13740f58eab08f214445c98b6d162a2e345c286f184de116c5028dd5140d144600d8e30876f113c1358df881fb006c31b8b4f16ae2c3c5ad869f0d3a139426e82f705de0a345b5847904de116c1b58109140a281c2858dd513ce2d8c18385910b89035e00d84f8814b2ef42888b72808f090c2ff403180361a8434f852c803b1a7434d85a1121d006e00d850509fa007200dc9f30035007606b804700fe2b9a00dc0a5008e00c402084ef09ba0c0417783b3038a065400d89ff152625cc755401b806201041778301038a065426e84ef0766011c27b801d01fa020c4b9828b076e006c07083f5015a000a1dbc4fb006201041778301038a035c0b0869d0d3620145b38ba517a2259c4b281430a7618b40a8c6f106ca1c5c3a1401b85de029417e84fb049200c40208301038a258c350869f0d36006c3f987f10ba6271a00dc0310082006c00140fd85de029417e801d09f609240188041060207140ca84dd09de0ecc7558b5116ce0edc1118dbe803b00c402082ef060207140ca819109ba13bc1d980a501ae011c27b86a10d3e1a7434d830305fa06140c381511b32069409980750b8e1f84755808312e6000c00e81b712ce25944b0895101f9)) (q (ReplayFast.packedGroup 6 0xfac06d8047014a049c07e43eb81b6011c27784dd05ee0bbc1d683eb037e003c0ca8061051a152606f800287d7139426e847509de0eb406d8047014a1a8434f82f705de2d6c5b58b5716a6115c46a83951492292c146850d00f61eb448240478036011a06dc69d0d3623b406d83eb0b3e237a1f5c0db0fc623b42a480a509de137417b82ef07d62daa06dc8ed0f2e0db422787e101b62ee45d48aff06e30e7459e40db91da1e5c3f0854910fa259427584dd0856006c350869f01b60e7457e8b05081e24742b68a711cba0dc206dc8ed0fc61e5c1b4836d0fc2152443e896509ba13ac21584ef12a2004c06b85930c9606540c9863312de052406d8355117a000a4b7cbcb00262ebc5bd801b09d6139417e815d1cb6101410883f9133125461b4836d00360c0c27784eb0602088c4a8835500260dfc27c800300ea192c04d80270292065243ec549014a21f45b547e18f2e1f8c2a480a50fc2258c43ec8ed0f2e0db422784eb09ba10ac052801b0d421a7c34d8b5b16ce18f45ab83dd0ea21e0c3b784f90b262d8c30584f514e2159c53c47e192262daa3cbc4eb09ba10ac3f1801b0d3a13bc17e8391076621f40df800f11ba056c0ca8191045a09ac48980d70b26396c4b78b7317722b945d48bb703e21c1c38587af0eb21e5c3a985dd0fc20f624b7c8ed0fc613ac26e842b09de0ecc1c8887d122606fc0ca80d70c960dac00d88dd045a09ac0c8800f02b626344b78b7b1bb214d4711496f881e25ba4c6ce0716e125be001822d0d42029c02c80331d7a008c5688a251bb2159c2ba896e90fb1f8c0528b5b10fa2d3a3f1c01b0fce02942a4801d16d613bc26e87e307662596583839d13191f8e00d81bf11ba06540ff87e291db1524052801b09de13741d687eb11da258c4ad889f1335254611186a10d3e036c4b28149127e25442e88a8a93372f445de8ba70a7a37041b28361089e0dbc4cd8a3d00fe0fd24cdc6a10d3e165474d8bcd178e182c2c18a5091db02942a487eb09de13741d6869d0d3613ac215896712b62634476828b0ca20654227892904462e9429e8dca9253054c55e48ed8a9202943f5896712b623b45d78ba5165614f4481c4591b9523b62a484ef09ba0eb405287eb11da259c4ad898d0d361a7427284770ca209ac275842b044608b4481840f16e22e5c29e8dd892071a8434f869d148624fc52081490316240c494855f13c5263627584dd08561a8434f8bd1177a23f41118a43127e290428681491205259e27784dd075a258a4a4c4ef09ba0eb45d38ea712cd23b605285490fd623b42a4801d17a202943f584ef09ba0eb4275842b1292256c47e893f12ce088c0a4828713dd259e26e84e508ee13ac2158ba7176623f45888b2c929313ac26e842b09de0eb40df8e53174e23f4753893e913f167c27c47eb89de13741d6869d0d3613ac17e82ef16ce2d4c5b5853d072a007412482230856167c326844f1b95088e111869f0d3628822a4c4ef09ba0bdc17786290a921fac4a4896707d7227c1468195037e0ecc1b683eb003613bc2758003001213e41aa83e306190fae00d83eb09f1259e426854892cb1a7c34d806514b2142c50f4949814a2d6c5b3867d1ba201923f5c62909ba1fac27783ad0a9202944a4896312b6230c4e289de92c7006c0df800f11ba018405387e28fd702942a484ef09ba0eb44a489630c520bdc17787eb05191ed632087b50e81258e052854909de13741d688ed129125760d6819292b727fc1ca8af892931a7c34d8b5b16ce2d4c33e839514b2182c4bf8b6287d30fa44ef49318026389a44fc4ef09ba25cc48983b28fd7020c4ef4549913e18a427784e509ba1fac2a48013126206540df83b3085b10b41b64931913e1524009862905ee0bbc477491d8d360194523839d1451244e00d81bf001e23740ad890d93ca000a2a4c4eb09ba10ac052830105fa2d6c5b3863d0cfa15244898d9903091fae44f84eb09ba10ac31480a50d3e1a6c27784e506020bf417b82ef075a11d447c891d15ca2354146807b0fd619f42078065172e160c1ca8bab14b23664286890d1bce0622497cdbd06c9247627784dd075a18a417b82ef147e26dc4ff8395051a2be447dc1bf145523e627284dd0c5211d4275842b0c7a2d4c1ca8a3e913f235c44f48dd837e003c0af48d780263b6a45ac4e509ba18a423a869b147e26dc1ca8287174a280433e8a6e913f13ac26e842b014a0c0417e8b5b16ce18f433e889f1226182c0c28dcd16c5227e314869f0d3a1a6c27284dd14ee29e4317862d13fa29ac447c28708f10c9e3c386a10d3e13bc26e83ad174e271c75383268eff1fbc0f5463783d62b32052c01b09ca137405288d70c6e22d427c85990efe223c1b6847900f636dc09e80a50036235c31b84dd09ca22d427c85990efe2ef4447836d08f201ec5c984ef09d60c0417781c5160e06dc1ce8df712a1223e00d84f90b322e4c27784dd06020bf417b82ef07220ecc44f8195036a223c3d7876b14d9227e00688dc8eff029400d88b509f2164446b889f170e2e3429d84f50ed61db43b787af0f321e0c3bf877b0e1223e41b4836f1c122e2447d86590a9923e61c888c1032a06d42be8dad11f523065b6826b1181227e052801b116a13e42cc813d0c6e139426e830105de227c0ca81c511f20db4487c12708f123e60ca81b50722) (ReplayFast.packedGroup 6 0x14c0188923166900c60298b930a76018c5a884f50ed61ebc374804715ee06dc0a181610061011e02980a5008e2d4406d80630fea10b40c18391036a049c3a140db814a011c0298b93170a13bc27284dd075a2e0423a845717262db429d80630fea2e3427a876d0ede1e643c187b10e12230446181f902122c542b6826f0c81029627784e509ba029406d80e307661f8a071c01b07d5036e052805317262e3c33e8b850d3613bc27284dd075a2e0423a80db08ae2bdc52781bf1115029602984ef09ca137418082ef0eae029407183b3038a1ab2071c0531b721d5a052c05316a22e4c5c7867d09d613742158b850a761a6c27784e5075a2e0423a845714de293c2ea8571014a058470240a58062018a029c4ef09ca137402980a501c60ecc3f18053014a018c00d8247002605740bb8ac500361a7c03186a100a61a6c05282470a560ce4302840701c614ec4ad854281c7018c491804709de137418082f705de06fc007843503220a341f483ad1c1206cc1bf800301c60daa1f4c00f0a921eb2052c063095e2dac0528b07073a1d02052c4af16d6014c02380a500c610b41f48182895f014c0238063014a1fd427784e509ba0c0417e82ef095e0ecc0e2836906da06540c88633089e11e413580e10062058472d853b0a220e742b88e4315e1144634f88ff16ae2bc45a78b631b5223d46ea87f0895f003455e8053008e0294216839100c61fd434f869d09ca137417b82ef08f20a340ca81b50a222d5c5a78b630de22c3a216c00d09ca13742164183801a0bdc17788ef0329029603180a503062dac583895b0e81060e1778301014a071427284dd08ea13bc1d68053008e018c00d86a10d3e1a6c17e82f7032a256c135828d00f61fd40c8852b0a5a0ce46f381831b320694257838f061e0fdc18c87290f5e1c1c3a687730c0a101c1ec8b570e822bf23b9c22d03e1029627784dd075a014c023806305ee0bbc0528b6b174e3a9c28881b5032a28ac14640a580a6011c17b82ef11aa049c146405389de139426e8053076602943b987e10fc70db451384788fc3137427783b309d610ac4ad87e117a223f44a48223125224fa3f0c95b09ca137423a84ef07660bdc1778a3b11851dce46b80a580a6018c0528a6712160e7431e8741836e1442052c05305de0c040e284dd09de0ecc27280a50d5b0db44478194814b014c1778301038a137427783b309d610ac05288fd12b624fa029c01b00a60fae00788dd086a244c0ff800280a713ac26e842b0d420bf41778db90492014c5b58b7d17a223f411887871696273a029c2ef05fa36e412484eb09ba10ac029806309ca0bdc0068a6508f20a340ca89b70c7a0db41f4c1b500360e447184053803613bc26e82f705de0eb402988dd086a08fc47d828c80a7139426e847509de0eb417e82ef00a609241f4832796d62df45e88231064d0fa617782fd049223e41f48395174a26fc5b743e989d6137421588c3151e3aaa029c4e509ba11d427783ad09d610ac05288fd174e2524753828700a624fa052c4e509ba11d427783ad09d610ac47c88b50a76029427a40fd974a103c5cb40a58ed61ebc37480a503f2230c5008571072a051c2ea8ba4814b1db43cc87b10ee21d643a0853b04d60a1c50086410cfa366c5d2406380361a7c34e869b00c61ab407e801d0b3e2db4326864f08da09ac5c0853d014a29542ff40a580c61ab407e869b0d3a167c326846d003a2db427784dd075a02945a88b8f12c62bdc1f488ec81fb018c5c9853b0d5a02945a8801b0d3e1a6c27784dd07d60ecc57b87730482166c5b685ff045a03f44b9880c81fb14ec07e8b8087d71ab4052806316a21dcc12083ea8ee7018c3f046ad814a018c5a8801b0d3e1a6c35687730b32091c2ff47738d5a018c3b98af709ba13bc1d98b850fc62db45c380a516a213ac5c7842b11da0db44a8844f08e62c542b484f50ee21dbc3ac87830db21d4c38483db0ae609ac37088de8ae707bc04980d48ad315cc2b4806491db1a7434d8b8113fe14f411184f5045a1dc46ec875904d61d0432888bd889e0d92356c0630ee62bdc26e84ef07662e1400d869f0d362e4c29d84f50ee21d643a087530d5a22f41b6844f07ba0f6c20385fd0b22237e1fc8b8c917b14ec5c089ff08ae0d92356c06317261dcc57b84dd09de0ecc5c786ad0cfa036c43ec37d06d11dce052806316a2006c46e822d0fc62db421a826b03e21c3438b877309ea14d46d68b888fc7018c0528b51003a09043f0cdad0d59036e5c98b850d36139426e8b8108ea27fc22b8a4e80c7006c34f869b01b6018c2cd8d9c8f5b06fc007806087d70bdc177800f086a3a7414640fd93fe37646e0892b06c9018e06d80a500361a7c34e869b008e03f42cc80630c9a17fc2fe826b089e08b42038247169e37e45ab40fd81fa0fac20384dd09de0ecc3d68bb3160e0e74428831d089e1ca43d7876b09ea14f41b68ba68f5b137427783b30a761eb41b6844f09ea1dac3b887af0eb21ca43a9831d073a0f7457e47ad8a76256c6d944af8d3a2dc45bc8b6f16ee115c32c8a4c87d7036c25783ea8f2f115c42844af8d3e1a6c123860087d7137427780fd0766036c02380a506020bbc5b58b4f16ae0714578853b073a065413583eb080e2144227845706da2d4a1f5c69f0d3612ba07ec0db003603f412388dc81fb))) (q (q (ReplayFast.packedGroup 6 0x1fde3fb8138929313fc4a44951881e0c6a4a4c16f02b5251e1308186927f36ac27a86a7135a0d841ec8391080e0cc2494c21b041124760bf8913843a04e2485c3cd0d1524160c083490a5d23fe30485c491fb021410642d38ca6193c16986ac91f7195432682a70c7923e60bb802c91eb0ab431e48ef84be188a476c0850415236e1cb88da91bf195c33d864c91af0ffc18648d587fa0c3a1c5c3fd0715230e134862288cf0dbc187446188c2119c27948c1868a0c2a45dc36f0e3522d6329863d05ce18da447c7790ed1222e1ff830e909b167c1fa480589fe2012406c397123d20160ba823902b91fde10781ec8fe30f2c2c547ef878a162a3f5c3650fc71d3c1ed45df8cf6177a3f0c5830a2d03de073812d01ee13ca3ddc6230a651d7622c875c8f631d3c1b247af86a60c323d5c3f707b51e5600b87948f470fdc3cfc34706191e661a083328f2f13f41a28332839b07346cf479589fa1e5218bc395062d1b9637282e48f2b0d1419a4763839a1d8c18683f70ee51e4e186830b08761264279478d86720fdc186478386721db63b6830c8f030f6c3bdc36f07ee0c3a3bbc22d02c205723bac60b0b651dce3a884f48ee30c2c18783390edf0fdc18d873d8e7a0f623b6c3f707b10a1622c8dc484fb09f4142476b843a05ac09c4767842207b23b2c3cd00ed0a1614283048947190c27c42b389460acc07f438b87160c3a3b1c33906351d8622c8333066a0e44203875d86ca1d3c3a0475b856218f237ec3f904221bf23acc36f07ee0c223abc60b1bba21242ee472984d61ca23a9c08104151d464d683d88e8f36f41b04745867228723a1c347001600a23a0c45907b91cde00a8abc8e6b0e5c18e47338f161ba2394c5df07ba19ec22786548e4b14f46dd47238d2a3ab2306c6950c191a0e34f8e968c271a7c73046118d2e184a092c6970c2103d609280f48ccf1a4c341460f8d2e183a094c6950ccd01ae094806a8b0b1a642c246698d2a19a2336c6950cd9199634a86648cd71a5433547178eca1cda372c7650dc91c3638b870c8e431e343a3471f8f461cca38ec7bb0e891c663c187948daf1e0c36b46c98f061b22384c7990ef51bd63d787768de71eac3c946f18f561dd227ac77109e913563b384d48dd31d8426a46d98eba1352369c75b09a90b9639082e482471c7c172410b8246042a086c123021901a60948068821f048c08746ad8d361e7a347c69d0da51a3634f8e628d1704c43fb467982621cd2033c12900cd19de34c89ca8ceb0054750467384c23a52320c2611cb501e6098807880e704c40394077826201da03ac13100e903e609680f88b1b1a842c6458b8d42162a2c4c6a10b11161e3508586819304bc064463d8d3a19e2313c69f0c4d18de34d868e8c4b1a7c31246238d3e188a310c69f0c41047e095811e8c0b1a6c34645d58d361a2a2b9c69d0ced15a634e86748a931a7433945118036285a257c2af0ec510b60b282e50e3a10463d186f487d7195c32943e985ca13547358722864f11641b2431586720c62181c71905c9095617287250e45088e036803a80c7103c3cb404789ea368c3c04031808e00c4031842304a9011e018801b113e011a058c53d0a6a2e72023c0b1008d07e629e8360816324c401840a58a7628c2023c0310036011c3f38756808f00c427784dd06020bdc17780b1008e02941d981c512e6265a0fac1b5032903f6112813a816313bc26e83ad014a011c53389ff0162018c29d82ef05fa092451e80fc8307165427c40fd8036088c5b388051c6102c617782fd04920c9a052ca370061011e42680318062011c029c5990161011e018801d00c60c0c27784eb09ba0bbc2158047014a2e145b6818301fa0ecc1b4836d06fa113c2398b89162a047c29a84f50ee21dbc3ac87830db21d4c38483db002615cc13583e91176014a07ec0fd030700c402380a5171e00745b684eb09ba10ac27783ad12ce23b457b40a589de1374052818307660db422781f5073a15a457e89bd160907d6052803109ba13bc0c183b306da113c031804706d20df400e84eb085607e4116831507d209ac6ec853503ea0faa1f4c01b0d421a7c1f4819487d7006c350869f127e0fa60a4852c862b2dec59e8b7083f3060c26e82ef0606029401884ef07660db4239811f008e13ac21580630036004c029817702b9060e05280fd8062018c023801b037e10d40c880fd0c9613e207ec92306020bdc1b580e386fa0dfc0d940a580c6011c49184eb09ba10ac018801b0d421a7c27784e5075a259c4ad80a508ee0a2c0ca852d0292088c5a440a5808e00c400e896712b613bc26e83ad00c613ac215801b0d421a7c34e869b06060bbc328826b0516047c29688bb0026014c1168149127e03f429e80a501b737645b840a5881e25c2029c30309d60bf406480ba808f13ac26e842b0062007427782fd05de09240238b6d171e2d4411881eb0f0e1fbc1d682231c1e15b42e889e8808f00c400e82ef05fa092427584dd085613bc023805307660db43798b6715e20e741114053808e00c400e82ef05fa092427584dd0856018c54781eb16ce18f45ab8053089e0f743a887830ede288c2b484f480a7006c350869f06da0e442958339062a1ca43d7876b128e2cbc6cc8b5e808f00c400e82ef05fa092427584dd085618a418087eb0c6e0a2c208403180c6) (ReplayFast.packedGroup 6 0x18c435589199b322d32355c6ab122f167c06b48f782c2259a14cc8f7053118c608680310c6222340014299853224ac48c46b1821a1a8434e8a7a8c630434350869d14f6382431489c5000200c4284810d12ba3abc49980e90c621ac247bc6a10d3e1a7448b892b0c5a2834508850d11ed245e34e8109120e143448b862f11e1241e34f869d150618bc50246318c62382433e8ba516561174084856d1b951ac604f86b1120d24ce000803100361f6402b80a9066d1ac634d80e9049a1ac45934915808e0292483c69f0d362a144958a128e7b1cf418e48e18b3e241a44dc33707ce0db2446c30105de004400b81c48d670434350869d14f61aca3a8c1b702851c960058334821b043406b46a9835a0642011c02300ed17d64e886d88bb7287c350869f0d362a322d6ce39028d15d622b83dc8ae3115c4dd456b8bb6114e3cd8dea821b00c40e4869d0d4215741be801b021a005c0ad89f30abe13bc26e830105fa069c0c4834706660cd41d880ab1b6907ee6f281ec821b1a74350855d06fa04342d081fa821b1a74350855d06fa04342cc81fb83f614f429d8ba683f71a74350855d071a0df42b58ad4821b1a74350855d006207241be810d03f615c41b7869f05fa0bbc12484530ade15d42d685f516de2d4c5cd82310c16276a2fac0310d3a1a842ae836f03f604341be81c908a615c42ba88ea8ad71a74350855d03f615c42bb445385fa0bbc124857100ca27dc3c3856b002a114c2d6c8eb1749114e00d860b09ea37ac6ee8dc70f361bd42ec8407066a0ce428c813f06c22d4a086c031039200c422985970b5a1aa42c885950b2607ec350869d0abe15741be838d021a005404f410d89ca137423a8541146604342b786a106020bf4514867d16ce2e9409f8457122a069c0c2410d8ade0b0c350869d09de13744ee89c713a60ec425484850c5a01043328ba70f6e11644358b2d021a044444d45ad8062072400d8031002e056c4f986a10d3a157c2ae869f0b59114e0fd85710d3a1a842ae836f06fa28b45d041fb8d421a742af855d0062006c34f869b03f6005c4f9815b071a114c00f8983013e1c94763445388a61a74350855d0062072400d81fb002e056c4f9855f0d3e3b1c2d6c5ad068e0c1c4ac85cc8b5b006c404833488a7006c01881fb002e056c4f986a10d3a157c2ae869f0b4e114c2ce85f50c820cd41838751130224dc2d6896a8ea3223447044538b4e1a74350855d06fa00c400d81fb13e6005c229823f0ea1238651a89688ea3006c27784e509ba169451d867500fe0cd41d88307024e39ea229c5a70d3a1a842ae803106fa006c0fd89f3045a005c0ad855f0b3e16843208751174a2dec29e875f1bb209ac229475183921a8434f869d11c225f44c089370ace174430585ad09ea1d445d448e183920dbc34f888d11c2182c2d58b9b175224cc29e8307127d238634f888d00361a844bd89690ace0c1c6f583350f36101c2ee488d8b5216bc49a47258b4e16ac49c81f70c8107ee34e86a10aba00c4392893b03f603bc018869b09ca13741be81c908ea25e475981c90d3e1a6c4c1806506020bf444641fb8d3e1a6c392898300ca00c418082fd03f607244468bb883f724ec34f869b0e4a260c032869d0d421574018830105fa0df40e481fb13ee2236286850b11c225c44ab41fb8d36139426e85970b4611d44bc81fb139a2eb20fdc69f0d36260c00f85ab0c1624e45de81fb11191c96392893b8d3a1a842ae803103920df42cc859306de24ec49e8b62927724f45b38b5b12762d4a49ec1eb0ebf0a2c0ca47258d3a1a842ae836f00621d7c2ce85970e4a2f445e6837d03922e9c5de893b8a7a182c50f88ea8e4b1d7c2ce85a314661a74350855d09ca137429d867d06fa2e9423a845709ea371c392475f8062006c17e82ef0ebe1aa451d824901de005419b833512761a74350855d09de139426e82f705de0df41d88475024e0a34500894b0c5e25da49dc34715891d7e01886a10d3e1a743af84070852108451f8943128225142b68975127a0c7c0e48a3d12751d7e018801500361a7c34d875f0c020cd41a38ac0947f1a74350855d0062139426e8407085210845198a290cfa25d41be8ba508ea115c4bb4a2996d62f441188b7c92eb28cc34e86a10aba139426e862d06fa11d41ee8975135a28a251ec50b177928ee2fa84210b4928d62d5893294672ebc33e8bb294630a1c0ca4a2d8a7a23aa515cbbd0cfa2ee2514c56709e9289e2148600944b18bc6ea482f872a14f44174a239c760d8250cc16d143128863168dca943f15c4350869f0d3625ec2b6898294370e0c1b44a198012056a50bc00500551b865db86e11779282612f862493ff124423d49fd83b6162a4f9c01702bd27be16a811e804b009413380c8865f110c21d832e93d3160c447855093cb182c28a49e3867214ba4ecc06100b6275e0ec8078939f0e541b049cb8cd227264e88e7e920b06041a48905026e0ccc0f087ee937f08c40a249bd88e2020c426492d832e24b24dbc135135f0bcc17c8224934f0aa40ea8304933705b409b48f58caa193c24a88f493332b6456b8304932f2c6c58c8304828308c40a0498d846207b24b8c347030d25be0f0858a92cf083c09c49659bd6375c6ee8da10fef08c40a281610fed258e6d584f50d4e1cbc46d495b830204e23b1c40f0ec5)) (q (ReplayFast.packedGroup 6 0xcb643488b9019a27aa0ffc815110a0344441414b87be11da084c06d005102c603280b100610376145819281631c6c5624053821a006c0328bc700a6227c5d54053821a2d040868065178e00740868065178e006c0298e5d177d014e0868065178e00c42e8801b0162101c19b814b0ba2006c0188407066e04340298065178e13bc26e82fd05de2d7c12481eb151e0ec2058c10d16ee014c05889850df902c608680531786174400d8923176a0374305810901623772084c6f5109214643bb85dc80a701940868053178d019601881c900ca01fc3b640db8b060cb2032c065175203bc22b853f06ba2ea2032c03100ca1cdc500406589ca18a426e847501de14fc2e8810d0d421a743f98bab0b06000c032810914fe28cc1358659175a144411681ff01b51fce077853f06bb00c42e880ef003637ac6d58e1b1c2a1a9c1ee8407066e0e443bd835c8f0f0e5451145d1802a00c2077c03101de043400d84ef09ca137400b8aaf068e1c6c19a8333071e0ec40368811000503be01880ef002217440da810d173a006c350869f0f0e14ac1998b9b0722011e29a80468f0f00c41a38aae8ba300c40e48b53021a2e7429a8b9b0ba22e94446822d04862dbc56581948ba304345ce858300ca19f449e8ba6808f011c73e40ef96a6006c34f869d0d360bf4177880916de03bc5d384f903d6246c2c9859f05161d7c5d2824917422e5c32881b50462113c0a387870dde1bb44d68dd707ba0f6c0f685d11bdd03be4048b6f00622d4c17e82ef0fe603bc5d28249046221e23f9c03115f2202400a8b6f16a6006c27784dd05fa0bbc1d881b7066e1fcc21482488fe7139431484dd08ea22345d282310fe5223634f869b144d21e63c3803101de19f45d2480980fa1db64e180308e8b281c06688748def020407646db847e02ca058c10d0161197e5b982411455176600b815c88a7114c2ec45af83260dac135844f0c7d15d61c88e7c8a8719f44aa436188de0daa14cc62d116505062078772821717442a140dd8062050400d867501ba042c19c8391021a2f1c5d38539143a23aa128c0170669050606e810b176604345e38ba70a720ce46f58e150036005419a84070ed9042e12881410a6a245c085833909de1374488829907620044350869f0b06006c27284dd1b56377458f86f51cfa14540da81610ebe056c0f58477161e2d5c22c8a7c84a3050429a810b0672006c27784dd0b06244414c83b100220cd420384f90b3236ac6ee8ba5163e1bd44248e7d0a2a17740da8161027e056c5a941418672006c0a080170666052e086801b09de137400e85db076210d45bb815f016209ac52a414182160ce4086801b0d3e1a7434d82fd05de2d7c0f584f9003a246c14585930b3e1d7c5bb8bc3130a09243288193177e2eac0da8e2b13c2239422781410c821bbc4c589ad0b5e0f6a085c0dd04a214d432f810b089e142c032857501ba14d432f80310a120ce418082fd174e13d46e386db0296061c1c888bb06c11b6e19c801b158a002c19a802d013b0274001457580361a7434d84f90ca200742c9859904d60a2c2ba81eb16cd0946086801b04a1197e01883390036005c19983350bb620240af465d8b9e199a2edc4ef09ba06fc1d843d780120f5a2bac60b0ba637645bc43d782da00b2085c0dd021a006c0858251978e13e408685930b322efc3058bc28217142c19c8535021622320a5c01b06020bf40a5410b8a6a0ce450e8dc50215052e199800b0ded042e06e8ba70a160ce418683f702162e844bf8deb02962e5a085c3f700361a7c34d85a70c1616ac5d285990bfe17f4203810b172e38641eb410b8d421a7434d82fd05ee0f7c32889a903e6089206ec3390c5215d403285db0a6e223c317862d0cba197c32c874501ba0c3436d810b1bd638541fb897f04a2101c1eb8dc5172d0946032801b0d421a7c34d8a690ba209441ed89c08db718a427284dd08ea25fc085cdc51741037603286a10d3e139426e8a7d141611ec06e80e1019621e446982c5096203d436d886b0215223e2ed85370aea0ce4446c7690ef228742a646ab94fe24ac50645db8aea0434350869d173a176c3558a7f08ae2eac196888d17851aae34e869f0d4215d42ed8a8900ca18a408684e509ba11d44478bc30c1617445df8a730b2a1aac2e2488f89ca137423a833900361a7c34d859b0bfa1aac18645db821a2e7429f857500ca006c34f869b0c5a00c42ed867d178603bc5d589b31bd61c3470a86b116ee167470e85fc8d6318b4317810d0d3e1a7451281ef177e083c2c885c68bb700c408680650c521a8434f84e509ba29f423a80ef111d15d635883390a16160c018853f021a006c27784dd05320ec40088335080e37746f588491c2a17645e180ef0aea2eaa2ecc67d0bb10a6600d82990bb5244600d83910532287a447c67d1785223607780308aa7223c2a946b38de61da2358c10d0b062e72318cdeb1c2a1eac18642bb80160aea14cc88d066504360868199839200c2086c10d1b322cfa0a5ce1507b504363588e090c6224443598d990a12043414c8b4c821b36640188e09021a006c27784dd06020bf40c28189037e052c1a38198922300c407784e509ba11d4488847692330e444fa46ab89ca13741ef84748c6318c435586b3021a00c444684e507a6382426e8abd08ed18c631889188d57) (q (ReplayFast.packedGroup 6 0x1361b286bb0099184e0ee82a3006117460ab8575858e0652279c00f09e5145e098812f0012145a2b3c12b025e1b6a28bc16d004d1446098812b09e706fc02c42278a02089a277c5a307e113ae2af8561055a127c2b444e5878a076c2c644dd8a0a0cca268c563095f157c233c3cb0b19118621d844d89760192220c21b040d10fe1578e8c87c301e41aec1d903210c1647785e50bde13e2180c43f0c490bf626584cf09a218bc15c89ca85ef01fc211859b07e10bbe134861283371bfc0cd427d832a064415181df03650906158855b0ae508a622684410c01089e00a8429066d02ee40188e3011620c205bc0b7000202ea101c46d06d508061c6830a83d7064416481928393124c24c83f2833300f401c81df00ed006e00d89a6821b006c3c940f7803603da06dc01b08c1036600d827c81af006c39c40b180360f82055c01b1471019600d84f28063006c182401f84520bc4113401d8342064200dc01d003e23840188065016200c400e801f0efe23840328b57002e04345d58535003613e42c98bad0b322ebc055860b1bba1bd450789e50a26058419c815b12220362032c01f003613e42c9859901ae2f2c1fc801b003a007c27c80d70b321dfc5b3810d178600c40cc8bb90b0614d427a89ad1b561c246ee86f5002e1dcc1ed8407089e0cd41b5833906de01945a440d7803e006c27c8593006218a408680d7177e036c3258193032a065c0da81eb03921b820f5c535003a27a46ee836f141e15d41b440db803e006c00e84f90b2604345df853506da0dac1c8836f03322edc4f48ddd032e283c0c880d9836a39f206bc8090062035c06c81c916e5036606b83f91012007400f810d16ee006c27c859311c21a8434f84eb09ca160c305840514c1035e1fc869d003e1a6c06b826b0ca2113c00e877f021a0f6c3a58e150de6384c5af82110eea2ed44918b4081af007c00d801d09f2164c40488e10d421a6c27584e505fa0bdc2028225042207bc1fc8dd7134626742b38dea81570434712401f803a035c18082ef003e00c406c81c509ca02ac2d184dd146211e40ca820306da39bc27585971c210366055801d00620ea400886b906d902ae00e803101ae006c27284dd01560ea4008836d1136243a055c01f00620c0417b82ef038a065439b828c814706dc4c4401f8062035c00d8017003e06540af815b04022432011c37f06d5007e01880170006035c17b82ef003e080c06c401f81b60f4c27284dd13aa02ac06d801d0326007c0df87d90046043434e830105ee0dac0f586331d76090407481b31246028c22d809f8e8a233a00fc07d01b60f4c27284dd13aa0bdc17780d901ae00741b580ab01b6007c1e985a5037e00c400b8023021a1a8418082f7032618cc75d82410366027c491862f0c5a280c2c18adc8483391400e401f81b602ac06b82410b22007c011865907a614ec27584e505fa0bdc112840508ce2d1200fc0d70b22090406d801f00f60d72233c467124604ec5db819713d10d765bc83d300461a7427284dd05ee0bbc1468b2708f2116c1378a0683d71a8434e86aa803f007c06b85910482036c1e980ab0d421a7427584e505fa0bdc112840503d60fe45318b330b06248c32f41eb842213ac27283d3080a1a741fc89a081b706fc3ec80ab0062035c06d82410b22166c5d6807b004619645b8801d0d3a139426e830105fa0bdc177828d132e11e40c9826f06d6377c45884af01df033c43140db81ae008c34e82fd05ee0bbc06d8baf0b2a168c041822517962dec1468b2b0cb20844137899481b7008c06d807f016307245d440ab837e00c400b810d00061f64055807f175502ae03e82f705de03640868b77032602c407783db0eaa1c3403d83d30046043434e84e509ba2c8c23c80ab04de241c503867d0d622f0a077c10d16ee0f4c06b80230d3a139426e807b164611e4055826f120e281c33e85a9178616445df40b180460074086844f08b60dac5918ebb01d102ae011810d164609bc0868b2300461a6c27284dd175611e44dc40a9929a253c316894a81270e4418c40658a2e24b42a8405382c204e2011c199177a00c400e802306de0da41d48b07072204345e38535003613e44d98dab0e1a2c7c73e81b5036e06545b5826b002e057c116820103e22df2011c031004607245de402380620054713810d178e0074018853500362ecc6d584f513d22c7c4d68197032206d473e839106da0cdc2278e1c803b03bc2e8803100ca014c29c801d00460dbc39b8003165a01fc1428bb2804702c400ec76d003a043427784e5071e006c275807f09f2164c288401d80621744077801b0d3a1a6c27784e509ba0c0417b801d00fe01ec03e847703d63a3427c86510b2609ac1ae8333066e02ac054877701261eb40af815d0316008c01b477781de014c29c877686bb01f403f807b01de014c29c835d0eef2dc45bc8e0b0bbb0fe470d435d89ca01fc03d84dd08ee03bc0298539012629541ae409389d61394202869d16ae2d8c587845907f2375452f401d803613e42c98917003a03bc02985390d3a1a6c27584e509ba0bf417b807b08ee3a3420282250ca209ac04985dd16e2376c5d645dd85fa0bdc11280ef0d3e11647058b2707f208444cf40938d3e297443980931355176e25882c51d1114666ee86f50fc11446202830e86bb174400d85db02bd) (ReplayFast.packedGroup 6 0x4ac41381210cc2135408280668cc310e426f82ed0cc228364a289fb8b9e18da218c12d025602a426f84f105fe0bb45e284310baa093450685090b1e27ea506c12b025a209c258869502621f4c0908a0b10e2074c1df825507d21ea43308610941713c417f858a88631a5409681310fa6048427885cf0862142409287a904aa28060e581d3107225bc43844318b9e02a45e28695025a04c43e9812b024213c417f858f177621c40e9850b0a8a0954433832d0f5210c4183886e93e3195c09680a909e20bfc4008651178a27c42c78bbb13f7160c43849f78b8221ba4f8c0a913132b0c098812f000e26242948026931304c409780289003137c1768637025604bc2f585e9016d02a626f82ed0c52181405447fb826204ac3ea81d311591f1e095812d115e033c43040ef825604b407746e5825604b409787fb019e1ffa315c873019a23322d6c0cd091e233a216c12b025a04bc40080cd0ff908ce27882ff0a4a163a054c4e705ea18a42b9812b025a09344f989ed10ba281c24788ab09620b14097880b02621f9434984df024213c417f858b140615bc1df856d015227c411983ad0762010421686d3021f21ac087442d885e10dc4fd831f13cd08ce27382f50c5215cc4f989ed09e20bfc2c58a030ada04c43f281d30ade19f409588ab025a2174503848f053e18ac25882c5025e202c349812105da16b42d386e5038a04f421688f1029226d412583030f8e08ca216c1d304a6095421687c30b0619b2372c1310fca13c417f858b1406074c096885d053e04bc405812b1156048402081bf0dca26d44c48583136638e40a38b590fea2d922d6c4e705ea18a42b989f313da27c409887e509e20bfc2c58a0303a604ac455812d10ba281c14f862b09620b14097880b0d26137c09089f7076601040df86e5136a262432c89b30b5a2d824c4cbc116ba26241218b748dcb092c372810e93ef04ac17f82ed025e0ea40e28a010cb227dc5e04a01825604bc5e489f78852091c05b49f3825604b431d862f013d27b6095812d0c5a03be07788b093d30dfc4b6836b126e02ac18547b5881e22723a3c53d04de117455b867d0f690c5e1ca830d061e0ce41b78747062d279616b81c50a0618da4f0c1d50365125e24b8e8c887f125c21f49dd84c6111c06449db837e056a218c4310b52183a4eac0351005077e13285c10c4d01e60ef807893a710042018064939f0df41b5404d873206dc02649cd866a0f0c19b49cb855208824e3c5990ca927161b583c106d927062c9866f0ca526ee1e2858c937303440f74725868e1c924d5c287032526a6249830d079222ca4d3c21b0b2e172a4d1c1c1037600c24d0c08104160964106465f858e04ec32f813888c30f042cf81c90b3e213423083f2932f0fec18649958a6a1da24c5c87d096a0daa4c2c5930cde260e329864f05ae1ab24c0c2e705062394469497f89fa0d142974315862a0c2a4bec53b09e925ee10d813892f314d44f44977880e02d24bac0b3016e005421545438a76150a4b8c00d00b525ae095812f002601ec12380b292d304c4097802692cf04c409580110752016a050c12b025e01fc05049598cb2154a4abc29f0cd109de2d082770c9d097612e815c84c3098412c815c82971244259814a81ff039424b80fe92ab0d2400583328b7314b4297844904ca16e4311859d0449253e12c8138929b14f44e7494b84ae10e405f89ed00d110f621e842a8583010c160810e928b095c3074943800e02f2057c0850b4602bc10689418596047c20e8940815f168c04282d1015e047c4a0c4b907e924f622d83da92770dfc1854939888610ec19a41b1836206bc018468f855a1a3a49bc3a906d124d618f889b0616126418649338a06397a496c013048a057a495c1df026d01de1e88076924712d41d9491b82ba0b3c12c801a87af00241eb826302710f5e013867907ad15262a4863d09ae125431b8654922f0b64262811e82b3067c0ac474f83161d3a488c193032a068c0cf81bd0061243e0b78265027105660d184ff02de062c0ac82c70272096401841eb834a07aa486c1a70ac1241627e8181001604dc0d3890483d706440c981eb101122e624f88b8920f12dc32485d491cb0b5c166819491c71124222830c8aeb0b3c2ba48e185ae1bfa469c651117719542c9863c917309042b982a70325223e4478368916712cc032843d08760c3244dc0b109760c3421d8064911f0c3c1b5830b088612d424883c300c922361b4836d06660cdc358c4b30d6122161e680788aa3160c2a84883834e158a25fc4bf13dd20260d281c70efe202409d48798cb216d23f5c4570fd521262fa8668906306d40c848118326064409b813b0fc20a8440848098542202240ac28b01d52046164880983ae00c2401c4a101fd1fce24e80fe8fc304ec13081368fb305f409b479382fa04e23bfc1a5038e098409d44dd802e13723bbc3cf0b191db60b6876c8e4f1c9c37887e08edb04dc15481388e9f05bc09b474b802e0cda39cc1a303251c261e083b08557068c72482ab02751bfe26086368dc3099c0594173801205cc0ab46db8a0a27ca012c44b00491aee207875c8d73065415181908d6310f406b46ab87320d92350c3650e9e0f720d5c1ab0d3f09ec0c9469d86f60d0c032469b8a0a005c0ca815b03220b1c32fc25b0c2518ce0ca86130321)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a44508271049a01540ef814d8112224202ac14d0ff604ac4568271037204c43ea82f509ce0bfc176812f0a1214a443f825300d61b042088165027a15bc2b68887114a071402a88d3004e2b0a0a6c4f105fe05320dcc12b02621f5427882ff077e0ef445688a1029b148c2c7410f824a04ac09681031036121c09887d5024213c417f86b509aa1f04380810f115a163c119852310fe22840e787a4821f0494095812d0206206c24381310faa1b9405482f509ce074c08785a70c7a03bc30685451146053445387a5060e22820a6c12b025a022c40d410f825604b440d82f509ce255c458863d0b7a022c4534103821e139c17a8867026204b409280cf0fa2282c42f83bf03a604ac087824d0d26040c25586e5015204840778651090a2f142c18bbb13121f1c12b843907d21ad433187a70c21043e0968125019e13c417f810f0b16217a087c125019e04b4087883d02621f4425586e509be0bd427382ed0c6e181440085cf0b321f1c21c81b9090a218c31e85a7128a1e7443582c0821f040c09284ab019e1b9426f812d05ea139c17f82ed0c6e18142e7859910021f1c21c81b9090a218c31e85a7029a25144f2879d0082043a0dcc1250dca10e412b8131025a033c3e883bf0d3212ac09082f509ce1ad43d3860f0b4e18f4329414d825a0bd427384850902218c42d85bb0c79040e098812d024a033c3e886e502560b741628103057a09344258a0b0bd6217c3e383bf1295049609284f105fe06e4097812510160534502843904ae1f2c096885d02621f9409588ab0242074c1df829701e2019a14bc12f101604c43f2812b115603ce081894a80cf019c1df81d301e60fa2033c1d300cd041e0e98257053e0a5c033c107020a0b943628066852f0a7c24783bf03a610e412b83e909aa040c3808066829b1f2c092812f101604b442e81310fca04ac45580a909da0bec09082f509ce0a5c0a682530496093c47889b5132608cc2f58a03049a0efc25888490c7a188c17787450b9e279c24784370bb52126097880b025a217409588ab0242169c2e085bf13f21d14244843310911f2e09284f105fe1a640dcc58b1405053609287cd052e0534097880b025a217409588ab015213b417d81211cfe1b0c4e884110f9623c404589f90372189c28481668f9704943e68297029a02a43e547cd825622ac09682c5057a09342f589b4852f04b4092885d025622ac17a84e7052e0a7c4c988750e891f2e097880b025a217409887e5025622ac276812105ca39fc4e884cf13ce0bbc0dc85e9811627e2267c6c50f4906e62d385bd0e8a123c334414d82621f940e781d311e208cc5014125815204c40958121025a10b409280cd05261f6c0a684c9099e132c219842f086e10e446388c9116e23340dc8271049a151c2d58255039e074c4408873119516ae276812b04a6093c44088950b820bba2a3c4ed05f604ac3e687c30cce173c31185a70b7a16aa138c4df05da17a431b41b9825604b415a82b9113217ac126414d8256049406681310fb60a4c2168121025a053444081cf04e2093450588cb0d320efc2a382b5113217ac466850d00d61b0420881b88a8f094c0e782e505b71b140354271885a094c098812b019a1f6c0e78293024213c417f869305720b94362806b077e151a0a6c12b024a033409887db085a02a4090812d05ea139c0a6827105b6092c12b824f1132233444a823311960efc2f5824d0d02173c2f888c9095a199c3e586b50b5a21d62df863c8d0304ac09680cd0bd6093409887db077e0a4c27681210d8e23bc2d688cf0ca2169c5e786690f821a0435a45eb89be0bb42f5863684e30494066812b025a09c415a82b91132093443a88bb89be0bb4389487589be0bd427382ed0ae618f431b85f91cb91c4e31b86050c8316643294271824a0334098812b0fb613c417f827103a6151e2c588ca84e30494066814d026204ac3ed8293015213b4090825505ca1f0c36287a5116e151c44a8271119a0bbc2d385bf0b5a16ae33488ce84e30494066812b0a8e225421681310fb604840a6829305ca1b143d288b710e6232c181871304aa1f0c17a84e704e218f42e1808b118d151e0928089085909c60928293019a02a4095812d0b5a233c30686690b56151c2d3889503fe19040f3827090e713c417f85270b1d1e961de806a829b04ac34c8697119608cc4664125885a04b417a84e7024a21d431e814d0cc316fc2de8845011e21ba0a6c4e705ea04b409288750ae618f42c985a70256209c15b81310fa610b427882ff10e6095c21c86610b1e21c40e983bf117627c4148828f1072211427c814d106a143430887a5120201aa0a6c2fb05fe04cc0c2814d032927c609681310fa6074c21c82570d2e169c26f812105da09543d48a0c917704b4092887509ce0bd4433c8bb0ae5198627382f50ae618f42c986550863137c17687f50c6d0496095812d104e0adc09887d3085a13c414a89f110e6095c21c84310cc2142450086570ca210e412b869509be048417682550f520492330c65704ae10e421886510d2a04b409887d309be048427882ff05da163c43881d304aa0b943d486c50cc204964fd81248cc31f0c09682ff09e2163c43886570ca202a4095850b10ce1984094866b0b52122c43783070659198609682ff09e2163c43887a902621f4c1df84390d2a) (ReplayFast.packedGroup 6 0x15b444a85eb049a03cc04f85ad0ca227cc30687c10f6e1f1409184ad119217c42ea86810c1d048e098812b091e019c06687db02421ad41df86670c1e173c2ea40f389da0bd427386c70b7e271c2b440f1826204ac2478067019a1f6c1498121025a39fc17284cf116e03c4079812307d21234244832d060e231a091c48f00ce033409588b7008204ac2478067019a137c09684f105da0e7c45f83b3063e0c8446484ad049a181431b8599020f128c32940f38242019c1498e7f01e204c4095848f019a02243ed40f1826204ac2478067019a1f6c14980550a8204b41dc83bf065a183c2ac819b03fd0226091890100d1019e097880b033a15b421c8697020e03c409887e5025622ac24781210112280c0e983bf01e6019a044c12b1156123c26f812d09e20bfc1768089058a09342c686050a9618da044c12f101606742b68439020e022407881310fca015409084f105fe0c142a2c5090b190c1634b85410e46184450387a90aae09540e58924833b041c04480f102621f94097848f00aa150427682fb02421f340ce8a970c4e14241cd8a030d06148c0178aba833b123c3e68107011203c409887e5025e202c09588ab00aa1504090812d13820a7c1268693033a280c0e9806704aa132c21987c313f219b42de8a06833b04ac096848f00aa270414f862b0499041e097880b04ae093c2b68993020e17042f44107825e202c12b856d04961514276830481130bd427385a7020e281c2b4812f101613b426f82fb05da022c04489f91326101411280850b3e23f442684f90caa17ec31b4107820e15b42d489f90e9204c43f28745124a072c07880550a820c1c0ce89e7099e1c0a083c5a702621f943a289250396041c501869501e204bc405848f09da0bec09086270f9a1a0c29188f113ce094c26782e48e9327ac09887e507721d1449281cb0e911d162d38744820f1a5409887e5025e202c09588ab091e01542a084ed05f6048408383bf0ada189c28482db8cee0b6c3c74745825e202c3a2808913251d1602a82fb05ea069c11540f181e2123a2fac66d077217d21cdc1d3077e0e6a399c12d02621f4c42e848f00aa072c0e988390aae183a332c55513d9176e1df87330ced0dce1dc86d90e3a0dca047c48f0dfe1b9402a89c10b4e1504095812d053e09342ed85bd0b7e216c04788408bb704ac096881b058a12ac09887d109da0bec09780ef13da121433287b70f7e1f143c586670b9e189428486770bb6217a37fc0551382169c247854109da0bec098812b025a04bc06880d30f9e0a7c126863b09520ae437f882d052a04a43db87bf0f8a1e2c33385cf0c4a142433b85db10511bfe095812f025a1fe42de85bf1046023c40b4661825604b4247805513820a7c126842d0cc227ca307c12b025a21c406688ca8bab04ac096848f09be0bb42ea860f049919a6095812d106a0334440462b8b76183e27682fb0c4a04c409785db8a4a148c0178ac30cfa2afa2ddc4f105fe18542c6456d891e15b4502409f891e04ac096809e8adf13b417d82f509ce022c0448225080a26420c7c1a7031d15b6095812d0c551516247812b025a26d444b80cf109514a63b486f30b69123e02a812b025a03a44ae8ac88863140c27c44118ca619442cc86fe85fb14ec48a42dd85da0bfc70642c1826204ac45f87ed0086257a15ec38306d50a7e26f82ed0c090a661ff863c837304c4096803680ab04ac09680e900aa2c2c02a812b025a03a40988e491591059630a852a824b283c2bd410f88ae3712081c53712b102a605486350c5e2342054c29911550156095812f09be0bb408780550c6e17dc2fc80b680ab05942d3810f020604b4092805501a604c409580d10f9e282c41483bf03a61a6409787f90152048417a84e7049a234c15c8573178a20b42c18485052a19a45dd87c10f8613fc27e86b504aa2da45c8842f086e094c12580fa82cb043c27b8103025a049402a80d3026204ac06887cf141620a41df81d30d3204bc3fc80a909da0bec17a84e70c7a05944168653049a121414a8bc50572160c0dc8bbb087213ec311882a821f040c096812500aa034c098812b01a21f3c5058829077e074c34c812f0ff202a417a84e7021e18f44168485052a0594126865105722f142a2881f037210cc21b8823052f0c1c40e41b9825604bc09687f909da048436983e90f8a092c12b8667103220ac2e788ee82cb139c17a863d1175043e081812d024a01540698131025603443e78a0b10520efc0e98699025e1fe405481210b4e043c4168485052a19a43e086b5086610bc21c8823104a20ac2e08271102e093412782fc821f139c17a8e5d0ae5040e092805501a604b409580d109be0bb425384a9104a043c1264055826204ac27882ff02061f5402a83bf0b1622b202ac4f105fe162c09286e500aa1f1c21c8121025604b4081881b090e05940dc824d09520a7a0dcc1250dca01543e3843902ca04ac09681031036121c09887d5024213c417f81b909aa162c14b429f89aa04c43ea82978ff608ce380806a837304940958103094e22a426f82ed021f18dc2fb85f309f101560b2812b0206049409681b900aa043c25384a9115209c412641658256040c09682f509e2139c17f86990d261a54456824d1162163c218863c80ab04ac081812d1036049437280a909da10cc2178437114e)) (q (ReplayFast.packedGroup 6 0x13c417f808b0ff6072c0ff855911460ee408380f30b19022e01f812b025a206c24381310faa010c24786e504ae10e434b80550a820484045824d0952023c45080a9020a041c1dc83bf076a228c45688a50ab2155427281ff01de221c14d866b05862722083c48f007e04ac096824d020a12a440d848700861b9421c869700aa150409082f509ce1ad43e0860d01de15a432a85a10b3e15ba082c2f509ce18a42b489ec815304ac09887d5024214242938104811f0ef4047408b807e04ac096881b090e04c43ea8043091e1b9421c869700aa1504090808b0152142407981058bb622b2079c4df05da147431b8e5f0c0902a609581310faa13c417f80a90b1a22b2054c121013f0efc047c23309a9022e095803f09be0bb425388a90c6e18142f985f7020d022627882ff0b190116292858c808700fc2478043019e04ac06888af025e1ffc022808b114e17040a64045891e00fc02180d1025e04ac06788af09da0bec311862709f613e42f285e3016d010e01f848f00aa150427682fb026204b4054808f013e189c04480f30dca1f440218045077e0ef442f852310a90116098812d0fa220cc0e7810500d1010e098812d0fa220cc0e782530256206c17d84ed0c4e14242a080410086011441e88590252217c33b86fb0f2104a627d84df09e20bfc1768523038a0ecc2148250820b04c409687d11066073c17d84ed0c4e142436086c50e3e1e3c2c2885f0a46215421b833e81e70bec276803f011e189c284848f026204ac096812f01a61f3c3fc881304a6073c07988290a46207408286f902cd0416096813102561f3c1de812f0ff210dc26f84f10d8a1c5c034833d00820c441ce83b3104103ce095812d091e00fc06981310f9e073c02a8541077e0b6a044c48f007e02a417d84ed011e189c28480550a8202241778105026204b437287d110be03cc42a410585f613b401f808f0c4e142424780550a8204c4095812d025e034c3e787f910522074079c3bf0cee10dc3c440a9825604b43e380d31055027e01f84ed05f6023c3114089807e13b417d812d011221840478682811300fc24784ed05f604ac09680d310561bfc341403f891e13b417d8131025a00fc42e87d30112073c0e988350c1e027c2b686830a4a16ec312409f807e022409682e3025e1ff421c80bf007e0224399809f025a04c43e981cb10720154247885d03a6183c2ac886909160b842a086cd13a202a433540f1820a249c05f4089825604b401f8827025e1ff409887d310ba04a40448041008620fc138819b05be0a3c42280f30ada10e405f8055025a00fc0948089008204ac41381310fa6010c41f827110ba066c147884501e615b424782911072155c307824d049e041407882b70a821b2c36887c50f1609b42c2850d0cd1066e095812d091e00fc09480890082209c09887d3008620fc138824d0d26093c082885d056e04bc3fe84ed05f60484125856d03360c0c36187c50d9e199c05f85cf0866188c2de886e84e3137c17f82ed13ca128c302426d825a0bfc17686670ba63a14427424f825a00fc0958827091e04a442e82b7025e1ff409082f509ce18a41368569053e093434986610ada092e21c82570e21067636780be811304a4078812d007e2174247812b104e0adc09787fd02621f4c09082f509ce0674314826d0ad20a7c12686930cc215b412b8088833b04a4078812d007e21740958827056e04c43e9805509da0bec09080690d8a0674125856d0c46066c36389c1108a2a6414782e4849704b4098803f0fa603c4097894b0ff906760968131007e1f4c07880690d8a04bc3fe819d129615b20cec129025a00fc42e812b104e0adc090819b04960b94147884501e617840ce424b825a123c095869315320934321819d8bce13e20cdc12f025a00fc3fe824b049e213c42285eb01e504a6078812d007e2174247812b104e0adc09887d30336131c05488bb049a067403486bd02521f1432e4129815204b401f885d013e0a5434a812b104e0adc09787fd00aa150427682fb02421afc36289d105ca04a412b85a70c4615b20cec12b025a123c0cd803f013e122c196882702621f4c02a84df09e20104022886d06fa0ec20cdc09f033602a631484df05da04ac096848f013e00fc054885c833704b401f885d052a1a54078812b104e0adc09787fd091e01542a084ed05f6048433587b70f821f0c3e282550496095c127884f0ada21142f5824d0962199c35a85cf086627dc31140f1825a00fc42e812b104e0adc09787fd02621f4c24780550a82048417f84d3099a0ee41df83b5065a183c43685590aaa027c41d80f10cd61f0c12a825304ae20d42b68525137503c624784df025604b41768629015318bc033c605049900fe2478067019a02a401f80f1025604b415c824d056a2264091c4df05da181431b85f91cbd00fe098812b091e019c0668055025a1a6434a860f119e15542ab803f152102a6098812b091e019c06687db00aa137c09682ed0396074c0ff860f0aae1c4c098812b091e019c06687db03a6183c02a812d039607fc2ab809f0ca202a44ae8ae881e304ac2478067019a0a4c2168121025a0bd427380f10992132c2178433087210dc46488c70ada22dc13885ab049a09542a3862913e616f42b440f18256123c03380cd085a01542a0812d01e2092c12b824f1132) (ReplayFast.packedGroup 6 0xb6e1bc82da886f002447c4433854a3a32217c647054e15a2216c36d138a11321f0c01304721b840ae43d7801205721dec3950e8d0ee629a84f4876b065c1cfc26b03250d8e22c8362873708fc0684381810a08221b9c28912b90d6e0ea81c486b3124424c836a86930c741c88dfb06d90cfe144810a867b06d40a1432d832e20c218fc46d040611841b6431780160d2419a4305850e1d4a181c429002a0cd2177c28b0ca90b960fa81f085c7115c29f8e1a83eb051c13581f485c318d42da42df83521a7a16dc38100c90b0e23c803e857309bc22d8a56856f1ac41b642b58a7a0c5a14fc53b08a5013629e804c853713dc2dc42978a6a146214ac16d07ad0a4e164880885230d0434e40ef878203ba147c25b129d09c61be898a84db06f42e8425580f20f82129c69b0db5059627d816484a3003c4ed424f8b461a42126c34f132d092e0d38810848301fc6d2423380fa159a0ffc5970881077e14386f6811f004c047408d80fa0232021c2cd0085073e15789d4839711140ef40a1802a02820cec5050e95066e27e895482cf1414128414d810a13ba099c2cd120d04a624f82408247168c47e412180262012085c5a311d9041e0d3813a820b0f1c03a40f3856203c624d857281df0f0c18540d3873a06dc4fa40d180fa0822054c47f09ae11f204fcb1f0dd5023e281824702bd02362ce82430411022e2cb85c8811312542b4406984c60892033c2a70c8a15a202ac37706160f0c1b440438c9212dc302403f89be04ac09682ed091e02241268713025604b42478089049a00fc03380d301a2015402184a7104a01a4251829e80d3137c17685f70c6d0156314829e8087123c01f806701a2034c095812d0086022412682b502462062021c12b025a123c021803f00ce034409780d30ff2095c21c81310f9e1a5c02a85410242023404781ff052201a42428483090220b440f88230aaa022c41440698f8615040958121025a135433580691059023e096813102561f3c090808f09aa0ee41df881f0ab220a2047c12b025a027a046c043091e00fc03380d1025604bc09680d30ff2095c09887cf0d2e0154090808f03fe023404fc485090620b42ad881e811b123c096812b007e019c069812100861a5c06881310f9e04bc3fc8257011e07fc044824d087201542a084df05f60bfc176808d105a01a4374878b0aae20a40e985db01520fa42848813051e181431b88170c8604cc27c85030309023e14881cb04a90236021848f007e019c068812b025e04b406987f904ae10e409887cf0d2e01542a08121052a19ac12a87c103a6072c35a882903fe0ee42ac881e8113010c247803f00ce0344095812f025a034c3fc8257087204c43e7869700aa1504090863b09520ae4044882d090a0a5433587c10f861ad412a83b9077e072c40f88290ab207fa044c067057200fc021848f01a204ac097812d01a61fe412b81310f9e1a5c02a8541024202242418481103e208c2aa855b105207fc148808b8736142c14b408980aa123c01f806701a2034c03484a9008604ac097812d0ff2095c21c86970242135436a812b025e04b405f87f880d304b4098812b0f9e0ee41df881f0aaa20a2033c0430d2e00fc24780550a8204c40958121025a1b9421c80670b4e270403480cf090e1f5414f824d0952022c1de808f01121ad417081cb0f8219b40ff855701dd022e01f812b025a123c02a8067138201a4067829f049a12a409887d5090e169c02186e508721a5c2a081211142022c1dc83730d6a117422c835906b61e9c5d888a5128a165408584f906422e42045c03f091e01a4067812b025a015403389c1053e093425484870b4e010c372825708721a5c2a084f105fe228c044855501de15143914089825604c43ea8121115a1fec04f4069825604b4247805500ce270414f824d007e206c25581310fa2169c02186e504ae10e434b854102420224045885f00d20b840e588370ab2155c42b85f501dd01a609681210dca04c43e8812b103612ac045885f058a01a41dc80f30cca215a045c1d3077e01a2044c12d091e019c01f86e5090a1204077885b0b8602344204067891e00fc04580cf025a04c43e8806710be0efc0e980430dca095c76a4067825a00fc247808b019e12ac02186e508721a5c02a854109be04ac09082ed020a022437486b50e421f041ba88570aaa03c403380ee81e304142a0812d0ab2155441d866b01dd022601f848f0116033c09680f1106604c43e883bd10aa149c04440f180aa123c01f80cf020a04c409687d10956010c372825708721a5c26f812b02420bb407883b910ae1554077810700cf18a43168066820f033c09681310fa2048437284ab020a03c41dc88570aaa03bc2ac883b0a8219ac0ce87bc820b04b4242848301de155442b40f1839e01a607884d50e0201a2079c131025a1f442a08121099a0ee442b85590aaa20ec07782550f8619aa045c48f007e0154098812b025a1f54045824d020e04141dc83bf114622b42aa8651071a2ba2045c12b011621fc09887d5008600fc247805509be0bb407983b9077e228c45686370c0a155432040f38dca04ac09887d5039e04b440d848708721a5c2a084df02420bd427382ed04661f0c3c884d508aa183407785690c8602a4456808909f213ec31b40a98a1a19da045c12b02621f542478055025a))) (q (q (ReplayFast.packedGroup 6 0x33452b479d970604bc098879c8587137c161479d8e862ac207dc131025e009c0148161067203ea2edc39d0f1e2dfa18ec1b51231051e095812f1b5e368418e8147080e176a3c8c2fb05ea01f46fa478b89da13c472a878a8f1f0e541cc8af48f1713fc1aa40e385ea0bfc0714789826204ac4b8432b89be13c419583b28edb0db426f84f105da13e432686370a020eca024c131025622243b687dd00921f5a3b6c1310256203a3b2c26b007d1d660ee81868ea7165c494417989321012045c21b011500be0bc892b005d1d3609c86130275057e0ae81d702bd0b4616880b88ad30ab42b4429d853a08923a5c00701651d2612d81388e8b06940c64733833e05e409b465f8b2e086c32f449d893a10121bcc25906f1110612c84890882394a395c66f1382193c25b849108ed0ae61fc82b88e4f091c009815c8e47165c105472189fa13e238fc9b907b51c5e6648ce508ba33aa389c7111a0633e422b8cf68e23399c22e845b1a7d17862f08d6f1a1611746b345e18bc2116c22b8d088bc3178468647058b4602141f9442d86b210b2381c3c513f91bde10d813487c3021417b84230486023411ac94313ba02da054c6f70151034611a807d00260f8411b80d08ab315644b747018e76283c05246ff99fa196467f42af855e039237dc67d1a011be67408478846f08dc13180b28def11e424983688dd7068c10c813a8dc305a437043818b460e02374c00f02ad034627b80d08dcb127474646e1833e04da32fc65f04151b562ca80010d8e0fc20ccc59507e5014601c83c700a20662368c0150832032405946cf8b2a0ffc1f8442d887610b2366c491087612cc03246c78d8e0c32365c9c51d320db212fc25904be171a358c6b106f602c41b646c7861e1ac41f946c5896a0192361c1d50d590bbe17784aa8d83140436e46bf8a7e2882136c00904d909860048260852b0be414a46bd93520c3a084c00502110c5e27e83168467004c11946b580da285a356c0ed05aa071234ec1a70c5304ec314813684a7005c129469b8cde1932306c53519290f5e1e7896e82ef13fc0bb83d68a2313fc288452580221492289c60d0a251a663378562824301f400081208d2f01f469246959cfa1cac18c4693835a158a090c66902de13fc09082f5027239741124691834e19bc2af46458a7a1912341c3910e791a0639687311bae18d671c87f680a7103c02945139b5e368418c86350285144628881bf086a09440c8828302ea184a172c40f05c9113611c817285cb08c417284a684db1db428b816d1336067c13644298ebe2f4a180c5830602144a029c44d07b21d343aa8da10e1a014c4c641e984c22b0c2144053841e07a4029444d881e11346f6467780f633d2336c3cb0b1509b613680308cd714c42c5c1e50b1510a62148261186918be20783d88bab103c11885d48a87103c2a140678c5e257415e849500cd18be0d6862e8cd313fc214465d8b22197470d466587ee16e2330c3f70b2216e232ec3f71bd616e66eb87b303de16e431f44318b2210c2324cb991b22092c6a04645881e0e543ae4063872a018a177c2ef0ebd190e29d8d48847b08f40ff464189ee19bc4e0864f09a20bac356463b832e15162a281928c6b05844f1462f8706158a315c1ad12ba0af41c186470ac518a610781611be107d60fa8dec8c230b6431b460f930a0652306c5810af917f603d8cf08bef01ec67e45f58cde172a2f9c2311bc517c603d8b208bd709bc49e8de91bd903f612581a705ea0bec07e45e98a7a14ec6c945e588b21f8c1b142c385da139c17a828d05850096280800100f600922f1c225020d178622c8d6c8573084415c454d80fa35f2180c3010a99176e11680b68bab0f644d684c68ba701ec68042618a2e09822e8c07b1a050ade4b383a9056e24da285c07d0a15170e0d2813a8b7f26cc6ec8e3903e916f630a85fc8b77185409d80f38b9203cc2e342618eda28640b6899b02ba04e40ea82cf04c200c2214c94902de04e448d8136828b084443c405380a60512166c261003507ae1668636837307ac0d281b88603195c47f42538a2206fc12942278b9617141328300804b00940478429044e130c4f745b98cae083c2e545ad84de1b9a2d5c5011cbd128e38286f30ee910a6113802500ae023a181c07d0945009612384290606057401280b68b530a8411245858a76365a2b7c21103f515b629a8e7c8acf14f44d945578a7a0e646e545558a7a13d22a3c47306d50bbe470847305dd15160c8826b145d14a60cb89788a4b0ea44b3888c8a47058414b451986da0da41b384dd0d620672267c07f099d142e03d8d0e899b01fc26644ef80fe01ec67c44e580f633fa26ac07b19ed134e19c875885cb38e438682e4899f01f469344cd80f601f468844cb836a074207cc0f9054a0abe15781928993116c1378dde87d714d44ca8e1b1bb61bcc1f544c78dde1c2c17244ab88e60db21f5c26b089e0fac2da44a9889e295a253c7310eaa0d22251c07b19e5128603d8cfa893706fc047448f82b6057c12d8188891b14d429d8d5c89171c9c18c44898512064a243c3f90ee500de01b803b09423a32242c4b513fd120e1b683690966124c23c4481806e1d9401e447f84ca189a23ec53d0399118632c85370a51115627183b288a70aa41508192889b37a41ec4441859e006a1bcc2c70061) (ReplayFast.packedGroup 6 0x2d4059842309e60922043c04900fe079c095812f0176033c3a580871545038e1cb87351b7a0d7a067c0bb019a0124050807f03ce0bec09582ed025e0924211859b0d9e02d4006800705fe137c27883af09da0bec3dc86270b1a033a05dc0cd009201fc095812f0176108c2cd83f50d9e02d4006800701c603961be830a81c70bec2cd84ed09e20bfc18583670f72163c31380ce817702ec066804900fe079c17d812b05ea139c176812f049202dc059800d01c600fc4e7828d061a167c14c876c81c70f7c18640cf953e0bfc17681c5073a12a2066c931009102ee02488d705fe079c024812b025a01fc073846f05f6000c00980070142137c2788127075e13b4176812f061a0c2c1f183df016e09240e281910ab21ee43138a9f0bb612a2043c2fb026204b417a84f109ce0c2c1868e4907fe178c1c7404980920bec098812d05ea0bfc17680871c922662043cb3b009302ec00380e501c601240438311019a084406740cd83ce13b427884e7028e13ec1aa8e1081770394071804903ce13b417d812d05ea13c427382ff025e000c03d82c3080a0894499814709f6163431383f9042203344cf899d163a14342c180bb0be203f40c241479cbe0b0a072c049010e13b42738405061a0c3c19c836f01ca2e7c090c53d0f0d0396098812d1c8a2b8a071c0870622079c16080e30622137c098812b09e213cc1d940e389ce01242768405028e038c3d78ab081c7079c04383110582051c27f812f025613b426f842b016e1e9c03d82c301ca04841b4836d09f2192c071819281cb079c0438311025e04ac27684df085602dc3d384e7009201ec1168477007e09ac0f8870b135a03940c387b5165211645d1414783ce021c18882c1025e04ac27684df085602dc3d384e70092101403d822d09e2051c01f826b03e20db4385870d135a0c341aa85170292053c0c3cbc9164a2e7c2078740829f1ed45a341498ace2e520a3c1e7010e0c44097812b09da137c21580b70f4e01ec11682c10092139c227847706d2051c1358195032605243c880e2828f04c40968e4505f60bd417f82ed03e21c2c4d6899901cb0f741ed840f07f22f22024c0870622079c27684df025604bc024807b076e012403d812b025a0394145812b025a012403d814701ce113c072826b000e00344b5808709be139c23a82fb05fe1fd40c384ed062213c41aa859105da13e419581c506d2064455880e3061a387c09c41478092164403d812b025e02cc05a85fb09f1012604381e70586053c097812b009202dc20381ed028e39742f685030b2604c419280270052058418d83ad0e622d5471c87510286132c57d43ad86361dc439683071bae38542e483dd041e113c3b281ee864b397427d831109da13c455883550ede0c320a3c131025604bc19c8029061a2ac41fb873d0722016c0a341ed825e04ac02480b7080e053c0f38087062213b4278800d000e0c941aa830d07ee2ac439e8147873a2a7a024c14f03ce021c18884ed09be13c417f82ed048e051c0068007064a07b40e283b306aa16340248ab107b22a7a024c2ff05da07140244147829e091c0f382c305f604c409684f105fe04bc0a380270052058419c8353030a16343488e4915be0a5c56d43018a6a0c020a3c4f105fe051c2c6814f03ce0c920a3c14f03ce021c18884ed026204ac278832506aa1d543c481d1036a0e44123822d0622137c27883ad06160d9c1be803f04d607c43838a0f028e2d742b68b588eab079c0a78325029e091c17f84ed010e0c44278835509be0bb40e283b300922a7c0438ab109e20c4426f83b305fe0bb40a78247038a079c1618e5d07b3091c276831109e20d542f7830d07ee0f6418984a985f60bfc0c38ab5154a06dc46c895312c1053e0f382c30b26021c18884ed09be04c4095812f08560b0405b801303da053c0aa896900b21e2c18683f715622afc54f840f07b30e7439e43b78f4e25d2024c049153d0c9627d81ec858313b426f82fb02560bb4097842b049202da043c1e7010e0edc03d82c305820c942808e5c864b0b043ce83b700f6021c0f382fb02560bb409784a9049202dc254840703ce000417d813102560bfc176812f0e8607b4192832909fa0c3402d818707ee07141ec87550e1a1e3c0f7826b03291e3e107875d82722a8a254c1e70a0a07b2160c1e7076e01ec3ce8001010e0bec098812b05da04bc58981ed0eba02dc1608249029e009c55442c1825e04ac589875d016e137c09884f109ce0bfc176824709522dfc23b83ad08b2016c57a81c50f1e0b023aec4df026204ac278840709522dfc1d6853d00b61e3c3ae44a9826204b47228ad2876f04ac09789c30f4a270c043879d03ce04ac097822d0f4e12a405a84070bf60edc0f647a789da137c17d812b05da04bc2158249002602d23d2c74b155112a60038aa8876f04ac09680e5076e039a0f6ce5d058503de1a2830c810f021c07b82110e6e2e2a07bc07b0f3a13b426f812b09e204bc0678b8b002a02cc05a822d080e07b438589ad07ba113c07b8ae2819f01ec095812d07f20394073826b0951021e0f382f505f6089427384ed080a1e74096812f019e2c9410883f91086021c40340cf8f3a04c409680cf04222d0c7248ae2819f079c17a82fb044a139c2768405026204bc06683f917161d0c55d40cd825604b44218893019e)) (q (ReplayFast.packedGroup 6 0x72a19fc395125e367a0e5c3810b46093c0a686c50c0e13ec0e540cd819a0de419f4519850e28c428c81928ebb0df473880e48eab0844637474d80020b7419a474b86720a5a351c535132a160c35147418b360fd2149c95d05261aa2398c05506420c3a383c0810b3a0a1c0fb4205850e0812380c0cf0a4e24320adc0170a0a056a36dc013064d1b5e27e83450a56111407b442d868a10b20e4c66f06161a640e4855c8ccf02dc05c807b023d07960f2858c858b0b1433340d781ae11a420f46d5874a00441a083308d9b0e543978dc70d9725341b783148d8f0ddc03245f58b2617d2362c1230086180235ec1b7008d1a6e2c9869a83330ffc0cc46b384e20c841d1887c8d630ff403246af8d661dd221fc039087e00ea1e8c4f70b910f0e1e183d100b51aae186816507960c8234ac3b9073a247a341c5830af119a61d18368885b0cd4199842d05b9197e1e5810c87bb01fc20a80c30171057629f83dc82a713dc0ae813902b6054c09b464b838624b2259c4b308f500fe042803e81a708c406946478a2e04ea319c2170035189e29e8a150c3915de1cb8577061d188e3978dc711b5187629e86aa8c271684105433787e20cdc4e684b5092224e403245fb8026055a16cc2d9122d0d7e150835e8b7b067c472803088771124311431783ae0be417582ec85bb12ec086419b862e1ebc38d819b0876126425d842d00c9096e163813b0272096c16e44a389f616f2213c427074e0cc21c1c2110946263204dc353013623a2105c28903ef082c0fb820c82ef05dc27842cd88de0dfc1bb837b07f6019407382a5898625ca073c0ed01ce0a9440142bd857a286c25a838301ca03bc18784431d0201920fbc259032a064c2ba801a83e707cc0fb82d282ab01f411d827f0409054e0a98155059917c609d87e103ae145a17ac4dd02ce0f0417a40ad815a03b22c2c5350b0917b623988148b671acc2d9448588d6045407343e1849e0edc38240af80fa121405783e08bc708fc36d45198102082c4d0801a80ef076403b44ad895a14622efc25b006101160f280448bb70a3416481908bb30a9c018403f807e1d4a151c2a30acf0a0c018452783ca149c3bb4563869e0c322acc61d00c9148625c811e80f30f3403c45198bae199a28bc2a1059200c2286c0170a0a056c2ec8139026e0b3616782cc89e321f44e780ab01c912ae02a83fb00c91046255847305161042191c32307860d52276c0ab06d5139e1bf8298875b0ffc1d644df85e60b9c0e2818c82230464088805780ae065435c828c85a30b4408f44cb842233fa254c46306d512161f08423030e038412742d9898a0b6424d8636855f09e415743658a760e643808364824b160c0928ddc8257103c383870b1b5e26b409544419c2e25b41fb8682886f30041088c0c885b0f041a5830a88570fc424283f487cf16541ff83d887c70c2c1c3810c87bf10ec21543dd88ae372a1ecc3d907e10176000805c807f00fc32f43d9807e1b1a166c03f05990ede01f842c875f00fc36543ad807e1b521bcc03f08810d7e01f837886bb00fc3a6432b807e1ac2193c03f0cd10c9601f8518863f00fc18f42db807e0b6a190c03f13a50c7601f89e885ff00fc48841b1807e06c2125c03f04950bee01f89a285ef00fc35e42f5807e24d20acc03f02b10bb601f863285bb00fc30942c3807e22ca149c03f05250b0601f889a853b00fc4084291807e0a4214cc03f111d006e01f801a821b00fc08640db807e036a06cc03f01b1035e01f80d6816300fc0584285807e1aba055c03f015508ce01f8e9880cb00fc0324031807e00c20f8c34106ee0c2a0f6c03f00220cc4366836c83c3158c0e4c1e10eed05de1d4887c813705dc04d8436835f177c32a418784863a2a03cc03300f1053e0d781e5026d052603a868b06b9051e29e8284826300fc03f834708420cc419a84f702620c3412081c907820fec362413186420c2a097c395156d035636b80d4825b0f94187412b8f06254207dc5990c05038e29a8694819f069c09b40cd8512048a024c07d138500fe024803f00fa000c76e80151551012601f807d026204ac096812f009208b43a58aa31c922a6a024c0cd007e01f4119812b025e033c54f8aa5001a25dc02440cf825e04ac01f807d000e02d420382331b6a03ec57740cd807e01f4095812f019a101c05a8007153604c40968e491545033601f8233019a001c0698aa4819b3b6c01f4049807e01f4095812f001a012411680b2807f00fc098812d159e392459840bb8732028629e832680930034098812b03a20c7402d403f807e001c7138048807f0124050803f1551021e1d9836c807f012403f81e705f604ac176812f007e001c3a580b5084623a4124403f809201fc04380a103ce13b417d812b09e20bb40978355017600fc1ef83e3016e02d400987b9049100fe01f81e705ea012403f82fb01760ffc112808709da0284278835505da0334146859f09f214843ae40cd825604b407340bb809201fc0f3812b025a0bd417680bb007e0fcc2cf80e7051902ee067844f03ce012417b84ed014213c4043835501762a7c17d812b05ea0bb409780cd04920c3c05b836f080e0f9c0a3828d08da13e432385210a3e0a740718139166d051e1b7844f08de038c55640cf8176033416e40bb809201fc0f382fb026204ac176812f001a) (ReplayFast.packedGroup 6 0xbd418541db871a1dc20adc0170f2e1e5425d83450a0a056c4bf853103b61c0c1e281e506420e24184411982320742086c501068e002c08643358e56030c0bc410d866a1594212810c80a71a0402984098f1a25421eec01508590eb603f8de68087010c127437580fe08b41ee89430c4226942eb84c513610cee1d68e2686270eb4720410b8702096c08542bf8a7a37ac70a889d1b561a9c6ee8a0f161a2c242068409083617742288457105e0cec18986d30db225343e2871d06ea0afc341441b8836101c1ab8bef0b4e0f4c00385dd0ade1c4c67983030b32023410480b9018208aa20dcdeb1bae08b4121876719e5104e2078756869b14e46f5431b86a20d3217bc7af082633ec2038d01061a0bdc19c8705063633cc396823108361e6c2ca850f19fd106e1e984ef07b1104e209841b0e1e3132090c3ff11160c341b7833902410ebe2cf838f07fe0fec1d788fa87e71b8c02d42d189b2032205ac2d101690ede2cd83f3076e1d020a5c1a7032504160a584911cb202f2039c0730cf204143b744b1834e12c22aec01500fe108433a83310cd613dc1a084b90d620fc20f0c1e10ab90a9e17981c481e30a9c07843cf879e03923c5c26f03dd02266fe89cf01121582119c3a30465022615880888b1303942c4478989ae1364202478789da0da23c1c45f06d50ab627b83d1055a17123bac011066107de2d1808503ed1dbe00583308edb0fec22f46998d6e12e41e18dc2825304a434c8572855b0ab42b9476587fe16541f645a982761f842d4473586fe020c073472b800e00b2176c2ed03221ae417581b2844f1654113849f11151c3e1c5834d06191c061c3830a87c70d141f146d189c613a420286d08ddb194c0f5864c8da30d04186466d91f607ac45a42b7926e0adc33646c789fa0d1417c434d869a0192362c9e103290cae445832b11ad1ace27e8e5c8d570dec363446386d2118c1b54699855a04ea33ec3390401124e49b84930d6d19b600a83a9084e0ddc198841900c910761c488d481b7167c03280db083a0fd2335c241084213dc74f4209841a0a84104445f88ca117a0b4c16902d600c212bc37d0eba273c1878e810d66101205fc257017d05e618681790615136e26d84d7071e15cc23486548c8302340c3821704fe00c2263c231098d189e042831e8c23103c39a45e98a6a17a228bc1bb0382006c28b8192824b19f40924607881e2a9a2ecc2c90bb1173e00680608ad706a426f40338066242a255c2b10ab627821f2c96d07460f92221c60b0ad5024e02a809312760dfc4b683e509d9024e635809306a62f5206bc07d1a45024e3038c65061a0fdc22180d718d613ec04985d518e1035e049830d07ee039430380d70956346c6a98503094e355a255c30d07ee039427d84ff1a3a3484253c5350281110e03e8c628127024c26743e59c2e24ec4b68359088608ce1d580648127024c1198d4b09fe3462119c627012631ac27f8c6081af34d427f8d148127181c0498d330c4e3192049c5cf0462035c263872f18d224ec4b683390125035e06b85cf137e058430884a709ee181c02a8233061e0c3470b837b06560fb42328065069e31aa119c055027a08c406584f709560ffc1f283fb07fa09c41b6836b046623ec1bf83070a0e079c2a282f112de1eea308c4fb0c21035e06b85cf8b9e13ec6a58c6b0c4f385c1bf83e506d5173e03f8d4e81af129c30386ed1bae37b413782310b9e04f428386ed1bae1bbc39787670c4e0ce41a7831907220db41b4896d10fa035c639462792760c3463483ff18dd129e277860700f633d467d84fb09fe3404678840f094e04ac71c830303eb08c40fa461180fe352a303c4b7063a31aa12ec26704b9049629a81248c0b18146c1845d1aed181622c845b1afd180e22c85568bff1ec470045e586de17922fac8e50c09179e298866d0a550be6335852a85e30be417881b30bb6064a22fc45f00c9172e2e385cb088a28222dec0150da202f223dc493083e11ea2c7c38f0b1e12643d741d983aa076401b4333802e141416ec725068e159416e83328acb03bc3cc44ab87fa12aa2afc72b00890cfe29e833e8ab3068c2de45278732189a1c1c3f90705043e29f810e83db0ea40f645118a7e1faa258c52702750b3604182cc804b009472b423780fa08da1eec00707b90b1625882c4840b020410244a38b22128a213c015084d12b6040870e857f0afc2564131801604c2007c00f0a2110be24a842e830f01f40c344c5898a184225ec603097a17fa293c137061e0c2c34785270ac91546380830a896f0004216c4fd0859059618584fb0d56059430a84db0cd50f0e000806100b60f0c25b89d6878700041e189d88a37350c1ca8d36882f0f041d9841700c912de1e6830a870b0d341c2830a85a7036c42642c785ae0b24327426589720b2c070811e83d712f40f542218ca612dc32741f383e60b4c1638248834311a41b640458b2619bc2fa85c504ca011415481a100620a0c327819505ae006a0f2c5590b1904ce2af83cb03c901162c984f90cde157c2c985c50a360114329864f0bce04ca022c2890bea164c33785c50542099411086990b2619bc2e2855f0796011409b413382661902231c4b508c60e8403243798a6a1542161c35105830c34223802883970a641bb837b05860b041b64043810a090c0c384230086)))) (q (q (q (ReplayFast.packedGroup 6 0x95c6388c6b18da0ee42c1853500aa26cc4d685870e1a0d0c00f8c6f0eaa0fe438f8846803b06ac01882fb00390d9612882b718c90d0e2cc836506de1a8c4bc8657032e064c0c8869f04d60bec0f7861912410afe6da82570a12261c3d7835301260ddc1bd82f91cba11142024251853e30ec15f825109e216643dc834318160bdc60443439bce0e0417b8c6c857f094412082e518e1094614f813d18ca07c40a480c317aa0d0c0cd800b0051030e12880c284830afc1f2824118c50d961b2836a84830afc1f28240869313d413bc9ad0e5e103c1a44241857e09041c985a1062204f427c82770a0d090615f8241056e348a120c2bf07ca04f463282410a490ebe27e8524872714242d083810c250afe14f82be8703024c27c42bf827a0afc63142db87020da41b6846905b50e061d5823305b612a213bce5f0c4e095c13b43758a6a32ca1b2c4690e610cde29a87628657273c43e844f07222cf20c2c4c70e5e26b40c242f7873a1af20c2c4090c5d031e1bb849906fa11b41d740c38d56118a014c0290056031c18b8184816b002c20c80c301690ade35b846909260ea449b8011056e0a4419842b186fe0ac215fc5a1057d0ac633482f684ef13dc14484890d8a114c1588277040f17e410342f786d612a41858469069e019215fc2890912394c0ea81c505ce0ba42ba82c70d8a081c337822a853f24ec1bf84ed12d9090628084f705121224729824103aa24dc0e283bb05ce15d436282070c1e08aa128c3a70341090614484891ca612ac4c1422786561d92109c2270622084c08d85c4846f06dc1b2422784260f1408d8d0319ea2fbc3d182e28427053467c411b82360f1429e814d04a233e467885050a0633d43b18d0082c70e54365411b827a053408d8251078a33e467d816319ea141c1ca82bf042633f4023882f036a0ce40c8830b042b065c1b78978842707241c68c4c82c7053467c816319e60f1429e825109ee14046808bef0f3e0d1c1fb8de11c361dcc135844f080e065432a88e10edd082e1c681c882c7079c181820b04a105361e28251029a14041ba414d87ea0cdc08d83c51a06340429f814d19e6109467f801f0996182c2b7829f04822fba0a6c3371a0634041e2853f07ea046c12884f7010a053467a816319e21bec1ca822719fe110c17e822d17de06d41c0820902e608aa0b1c14d19ea021419b8d031a020f1429f8b0d16120fd408d825109ee089c67f860b0ed21bcc5f782f707ee0ff41fd86af0b62083c10982150dfe196c1c08385045a019422189090eae129433f86bf02c6102c1c983e8829b02141e283371a0614fc68083f50236094427b86fb044e33fc3058443053e08b4203838104120534215822b002a08dc1fd855c87eb046c67d4337878a09440668cf3066e0dd667a853d07a615543118cc717de00142778002866f14042828d0119e208c429e8bef06ea0cda06dc07f01b50dd61ff879e82370f1412884f709fe13ec27e811b06e9082e27b820a86eb33c46808cf919ea0dd42078d9f0e5a375c70a879b07ea33cc11887291bd90fd60f38303041502960db80a4823710341e9825109fa13ec27f84f7078a33c46818d0119ea0e544be82fd0e5e06d40db8d9f198e13bc203800d08560fc41fa8061023627fa206c251081a0f12216c6cf0cd60662209c3950a7a239a206c4fd19ea14f427a83950a7a0f4c3978dc71b3e13bc20388bd1099073620781cc84a309442168413091e0f1467c8cfb0dba0afa128c00f085a103420982510aae0f12247c40d001e104c21683c5091e155e3898557198d123e128837586ea3402216c9310819104e310840c86eb340c67a806319f1062612e818884a3005c12881bf05ba123c17582f303ba178c146818c8483101c1ba400f881a24cc20683c51a02003c67d824119ea397467f842d0a7a13d4209872f045a184446e8cc6848314f4120442d913e33e2120ce5d048233e427a89ad17de33fc39284071139003e1e28d01113e33e4206800f198e10b467a82b5881e0e5c39e83f70569088e1c682228cd7101c227833e8c43026c5f745d7901a13d2216c0170859169e1fc86ae8483167c12044b38966386a180c6f10ef20fdc186830f06720dbc180450f88ae0b8c259c3f71ba60c3a206c3c50a1e10342d383d319fe340c38984b2881b1b7420645c587a60f1467a8d030e26134e171886509a620ba0aec39502b916e619085c4857f33d415f8cfe85ef0bdc1f845a79cbe1032245c395091515c62b686230f091596008842c8a1f143c206433586a60cd2287c50f19f114c62cd87b88a2738543d585b88a1f166c27c40438846010a25fcddd0843283c289440d99e21034680410f821e1dec1714227810a089a20dc2310add103620d83c51a06108429f84bf081a33d225fc2dd17dd12ce29f85dc892325fc6ff86d71185108620d8d03078a14fc67c84210fce33cc118833719f2109603f822787fe1b3c0cc82270965108667c83c50836340c29f87e719e608c419b8cf907fe1ebc5f742dd80160b720edc40f03b5106e680841b113e33e467d8e5d19fe38841c18cf28837340444f8cf91c4233cc118841b19ea103c7108cf31cba1bf467f441b83362fba206c40f0ae10cde2b78cfe84830054210824100fe0cda1e2ccf703723152184c33900550bd61fb8044816702cc25f80b883cb) (ReplayFast.packedGroup 6 0x2af4682404d87f2013204ec04500de02c41e2406f816a01bc05a809d008a002c55e834706160dbc086810502ce3332082c53d12c9027604e80b9868e0c2c1b7830d07ee002c29e893e816b011476c8212813b011404e80b180f61f7a04ec4630666342a039c039000501ae17d8194809b08443574045808a01ac69281b9190101160cd834700d602c4231804d008a01bc6da830d021a0fdc6a38d410bd600e46a44045821a066c1a38073061a011423885e9020e1a3c099404580d6032c1a3819b009a01cc16e830d0e36126427b800b008a06e404e824b08c6107c38484770cda0cc2022c13d0196002c2318d41007214d46a18045016a1012039c06b009a0d1c058830d07ee01cc03580b10172013204ec19b0e361ccc23381b9068e0c3424c800b0d220e3c07783cd066202743a140b9868e0c341fb82dd09ee1c6c00589b30ee6386c3868407089e0cc438484c10caa09ac1418de103de351c107879306b901ce4d98e1b1c72116c67385f31b290136035804d00de0ccc68b404d80e60d1c035804d0a6a35a41008c7680e7043403580b1009a345c16e81b903360d1c185873308ce0c3424c83f70016118c08d8773080e0cc403983c105861014348838e808b011433780b903e6041434d81eb0405046e06584630a0a35ac2f085ad1ad902c603584631aee04341998d8f1ace08c405885351b1a1a7469f40b188c60ccc6b3810d1b1e08c42298d3e80d702c41a3846300d614f408d830b06de01bc43d8ce28237066c231806b0a7a0ccc38d8d6506de02ec3028dc480d7046c035806f868e0c3418584990016092c0dc838f074a1b5403783f280d7118c1a3853d06160dbc065806b08c60d1c0f2830b06de074c16e84f7068e0c2c1b7810d001637ac6e288eb0f36113c1c8839902620cc41188de1080e06ba0e9ccdf02cf0e64516411b86660d1c231811b06160dbc43b8d508237066c2318d190177046c6a5406b9b561a9c0fc87171b8901361a3816709ba12ec07783b08097116405d8399036e0134293873b058a38cc50787c9009615f448083bf03a601aa248c70d0c69123e1cc874688e714f46b444718a7a190a1d3c97918f50a9e0b0874a852306440c982c9054e176a0cec167033a0e9c14841f783ee0f84135844f0dcd06be13581ae887710ec296434186821c02236c2111a3d118e03f89c288a7242447b81fa852f2fdc14b8bf483e707cc2e5444382721d6409d4133834e154409980ce887f08c466240ff850e077c37580fe88730fec3c143cb8796163a215c5910b7502d626c80b4884b1e1c185408986fa02220ecc2f303b1105e25d841681b701fc06d442189fa124220ec377061d10663bb85888253127c094441188de1cd205fc439017d10361bd830e86cb140c39341f384b207ca16fc3450cbe2302154c22b0552137a0fac4ad0a320b3c518411b8072035e6f38c068073142400f80d7007234c408d82df1a8e08c46028c670e3607d42a2836f0a52350a16fc01f01ae00e42d58d308073035c00f850909aa032c6028c6703ea350c17b8cd500da0b7c01c803683eb082c1c68201061e0d4424e81ad0079046e00f869681af07d406b801f06ca046a1b9c3990d790d9622c82db01620dca06bc0d703ea301c634810d0e36353c1b7838d0462353431d897883eb07d41b284130ced0d9622c82db06ca02841ca873b0e7e36bc70a83190f1a0f6a1bcc26b0ca50dce2848bd5181614f410585dd18190d962848c651a6e14f410585dd1a7107d606b8d33180e31a403d853d072a1b34377870b0efa1e140fa8d4f0b320dcc66b81b70afa15b42c083651a990dce16f806d044600dc6a681970b060de42bc854f06de19ec32b843f0c99035e06b8303099e02c420440d786e6035c18180a1072a1b3439d877d0f0a36bc18c833906160dbc03e8c63040234ac2b6832d06f1102e03e8d2c881301f460043739a4e34cc63483950d9a1e147298373036a15b46a64039832e25e41b7830f0dca00e2058c53d01610f46366877d06f10e1e30c85c8815b020c0564223835a088a05cc593008a19bc1c3855f05060074060825f01720414376411b8236000455e412b8256175410783f707a2147c18643ed89fa0fb21fac53518490fb61a2876080471ebc011898687d30d4c0b24131826233a21ddc1b7073a12fa056c28b08e202b44de40dd85161d7c36180dc87270a2c3af80dd03aa0e4c35243878cde164c145875f0442193c1c3863683d727040f5869a8727113c35643878b2619bc16340ad815a000a1b2c38d035a15821a1c4590d490ca629e814788b2386c3bd8146863f103c19f40a1872a0282095c12b131907e61cc81f881b7167c1c2841d07b20fec06d42e59c721c340fa407180e20e1c21f42db8a7212ca158c64f092a18f2101c9170179031e1ce81b7084102c638d879f00470fdc2f2401f803e11b4011801f0053167c236820306da031c1bd83ed01620c32013c4bb06520eca00fc01f027a0b9418f82b1180e18ac6a582db1a9a001403680290672112c2918026863f0a7c172c01f18d1094603f831e806b151c2f6803501b9007e00f83e504a102ae055893a857f19ec28a82418c12180200fc0f9003e31320d5c277077103e62a3837d06f611cc2a3875f01ba26042558410803f09441f2836507a609040f3825101962f5407c82bf05ca)) (q (ReplayFast.packedGroup 6 0x10c41c08deb0b061a8c4bc8ddd032e283c14881910326032c0da826b0ba2018c2bd405d87ca31a40108133091a0f940998c6d07ca017402dc05b18e61324637405d87ca16441c08deb0b063774507805d06de1a8c4bc81970322064c0da826b0af631cc031c62d0a2501761b483ab0e61016e2e884e500b3384c38c8144804304cc010805900ae10941bf8c69004204cc02c805b0a6a039202dc057084a0dfc0b8405787ca015a02cc01f0266346469083371a39015e00081bf032209f435c805903660c5c05385fa8043008402b842506fe31a202bc3e518d10086099848d03ce0084212837f00b6015c077807b052227840d9819505d60a3202dc42506de016c1ce805d021a018c023832d12f1018e6ab86391ab101763b185d280b7336c66e807b02b5015e010842506fe026a010c13303ce0c441f2805700f60bc401083a302220eac37c836b11721aac02d850709f21694190830d06a21a3412a85cd0a2e074202dc5090ac60d3c04984450bcd00860f383e50266015c03d82f1091a00041b684830152113c25c83c30b9e016c0e08249016e00843184057800206fc21a827d00b2017406f82cb00ad009e013806300ee16643dc8db7015e02ec05240e18a7a258a057c9331bce30141c981f280ef36dc06b80d308e2379c01a8003002600ec057808e80770e3410081ad0d5201dc01d40af982202bc28780b389f60eec66a40af9a2e333c28883f70aed023e5ff8bed180a302c1b98c08806b379c5ea402780c6009c6db85990f7200d400f8de717fe140c123808f06ca004c0af81890165009e06b806313be36dc07781e70622379c0a8802701c20a440cb80e7089e02bc639853b022a022643e827101120f3c1d940af815e000a077c2e705e6071435c40e7939e0dac1b7837f18de31cc0818c0a81c3079c6f38151004e0c44073844f01c20abc0778c730a760454089887c822b31bc6398c0b022a377c709865906de09ac3d986c50b5d039e6f381510622273c1b5836d138a12341b7837b06fe105c1d984c118de36cc6398bff18160454709865907aa16fc38c85b1045a0902013cde70622139c073829102360bc4013844f10a2101c0b384b508aa11e20b3c59109f2139c08d82f106d202a445c84d90972059a013c59109f20dac1b689c51172009c1d984d90986059e4e580c90b8e17bc05b40e789ce0c44073846b022621f40b3411386ce1092070c11301c206541ad819282cf0da40fb8377117203e2073c36b06da271407383b282a30e745f641159bbe0ed408140f98b22185c2dc40dd893623a42818247011e004c059825d019213642fa822881a70e541ce8cd480c7018c07c89df01ba084c06b8115081e36dc3228cd501a6345a06ec0f902ce353c68c8d3f1b6e08c41ca853d01ba335c6f1844f02a1059e0b38ed9181d059e6db80dd089e0dc459e839519a904561a18d4681f3007c4ef8d211a3206ac08a4035806a03e2031c167035211c40ea80030026003403141d59aa2353c1de8d3e8353379c6db84f1091a080c60340af86fe25b40d480ae839b116c137854282cf09942388213024e000c00980631aa2353c0fc8d1880c7018c0ea8d6080c7103c03181cd1a92059c68b42658006099467c8d010026061467842658006004c76c812709e212345f68c0f0406354404f8d1881df049c1bf896d06d603bc49142038692303a031c06319a907e604f8cd6822b0cac13b84c71a39039e08a80e683ef0da41b6846b0d5502964998d18813f17cc04f80a483e70d0c10941d3980e074c60841eb88461d02031c06319b9077e6a08d47132a0c040a041db9bb635120eac15d1a8d074e6028063181d06be20084030642068611981a08337199449e414587f205120bac8e917a905c63b18c7082cf0e740db857e8137026c5ea40a5873a02920adc607198d04ce12b84f082630df4445412583b6319a08dc37d139e09c423c8359061d043602084f101cb03946ad40ed88b61772072c40f08820cac63640ab8156349406ccedd180902e676c8c04815702ac2738c6a815702e40558d2301ca02f61f28c62815f0dac24b8050815702ac76e8c02815702e405580af1dba02f42048db6817b007c6088bef17da116c1ce82f7167a21446058c0f0812101c06c89cf030e090c13280bc815702e405780ab1db23002072ccd109e20bdc69540ab815634d400f8d590e0e26ac6ab8a3103ea065c0ea840f036a165c20c857f1aaa02241c88d5306d20dbc08140ab8102007c0558db50e0e26ac51881f503aa06d42cb8419011230446078125181502ae00f89ab146207d40ea8597038a106417382d5011227840ef80ab12d9036e6da8c04815f02e40728d311a4a350469f80ed19aa0e740db8c05015e351c17e8d4905ee036c6a140ed980a02146da40e5817203946918d3301da04340578d3a821b007c0fb8d3c81db02146da8c0281cb03946938edd180d039605c80e501da33446948c0105ee34ac082c37d070a10e418740ed98c60dfc1b586690eda0c3a072c08500060034278801f01ca356466c839d036e0bf40578d5681cb001c5f682f71815036643e875d0646039205ccd131dba2ffa04ec4b702b605d40b880d901d603b415984c50ca101be231835703ce01bc6034045813a02d4022850b0fbd02d6022809d0fbe02e426640b1813a0114005834703ca) (ReplayFast.packedGroup 6 0x2a60cf817b136d02966548cab05ee310204fccbd013e32fa050c517032102766c285371b0d026e14f8c448133060419a403989f600e2049c4d901f1024604080fe811f0d5c058408d852a003a044c357016901de1fe840c80e709e42b540638262018a02ec53f00b901c629a853b197d01b629e806c80df2f8c29b8be880db14d46bd405d872e175c7648dca80b711f476486a480af14ec29e8c2a80a313fc0c1404b865234c2024c53d07e900f61b184590f0100860108d32807710ec297403989d2186c013c34f05f100763728704801f003c024800f1dba0142007c00f075a00d4025800e802301fc0f5400f804e003c008804500160d1c02181f1063a030c0a482c0802300d4699800f004e0044698801d19a63b643018cf4803b14f46998db5003a345401c8d35004619da00ecd33086a0a2c67a8459003a016a008c00f006a009c00f8d150012000c099805700d9003e6008051007a0d5c00780270022017401d808e80bb1acc3688345007603dc0bc84450d8d0046028803d00de14f4013800f0a0a004472e8c09086e30341fc85b30ade1dcc3578609045a101c07d8c0e807b014401a8bd5063a00f200bce83061d004600b850500de14f41ab83450f2a1e5c1f6840709760f8c1c8821305be0ec4350852b0da2113c30a809c801f300401a802700a201dc29e835704a60174008800f0112084c04685ab00e601c2046c25300ba01dc008807308b20b6c68e408984a6017429e800f011101ce0398c088113094c00880cb0122000a007c357002213f41f68127001d01de15b803c80bb017400f8d1880e3346c690807104163182038cd1f08da169a013c027075a00d4013804b88c6300a013c02700e201140258077011203bc148804503e213c418e82f113c2052417682ba81130c941d08505068e1d34474407780860112038cc0100e2009c02580890e26017401a803b00ee00f2044c027063a2f52038cc01004e012c038805d0096009c0388c11021e301203bc2db181501c61d486b7126e120c0548775060e385c34c405d80de34fa013c04b006a348c69e8d3319ea014402e8cd3057234e422d853b04de01b4698848f0c3a0e640138d3a80db10941bf8c6480bb33d4699845b00ba34c416d8d370446319202ec3e518c9012e76c804a80b70b6c69b4051806a300a025c0350e6e300a021c3470f3e07c40f6403d9a6201146024035804200f4066803d004200d4042842d06ae012c2d1804300a2016c0a6805d08ba3b745f68bff046e303a02ecedd182100d601e80210626012c2d1805100b600d406c405b850e0c144d082a880a302142d1839b047e048c256820912820344189822a807b0084028807f007a36dc6f3805a807b0944056805d19aa01b46a1803d18cd01b6128859f015a1a54203884d07e20fec1698c6700e2301202ec25101b50146209805080b703845f6403b80762f5201ec38b071a06b44ae84330079014601080510096016c2388d491a4a02e4109826f00fe0f9c0ed40518042012c0288d491a4a351c66a809f1262345a028c0210622017401ac07f00a200d2033c7ad09e60f1c12a405b86220084033848d00da01fc0f5805b1bce014406e844f01de0452036c08308de0eda033c1310111018e1ff8595044e1034186841d09f2119403284490559014603f8de706fe25b4001836b00260144077849680bb11bc4b98361138a0ecc152841080b701fc1ff81990d9e103420e8465082a0192025ca370043008402d807d1a4e0174692853d072a0c0c20486bb0142102c39d8daf1b42018c668831906720c341fb85111a5e012c4998d1280c7126c68983190672318c08486b500da02640b0833d03a1017605e842506fe318a02dc02100b6184c0108de71801016e06b805d00b611c44ef80630b3a090c25687130b3a090c2568213030e09ac04684711bce36e406980670142393c39d833f020236bc2038319016e0ce44ee830c80cf0c4405580b31a2d018e6978d2508ae372202ec05b1bce074a02dc3570622016c4ef80ab0fea1ee427d8e471a26379c02e806717a901762468ddd018e36dc668405b80b60af41be831106ae0174055898717a9017602d82bd02e9016e24683491bce303a013c73f0cc21442010c0270042016c2098d3e80b7016c0318077072a14f402e89330a96240c048c5fd0072128202ec53d072a017405084590d761cfc70a85ff07b60bd46af407780c6150403b89330a96345c01c864880ef04946a3401d886a06fc141844d0039018e02e83431a86018c499854b1a2e00e46a040638a6a351c20784871a8a164c72e81df09fe04ac68b405d80f6084a02dc47100ba016c6a884ef1a7e1c44137812f0e7e1ecc31f8c690cae0e34349405b80ba016c031871100ee134c06582b91a8a319c3fa82010d520e340d681d90eee158203bcd49072a028439d8daf18e619f418c40638ba2057426a405d88e201742778d3f0e22372202ec31100c617dc6a18d5d0a361c44050826f00b9018e031847100b61c4403b84c901220b6c6a2409184de197203bc2db1a91018e23885d10a1e135202dc07b04261c4c02d826f0a86351c1ca80a100bb144439f809101a9016e6b0831f1a910086013802100b6007c49984e718c1016e02e842506fe31a402e842506fe04cc636805d084a0dfc1b78133091a008402d81e70b22))) (q (q (ReplayFast.packedGroup 6 0x65c64a860d0059010e0088043005214c414c829d00ee09341b78377032e117c1b6823300e200b404f809a805b040c21f856e801b00340168ca880d732cc2308cb8805b004406980110052004414c829d06de065c6598103197100360378011001a0a6414e80d306de065c4bc8d88801b092c00a801100e6020c65580a50a6a376c14c829d06f602bc1358bdf034601ac00680c102fa0c6c0164083842200442c28deb1bae07bc135819300d3065c034808186de0a62039c299053a034c1b7819712f23602037c24b008600440148211002a04f40388deb1bba375c6d081ef04d606540c981b50346067c0a181610272089417488c480d332ac0818cb080bb0a6414e802901a60dbc0cb8d75020635ca02dc08308de0b341f74043802200541258c8705320a74014836f032e040c64640399916152c6424011837200e4651805b00d2084402180390022327464783f9019a017464f83830b563292034c04300cb005401f4043802200e4021805b802a03f2021c0151902084464e8ca107f2014c02e8ca50b320faa01cc0390086005464b808917c9010e01c8011002a03f46568cbb0a72258c0a38c47024e316a01cc01501fa016c0088039002a01940218c9501122f8a032cc9101122f7a02dc015007200fe5ec804518fd00e600a80fd0072004401f8043009f14f44b1814701b1010e1fc82e3042214e42ee834d0ade376c0a385b308a21b2438c822f0b6a198c1398715131e1b7c05f80f5012d00fe65580198a72006201cc011002a2f64641853d028e3b6462840118372005407e801108c6323c5ee8ca10072327c03f8db701b500460dc80108073214c0c0895b06a6068c034872a80230044032801517ca00fc66180fd197614e401c8965198100e600a80fd197614e42318c970a9632d41ca80430072311a021c3950b0614e42cf80431b6a065c36683d10efa1e141b7854f0af204b446f403f88c6325c29f8963146e311a008c065007e14f410881fb09ea08c46e38463193201fc0088db7089e187461e403f807e167c03f805a807f019401f801501fa013c29f8539197d013e1088deb1bae0eb45e9878b17d100fe09e80150106000c027803e80db3b645ed404f834a170c3bf85a9031a0894155804f00e500fe01f8ed917c900fe12580ad00ca0844041806d0b360f641fb8ed9007d01b6032824b015a3b645f3806f083501960dc801501fa019400a846318fd019600a806d11e63202021c5a9032500e60db8570805f00545ec402780720d140bc4015802a009c144814a804f005414486eb004e07fc72982cf018e177c4bd4027802a16843758289016600bc01386370a920882013c015004e3882017c2d71ca5009e14485a10dd6122472980b3016a18cc103401d81f601944718026802b092c00a802f00fa007410d85970ea61c8c13f82750062097c30f80f1011500be00a80430436165c083873301ce04ec0d180f3006200bc13f823d0c49010e00a821b0b2e041c09e813b0272110c13480f2802b092c76e8014803336ac3538ddd1b5e058c64e4015810a0204375813d053a067c00a80e5006201f407c8154802b00540dc8070802b00540e5813d00320ba42ba88e505aa110c021860101d601f42de4019836a0a743198aed0271005614e819f0dd600640ca827f0062085c09c825b04ce0a740e5807d1b6e005405b852109860db2042c1b90dd602444d58a31033e0b5401886330e920812040c0ef0372006404e8101027617a405d8219010a02040764015833e068c03e8641000636e400a811f01fe02da076cbd3028e309c0768c2a8203006404e80bb034602140408bd30092051c5ee40ff887a0f7c18640eb8a0e13e40fe8235050a02dc225830c81030a1c04080ea81f713a41a5817881f30864072819f0ce600c413f823b041a0a6c3f883d7061503be00c807583722f7a00bc0170615010e471847e805f13842228573134d002e00581f1068e010c3cf81790586111c017807481cf085c3c940e5842e05fc09c40cd89fa15941a280f7118205e43c48709065d02ee7408474813b1e2420f830e810b1fcc401830e8033168c0fa801880bb32842308ca6807f2f8c2308be88033033402e810b041e00fc00c846301ca325c23180bb0b4602141ec83f7013a1da437985b51936196464a405d80ba039c05dc5a3010a02ec1ec40e78b46021402d83c481c3317c2308c5880bb03342d1808507b2017405dc3e100aa1db202ec03f0032038466185a3010a328c02e80bb188d0386072810b041e00640708085194e039465f853917d236d44b18c4a81cb042c01f85a3034e13e425880cf09d6053c28e846681c3168c04283d907ee1184650845d072a0cfc09784070e76093c6d7847b062900760cf817b0ded00662d18019050e1bac3bf84ad0e8a031c1678030803302140858219042e00740d281c70006392400c81e30062120413f81c10e89007624b801c81bf109c19040958f16025449e40dd861e0c341a886aa81b70bdc61f40d998b2049c62240d782523b0a06acc4900a63102069c37d053103463f787f106d1032e29a853b186d031e0cf8e6d026d030e275858d08ce138c2b48882817b067c01840bb9b6a2f9205cc2a300d502d62cc82830d0e02ce158865481630a8c0ca40af89b20682055c59909ae11a434288fa813b027429c853f1b15) (ReplayFast.packedGroup 6 0x6fc37440438dc2069c0c881930e9e010c2ec816b026a08740614043834e12bc44140398012032a016c24b001d007e02b8009801e007c00c816b019e002400f877f0031002600f802d001214d45f1402d803e000c01640198dc200fa001c6e1053a0a641bb8003005e095401c801905460bfa00cc93303960ba40b5876b02a604e4177825904c602dc33382d9003100e63708043037e13cc0b580a702ad00be0b6803904da04e40df825902e5007e016801f005e139c005401f800a007a017c02d005e011e278810504ad00be1258bfe805b003c017802c807f00fc17f402f801e00bc01c804702d6033c0244047801e00bc01c86e1007e011c0c78048808f1b840de8739006100fe13d8566807309b40dc808c805f003c01786e1037e10d40c881a7008601240b9835f0f2500be007802d800a092c29a847280530a3c12281b0803b062c2f881368033135c23488fa802b06e463a400b8a6a31f2003c00f000b06e41258019000a002c02e8be300320014005829900ba07c414e819706de013c01c400580320a6414e819706ee0dbc0058029000a0054003802f17b6002c00c802900b1001e037801d030a01ca002c00b0032164414c829d032e0dbc3dc8005000e0a740d1819f05320ddc03285590546193c26d803e800f00e45f1400580320a641b7800b0b221ee4014829d032e005400e806f06ee04f4002868b039e068c0cf802d0252019404980310d56011c03884f51bba37ac39789ad1b42375c0298751073a001c0b083090631014e62580951871001614e81a3033e0a641bd83770b221ee4029802d025201940498031000a1aaa02ec1f10f3e0d1c06f404f8e4203dc2db86c6802b005400580190532013c1bb802f17b1016e14e81a3033e2474018829906f60ddc17d802f032a01e4165805f075608cc190856280a7164414c8377035e014c10e8386809f006414e819705320dbc00a8c8512f2321a023c46b022e0a040744005800a08cc08e82fb00c100b614c83770252024c14e81a3033e072c0168355043a0c342ac80310b8215d4300403f86420372014c02900c500660dc8015003200fc0228bdc807f00641ee803f002a0064022800b027a1cdc01b403f8a7a006400a8045007e002c36089b309222f9a01bc1a50b86071c10f894703c600da01fc1b9002a0064188803e805b164409d802d088500be429818112b61ebc1a9896f005d00660dc8018805b18640794019849600b400c8ca0805b092c0168019192900b6125802d0032013a016c24b00323254125800b024232aa00cc02d0032323a016c02d003214e40a3806d18a500be2e08532805b002c00c833b19210066017802d0032011a029c023033e0c5c09b40478a82002c64e8053194a16440238535193e0bdc1dc8deb17ba30fc4d6873300ca049c1e28023194e116c137819a8047008c021c1a30171008e050813a803314e4016802f0a82002c00c804300a6016c1f48ed90046317202dc059008f002c48e859102ca13ec2a58615069610ac06b821f061e1dc41908407097a128c1168689017a18a2021c00b00862f7a00cc05b00ba006402383431db2315a023c5391bba114c6d786f5141e08b46cf83950b06101c0238579027e0afa032c17d1225017629c805d00a6051c4b18c5d024e035202ec965195d016e29c8bdf17c20e542878047028e2fa40da842880b32f7c0298be6805f00bc03240438e660162017c02d0a82002c0178733008601660c0895b130e1ebc1a985c1079614ca021c015190214e46418c850086143c6464043802a320402c833906160dbc0214059872a002c399848b01c605840da8913016204da021c583072a1e8419683d0805b0cec0054027834a0a4c0e383410276162c4d78027128d0046399819103261f64323400d8182016a005c1b90022005409e800d0016069c0c88193005a06ec35b83af085e1342005c00d0016010c4828be4808701a4005c00d0016004400a80a901a2009a016c19103260b240e281d7136d002e016800d00220a6414e836f032e002c10883f9008616ac02c8cb3070632f202cc53512f215bc1188cb6807325e45f0400b80220034231800b005d009e2318027084100b600684630022002c5ef401d995225e4655400d8496003400e802d07a602645ed401d805a007400683d301322f9200ec02d001a0fe40088299053a073c1bd83d3007208440c28059197a152c27d8cbf0572038403d84850039016600883f9007206141e980590a9602645f3405987a6016404c8be880730a740cb829906de00542848c87020632342538038805b004401680d300b900b61258015002200340168299053a0dbc0cb806f030a01ac039ccb712f232f2035c01105320dec14e875b07f208441b781970086067c0d18599015602d4355806b006101be6498979192901ae03580c500b62f8a035c3f90422010c4bc83751c36376c227837880b705f418d872a808701ac0388e1b136637ac4bc870d0e3232fc17081ee805b32140218c86801b00340378cad002200a40168531198633040e5829900ee08c4126805b06ee117c62d836d04de08cc0518c4680df092c00680698022017665a8cbb00870a6410a829c805b0054644400d8496003401680151906010c2a58cab195e0b945504043802201a414e402d80220054021805d005214c414c829d06de)) (q (ReplayFast.packedGroup 5 0x18dc0a98157003a23d2006c07b001e003400481b918a5003603d800f00020c9c28681e50672092c0178161052d002e007802f037e237432580a702d2019c2e182a10e89002603f800f00f60c44004800d0266005c01180130016007c21a8cca804700340048311002e008c00fc00f00f6004c14e8299032e0dbc00582ff086a1dac081801e801701fc0078055053a068c01784e705321b8444281cb00f601f414682cb05d215d400580b705a20132011c00d09ce005c03f8133001e01ec0098cab00fa321c622849b039a32f200bc07f001200342738133001e0004193829d0532065c1b78cb912f232fa006c00900fe003c006801700460d0c0178c2e8047003c0178c2a802f003c017807f002e30840078001064e003422d8311008e0fdc187830d07920d54270800f049600e41c74017801a01040978dc702ba003c125807f077230b2006c00f00f60f14017807b00fe003c004800d021e2fca006c02f17f90026007802f001e24cc00680170046013c00083271852308c0048c270ed60062011c01700fe003c00080491841006e09d813903ba05ac01f401780fe003c03a800f00020c9c03d80170c8a2fd400b8645001a0ad400786e100f62fac00480230ed62fe200bc933068601ec5fd400d80fe01ec03e800d00822fc41948c16801b01fc007807d001a00bc60b400d9266003c000832700fa013c2a68d79182a266c0cb800d1af625e43bd802c801b01fc007826109ee266c0b687e900020c9c014801702ae0e242ad82c70316006c110800c809f01fc0078001009304cc2738002808300bc007403b83ca0a9c28640318652010a009c03101a6004a018c29d01a61b84068803109fe05bc2968159121e0bfa018c1b900920a6414e803b00aa072c0ce8041009a1364027876b05fe1b840d18031059603242ba80b6809f015414c81cb033a06e402480410076013426c835502f1013637c80868077034c0dc80490dc2094419d80d100760a740cb829906de034c0dc8be312f2013c6188659186900ee27f805102de14b4298890f007500f66e389ad0079005e0e4801706150026004804c807b002401e404f8012154a023c0091c35010e63b81b91a2d00b60048140802f078433880168027139c0098002803f003c0028ce10db633b414e82990496065c1b7897919dd002e0e181188013007c004800b008600b429b8d6d000a11c2016c043001600b400f80071ad1010e004802d003e14fc29c80071ae1007e005800f0086069c4cd801e8087002c00485e88017002c01cc1b9001d002e0058039000e2f5a005c047000e002c01cc009001e010c01c804982da09b409c808d04b2) (q (ReplayFast.packedGroup 4 0x3a000c009000201fc00180050041000e000800300fe003c0dc8c788013001c000800300fe0024021831d18f1002603f8001000601f40478c12800300041ee800300f601f4004831d008a003c01b80268013001c000800300fa00240228bd68013003c0048197053900260038003000205dc1ee808100290006005800d000600c40048035001a004c00c80110372065c125800300020a641b78033003600ac1a9801480370a641b78011032e06e412580030302005200cc003001a005e0dc8bd6802706e4006800300262f5a00ac3a718f9004e03f81b9049600340018011032e31f414c836f074e016c04c400d8012001401a400b800e000c03d85fd0372313a004c00300f60024683800519e900260018009000a0052004c00909ce3192004c04b000601f400280431ac600f438580090276083c1cf81ee801300140d28c748007003c000832700f600bc006800300120094282850d001600e400b803b1886004c000832700fa07a46198c19091e308a00bc039001e00bc125807b0032005c65f401980fa306a00bcc4500262f9c2478ca08013003c1258009002e06e464a4017801201fc007802f183a0024001800d001e005c00f83290372323a00bc00f005e307c001c07f001e092c00089330372006c00c800305d205ac3b58239013a) (ReplayFast.packedGroup 0 0x1c001800113bd000e0008de7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32180 : (runProg 6 (evenMask 217) (s32180,get4 s32180 0) p32180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32180 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4932,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1293,Z5742,Z1293,Z1293⟩,⟨(R u98 Z2176 98),(R (R Z6795 u4 4) u18 18),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3048⟩,⟨⟨(R u65 Z449 65),Z5203,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1506 85),Z5865,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2349 48),(R Z6984 u6 6),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u55 Z3228 55)⟩,⟨⟨Z724,Z5389,Z724,Z724⟩,⟨(R u96 Z1656 96),Z6152,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R Z7409 u18 18),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3531⟩,⟨⟨Z1031,Z5584,Z1031,Z1031⟩,⟨Z1959,Z6572,Z1959,Z1959⟩,⟨Z2840,Z7713,Z2840,Z2840⟩,Z3821⟩⟩,⟨⟨⟨Z185,Z5065,Z185,Z185⟩,⟨(R Z1354 u74 74),Z5775,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u75 Z2230 75),(R Z6856 u4 4),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3099⟩,⟨⟨(R u75 Z546 75),Z5258,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1546 96),(R Z5960 u4 4),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),(R Z7011 u6 6),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨Z1797,Z6330,Z1797,Z1797⟩,⟨Z2664,(R Z7499 u18 18),Z2664,Z2664⟩,Z3618⟩,⟨⟨(R u85 Z1125 85),Z5636,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2004,Z6620,Z2004,Z2004⟩,(R u113 Z2937 113),Z3860⟩⟩,⟨⟨⟨Z300,Z5116,Z300,Z300⟩,⟨Z1401,Z5824,Z1401,Z1401⟩,⟨(R u112 Z2275 112),(R Z6894 u6 6),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3131 u57 57)⟩,⟨⟨(R u75 Z599 75),Z5288,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1580 32),(R Z6024 u4 4),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z7034 u6 6),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3394⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5528,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1845 98),(R Z6384 u18 18),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2734,(R Z7540 u18 18),Z2734,Z2734⟩,Z3668⟩,⟨⟨(R u85 Z1188 85),Z5679,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2058 112),Z6682,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2988,Z3878⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5145,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1450 96),Z5847,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2327,(R (R Z6946 u6 6) u18 18),Z2327,Z2327⟩,Z3175⟩,⟨⟨Z660,Z5339,Z660,Z660⟩,⟨(R u32 Z1633 32),(R Z6084 u6 6),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),Z7104,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3460⟩,⟨⟨Z989,Z5562,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),Z6438,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7566 u18 18),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3761⟩,⟨⟨(R u96 Z1242 96),Z5705,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,(R (R Z6725 u4 4) u6 6),Z2113,Z2113⟩,Z3026,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5001,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u81 81),Z5746,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2191,(R (R Z6800 u4 4) u18 18),Z2191,Z2191⟩,Z3052⟩,⟨⟨(R u10 Z471 10),Z5225,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1510 85),Z5869,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2361 48),(R Z6989 u6 6),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3256⟩,⟨⟨(R Z746 u11 11),Z5394,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6293 u18 18),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2628,Z7415,Z2628,Z2628⟩,Z3559⟩,⟨⟨Z1041,Z5594,Z1041,Z1041⟩,⟨(R u98 Z1967 98),Z6584,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2888 u119 119),Z7777,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3828⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5069,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1358 u74 74),Z5782,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u75 Z2235 75),(R Z6861 u4 4),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3105⟩,⟨⟨(R u75 Z551 75),Z5262,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1556 96),(R Z5994 u4 4),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),(R Z7016 u6 6),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5482,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,Z6342,Z1808,Z1808⟩,⟨Z2674,(R Z7516 u18 18),Z2674,Z2674⟩,Z3644⟩,⟨⟨(R u85 Z1129 85),Z5643,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2016,Z6632,Z2016,Z2016⟩,Z2958,Z3864⟩⟩,⟨⟨⟨Z320,Z5126,Z320,Z320⟩,⟨Z1408,Z5828,Z1408,Z1408⟩,⟨(R u112 Z2285 112),(R Z6899 u6 6),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3147⟩,⟨⟨(R Z617 u74 74),Z5298,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6042 u6 6),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),Z7075,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3417⟩,⟨⟨Z967,Z5534,Z967,Z967⟩,⟨Z1854,(R Z6396 u18 18),Z1854,Z1854⟩,⟨Z2750,(R Z7545 u18 18),Z2750,Z2750⟩,Z3677⟩,⟨⟨(R u32 Z1209 32),Z5684,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z6702,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2996 u114 114),Z3884⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5160,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1457 96),Z5853,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R (R Z6952 u6 6) u18 18),Z2335,Z2335⟩,Z3181⟩,⟨⟨(R Z668 u69 69),Z5360,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),(R Z6098 u6 6),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),Z7156,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩,⟨⟨Z1016,Z5569,Z1016,Z1016⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6446,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z2790 55),Z7607,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3765⟩,⟨⟨Z1255,Z5713,Z1255,Z1255⟩,⟨Z2122,(R (R Z6730 u4 4) u6 6),Z2122,Z2122⟩,Z3031,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u10 Z1317 10),Z5750,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R Z2212 u11 11),(R (R Z6805 u4 4) u18 18),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3077⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z5236,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u32 Z1521 32),(R Z5879 u6 6),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R Z7002 u6 6),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3264⟩,⟨⟨(R u75 Z761 75),Z5405,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1765,Z6308,Z1765,Z1765⟩,⟨Z2648,Z7437,Z2648,Z2648⟩,Z3579⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5601,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z6598,Z1977,Z1977⟩,⟨(R u113 Z2921 113),Z7803,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3832⟩⟩,⟨⟨⟨Z287,Z5075,Z287,Z287⟩,⟨Z1375,Z5788,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R Z6871 u4 4),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3113⟩,⟨⟨(R u75 Z558 75),Z5266,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1560 96),(R Z6002 u4 4),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R Z7021 u6 6),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5513,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1813 u97 97),(R Z6358 u18 18),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2678 u114 114),(R Z7531 u18 18),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3651⟩,⟨⟨Z1139,Z5651,Z1139,Z1139⟩,⟨(R Z2027 u119 119),Z6650,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z2967 u50 50) u57 57),Z3869⟩⟩,⟨⟨⟨Z333,Z5135,Z333,Z333⟩,⟨(R u32 Z1426 32),Z5832,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,(R Z6935 u6 6),Z2300,Z2300⟩,(R Z3155 u117 117)⟩,⟨⟨Z628,Z5306,Z628,Z628⟩,⟨(R u96 Z1604 96),(R Z6060 u6 6),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2467 48),(R Z7084 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3436⟩,⟨⟨Z972,Z5543,Z972,Z972⟩,⟨(R u98 Z1859 98),Z6416,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2757 u50 50),(R Z7551 u18 18),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3703⟩,⟨⟨(R u32 Z1219 32),Z5697,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6712,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3005,Z4757⟩⟩,⟨⟨⟨Z392,Z5183,Z392,Z392⟩,⟨(R Z1488 u21 21),Z5857,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2340,(R (R Z6957 u6 6) u18 18),Z2340,Z2340⟩,Z3192⟩,⟨⟨(R u10 Z677 10),Z5368,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1648 96),Z6120,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z7398 u18 18),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩,⟨⟨Z1022,Z5574,Z1022,Z1022⟩,⟨(R (R Z1946 u6 6) u34 34),Z6508,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨(R u55 Z2797 55),Z7626,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3773⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5727,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u97 97),(R Z6782 u4 4),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3035,Z4880⟩⟩⟩,⟨⟨⟨⟨Z173,Z5061,Z173,Z173⟩,⟨Z1338,Z5764,Z1338,Z1338⟩,⟨(R u75 Z2224 75),(R Z6833 u4 4),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3082⟩,⟨⟨(R u75 Z539 75),Z5253,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1532 32),Z5951,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R Z7007 u6 6),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 Z767 75),Z5411,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6322,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7494 u18 18),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3614⟩,⟨⟨(R (R (R Z1116 u6 6) u18 18) u21 21),Z5625,(R (R (R Z1116 u6 6) u18 18) u21 21),(R (R (R Z1116 u6 6) u18 18) u21 21)⟩,⟨(R u55 Z1993 55),Z6606,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u113 Z2930 113),Z3854⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5097,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u75 Z1394 75),Z5814,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2261 48),(R Z6886 u6 6),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3120⟩,⟨⟨(R u75 Z562 75),Z5280,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1576 32),(R Z6012 u4 4),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),(R Z7026 u6 6),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3341⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5520,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1818,(R Z6372 u18 18),Z1818,Z1818⟩,⟨(R u49 Z2687 49),(R Z7536 u18 18),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3660⟩,⟨⟨(R u55 Z1168 55),Z5667,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2045 48),Z6668,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2976,Z3874⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5140,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1440 96),Z5836,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R Z6941 u6 6),Z2313,Z2313⟩,Z3163⟩,⟨⟨Z650,Z5332,Z650,Z650⟩,⟨(R u96 Z1608 96),(R Z6076 u6 6),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R Z7089 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3447⟩,⟨⟨(R Z984 u81 81),Z5558,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1873,Z6426,Z1873,Z1873⟩,⟨Z2776,(R Z7556 u18 18),Z2776,Z2776⟩,Z3756⟩,⟨⟨(R u96 Z1235 96),Z5701,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6720 u4 4) u6 6),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3020 u51 51) u57 57),Z4778⟩⟩,⟨⟨⟨Z405,Z5187,Z405,Z405⟩,⟨(R u85 Z1500 85),Z5861,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2344,(R Z6964 u6 6),Z2344,Z2344⟩,Z3210⟩,⟨⟨(R Z718 u74 74),Z5372,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1652 96),Z6140,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z7404 u18 18),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3514⟩,⟨⟨Z1027,Z5580,Z1027,Z1027⟩,⟨Z1954,Z6524,Z1954,Z1954⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7706,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3810⟩,⟨⟨Z1286,Z5733,Z1286,Z1286⟩,⟨(R u10 Z2146 10),(R Z6790 u4 4),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3043,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4939,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1299,Z5743,Z1299,Z1299⟩,⟨(R u98 Z2179 98),(R (R Z6797 u4 4) u18 18),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3049⟩,⟨⟨(R u65 Z450 65),Z5211,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1507 85),Z5866,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2350 48),(R Z6985 u6 6),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3234⟩,⟨⟨Z738,Z5391,Z738,Z738⟩,⟨(R u96 Z1657 96),Z6160,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R Z7410 u18 18),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3533⟩,⟨⟨Z1036,Z5585,Z1036,Z1036⟩,⟨Z1960,Z6574,Z1960,Z1960⟩,⟨(R u55 Z2841 55),Z7717,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3823⟩⟩,⟨⟨⟨Z186,Z5066,Z186,Z186⟩,⟨Z1355,Z5776,Z1355,Z1355⟩,⟨(R u75 Z2231 75),(R Z6857 u4 4),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3101⟩,⟨⟨(R u75 Z547 75),Z5259,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1547 96),(R (R Z5974 u4 4) u18 18),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),(R Z7013 u6 6),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3318⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5453,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1798,Z6332,Z1798,Z1798⟩,⟨Z2671,(R Z7513 u18 18),Z2671,Z2671⟩,Z3619⟩,⟨⟨(R u85 Z1126 85),Z5637,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2007,Z6622,Z2007,Z2007⟩,(R u113 Z2939 113),Z3861⟩⟩,⟨⟨⟨Z308,Z5120,Z308,Z308⟩,⟨(R u75 Z1402 75),Z5825,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2279 112),(R Z6895 u6 6),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3132⟩,⟨⟨(R u75 Z600 75),Z5289,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1581 32),(R Z6026 u4 4),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R Z7035 u6 6),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3395⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5529,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),(R Z6390 u18 18),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2736,(R Z7541 u18 18),Z2736,Z2736⟩,Z3670⟩,⟨⟨Z1191,Z5681,Z1191,Z1191⟩,⟨(R u112 Z2061 112),Z6684,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2991,Z3879⟩⟩,⟨⟨⟨Z353,Z5146,Z353,Z353⟩,⟨(R u96 Z1451 96),Z5848,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,(R (R Z6948 u6 6) u18 18),Z2329,Z2329⟩,Z3176⟩,⟨⟨Z663,Z5345,Z663,Z663⟩,⟨(R u32 Z1636 32),(R Z6090 u6 6),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2478 112),Z7121,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3462⟩,⟨⟨Z996,Z5563,Z996,Z996⟩,⟨(R (R Z1896 u5 5) u33 33),Z6440,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7579,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3762⟩,⟨⟨(R u96 Z1244 96),Z5706,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2115,(R (R Z6726 u4 4) u6 6),Z2115,Z2115⟩,Z3028,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1305 u81 81),Z5747,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2197,(R (R Z6801 u4 4) u18 18),Z2197,Z2197⟩,Z3054⟩,⟨⟨(R u10 Z472 10),Z5227,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1512 85),Z5870,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2362 48),(R Z6990 u6 6),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3260⟩,⟨⟨(R Z747 u11 11),Z5395,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6294 u18 18),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2645,Z7416,Z2645,Z2645⟩,Z3560⟩,⟨⟨(R u85 Z1070 85),Z5595,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1968 98),Z6590,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2890 u119 119),Z7790,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5070,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1359 u74 74),Z5784,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2236,(R Z6862 u4 4),Z2236,Z2236⟩,Z3107⟩,⟨⟨(R u75 Z554 75),Z5263,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1557 96),(R Z5996 u4 4),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),(R Z7017 u6 6),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5505,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1810,Z6344,Z1810,Z1810⟩,⟨(R Z2675 u114 114),(R Z7517 u18 18),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3645⟩,⟨⟨(R u85 Z1130 85),Z5644,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2018,Z6636,Z2018,Z2018⟩,Z2959,Z3866⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5127,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5829,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R Z6900 u6 6),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3150⟩,⟨⟨Z618,Z5303,Z618,Z618⟩,⟨(R u96 Z1601 96),(R Z6044 u6 6),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),Z7077,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3432⟩,⟨⟨Z968,Z5537,Z968,Z968⟩,⟨(R u98 Z1856 98),(R Z6398 u18 18),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2754,(R Z7546 u18 18),Z2754,Z2754⟩,Z3697⟩,⟨⟨(R u32 Z1215 32),Z5686,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z6704,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2997 u114 114),Z3885⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5164,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1466,Z5854,Z1466,Z1466⟩,⟨Z2336,(R (R Z6953 u6 6) u18 18),Z2336,Z2336⟩,Z3182⟩,⟨⟨(R Z669 u69 69),Z5362,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1645 96),(R Z6100 u6 6),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),Z7157,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3501⟩,⟨⟨Z1017,Z5570,Z1017,Z1017⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6448,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z2791 55),Z7610,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3767⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5720,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2128,(R Z6733 u4 4),Z2128,Z2128⟩,Z3032,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5057,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u10 Z1323 10),Z5751,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨Z2218,(R Z6811 u4 4),Z2218,Z2218⟩,Z3078⟩,⟨⟨(R u10 Z478 10),Z5240,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1522 32),Z5882,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z7003 u6 6),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z762 75),Z5407,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1770,Z6314,Z1770,Z1770⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7490 u18 18),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3589⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5603,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,Z6600,Z1978,Z1978⟩,⟨(R u113 Z2924 113),Z7811,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3842⟩⟩,⟨⟨⟨Z289,Z5077,Z289,Z289⟩,⟨(R Z1385 u11 11),Z5801,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2255 48),(R Z6872 u4 4),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3114⟩,⟨⟨(R u75 Z559 75),Z5267,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1561 96),(R Z6004 u4 4),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),(R Z7022 u6 6),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3335⟩,⟨⟨Z920,Z5514,Z920,Z920⟩,⟨(R Z1814 u97 97),(R Z6360 u18 18),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2680 u114 114),(R Z7532 u18 18),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3654⟩,⟨⟨Z1147,Z5652,Z1147,Z1147⟩,⟨(R Z2028 u119 119),Z6652,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R Z2970 u50 50) u57 57),Z3870⟩⟩,⟨⟨⟨Z343,Z5137,Z343,Z343⟩,⟨(R u32 Z1430 32),Z5833,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2308,(R Z6937 u6 6),Z2308,Z2308⟩,(R Z3156 u117 117)⟩,⟨⟨Z634,Z5307,Z634,Z634⟩,⟨(R u96 Z1605 96),(R Z6066 u6 6),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2468 48),(R Z7086 u18 18),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3437⟩,⟨⟨Z979,Z5547,Z979,Z979⟩,⟨(R u98 Z1860 98),Z6420,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2759 u50 50),(R Z7552 u18 18),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3704⟩,⟨⟨(R u32 Z1221 32),Z5698,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R (R Z6716 u4 4) u6 6),Z2083,Z2083⟩,Z3006,Z4763⟩⟩,⟨⟨⟨Z400,Z5184,Z400,Z400⟩,⟨(R Z1490 u21 21),Z5858,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2341,(R (R Z6958 u6 6) u18 18),Z2341,Z2341⟩,Z3206⟩,⟨⟨(R u10 Z678 10),Z5369,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1649 96),Z6128,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R Z7400 u18 18),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3509⟩,⟨⟨Z1023,Z5576,Z1023,Z1023⟩,⟨(R Z1948 u6 6),Z6512,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u55 Z2801 55),Z7700,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3774⟩,⟨⟨Z1281,Z5729,Z1281,Z1281⟩,⟨(R Z2134 u97 97),(R Z6786 u4 4),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3037,Z4882⟩⟩⟩,⟨⟨⟨⟨Z174,Z5062,Z174,Z174⟩,⟨Z1342,Z5765,Z1342,Z1342⟩,⟨Z2227,(R Z6834 u4 4),Z2227,Z2227⟩,Z3086⟩,⟨⟨(R u75 Z541 75),Z5254,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1533 32),(R (R Z5954 u4 4) u6 6),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7008 u6 6),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 Z768 75),Z5413,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6324,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2659,(R Z7495 u18 18),Z2659,Z2659⟩,Z3615⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5628,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u55 Z1994 55),Z6608,(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R u113 Z2933 113),Z3855⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5100,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u75 Z1398 75),Z5815,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2269 112),(R (R Z6887 u6 6) u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3121⟩,⟨⟨(R u75 Z563 75),Z5284,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1577 32),(R Z6018 u4 4),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),(R Z7028 u6 6),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5522,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1824,(R Z6374 u18 18),Z1824,Z1824⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7537 u18 18),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3663⟩,⟨⟨(R u85 Z1177 85),Z5668,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2047 48),Z6670,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2978,Z3875⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5141,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1444 96),Z5837,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,(R Z6943 u6 6),Z2314,Z2314⟩,Z3164⟩,⟨⟨Z651,Z5334,Z651,Z651⟩,⟨(R u32 Z1628 32),(R Z6078 u6 6),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2474 112),(R Z7093 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3451⟩,⟨⟨(R Z985 u81 81),Z5559,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1879,Z6428,Z1879,Z1879⟩,⟨Z2780,(R Z7559 u18 18),Z2780,Z2780⟩,Z3758⟩,⟨⟨(R u96 Z1236 96),Z5702,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6722 u4 4) u6 6),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3021 u51 51) u57 57),Z4779⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z5189,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u85 Z1501 85),Z5862,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2345,(R Z6965 u6 6),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R Z720 u74 74),Z5374,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1653 96),Z6142,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2603 113),(R Z7405 u18 18),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3515⟩,⟨⟨Z1028,Z5581,Z1028,Z1028⟩,⟨(R u98 Z1955 98),Z6528,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7707,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3813⟩,⟨⟨Z1287,Z5738,Z1287,Z1287⟩,⟨(R u98 Z2164 98),(R Z6791 u4 4),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3045,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z4971,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1301 u81 81),Z5744,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R Z2185 u74 74),(R (R Z6798 u4 4) u18 18),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3050⟩,⟨⟨(R u65 Z452 65),Z5217,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,Z5867,Z1508,Z1508⟩,⟨(R u48 Z2351 48),(R Z6986 u6 6),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3249⟩,⟨⟨Z739,Z5392,Z739,Z739⟩,⟨(R u96 Z1658 96),Z6164,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),Z7412,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3553⟩,⟨⟨Z1037,Z5586,Z1037,Z1037⟩,⟨(R u98 Z1962 98),Z6576,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2866,Z7771,Z2866,Z2866⟩,Z3824⟩⟩,⟨⟨⟨Z187,Z5067,Z187,Z187⟩,⟨(R Z1356 u74 74),Z5778,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2232,(R Z6858 u4 4),Z2232,Z2232⟩,Z3103⟩,⟨⟨(R u75 Z548 75),Z5260,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1548 96),(R Z5978 u4 4),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2401,(R Z7014 u6 6),Z2401,Z2401⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5459,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1799,Z6338,Z1799,Z1799⟩,⟨Z2672,(R Z7514 u18 18),Z2672,Z2672⟩,Z3620⟩,⟨⟨(R u85 Z1127 85),Z5640,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2010,Z6624,Z2010,Z2010⟩,Z2942,Z3862⟩⟩,⟨⟨⟨Z309,Z5122,Z309,Z309⟩,⟨(R u75 Z1403 75),Z5826,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2280 112),(R Z6896 u6 6),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3138⟩,⟨⟨(R u75 Z601 75),Z5291,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1582 32),(R Z6028 u4 4),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),(R Z7036 u6 6),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3397⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5530,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1847 98),(R Z6392 u18 18),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2748,(R Z7543 u18 18),Z2748,Z2748⟩,Z3672⟩,⟨⟨(R Z1199 u119 119),Z5682,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2064 112),Z6686,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2993 u114 114),Z3880⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5147,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u96 Z1452 96),Z5849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R (R Z6950 u6 6) u18 18),Z2332,Z2332⟩,Z3179⟩,⟨⟨(R Z665 u69 69),Z5353,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1642 32),(R Z6092 u6 6),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),Z7145,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3465⟩,⟨⟨(R Z1014 u4 4),Z5564,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6442,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),Z7581,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3763⟩,⟨⟨(R u96 Z1245 96),Z5707,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,(R (R Z6728 u4 4) u6 6),Z2116,Z2116⟩,Z3029,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5028,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1306 u81 81),Z5748,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2200,(R (R Z6803 u4 4) u18 18),Z2200,Z2200⟩,Z3074⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z5231,(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨Z1515,Z5871,Z1515,Z1515⟩,⟨(R u48 Z2363 48),(R Z6991 u6 6),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z748,Z5396,Z748,Z748⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6295 u18 18),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2646,Z7422,Z2646,Z2646⟩,Z3561⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5596,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z1969 98),Z6592,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2891 u119 119),Z7798,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5071,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z6864 u4 4),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3108⟩,⟨⟨(R u75 Z556 75),Z5264,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1558 96),(R Z5998 u4 4),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),(R Z7019 u6 6),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5506,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1811,Z6348,Z1811,Z1811⟩,⟨(R Z2676 u114 114),(R Z7520 u18 18),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3647⟩,⟨⟨(R u85 Z1131 85),Z5648,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2024 u119 119),Z6644,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2962,Z3867⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5132,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5830,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R (R Z6932 u6 6) u18 18),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3152 u117 117)⟩,⟨⟨Z621,Z5304,Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z6052 u6 6),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),Z7080,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3433⟩,⟨⟨Z969,Z5540,Z969,Z969⟩,⟨(R u98 Z1857 98),(R Z6400 u18 18),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2755 u50 50),(R Z7547 u18 18),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3699⟩,⟨⟨(R u32 Z1216 32),Z5692,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z6708,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2998 u114 114),Z3886⟩⟩,⟨⟨⟨Z380,Z5167,Z380,Z380⟩,⟨Z1476,Z5855,Z1476,Z1476⟩,⟨Z2338,(R (R Z6954 u6 6) u18 18),Z2338,Z2338⟩,Z3184⟩,⟨⟨(R Z670 u69 69),Z5363,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1646 96),Z6112,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),Z7160,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3503⟩,⟨⟨Z1018,Z5571,Z1018,Z1018⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6500,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z2795 55),Z7611,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3769⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5724,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2130 u97 97),(R (R Z6734 u4 4) u18 18),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3033,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5058,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u10 Z1326 10),Z5752,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u75 Z2219 75),(R Z6831 u4 4),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3080⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z5242,(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u32 Z1523 32),Z5934,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z7004 u6 6),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z763 75),Z5408,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6316,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7492 u18 18),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3595⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5606,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1989 55),Z6602,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2927 113),Z7817,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3847⟩⟩,⟨⟨⟨Z293,Z5083,Z293,Z293⟩,⟨Z1388,Z5806,Z1388,Z1388⟩,⟨(R u48 Z2259 48),(R Z6873 u4 4),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3115⟩,⟨⟨(R u75 Z560 75),Z5269,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1573 32),(R Z6006 u4 4),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7024 u6 6),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3337⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5518,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1815 u97 97),(R Z6368 u18 18),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7533 u18 18),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3656⟩,⟨⟨Z1148,Z5658,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6656,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z2971 u50 50) u57 57),Z3871⟩⟩,⟨⟨⟨Z345,Z5138,Z345,Z345⟩,⟨(R u32 Z1431 32),Z5834,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,(R Z6938 u6 6),Z2311,Z2311⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5309,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6072 u6 6),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R Z7087 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3439⟩,⟨⟨Z980,Z5548,Z980,Z980⟩,⟨Z1869,Z6422,Z1869,Z1869⟩,⟨Z2774,(R Z7554 u18 18),Z2774,Z2774⟩,Z3706⟩,⟨⟨(R u96 Z1229 96),Z5699,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R (R (R Z6717 u4 4) u6 6) u18 18),Z2084,Z2084⟩,Z3009,Z4773⟩⟩,⟨⟨⟨Z403,Z5185,Z403,Z403⟩,⟨(R u85 Z1497 85),Z5859,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2342,(R Z6962 u6 6),Z2342,Z2342⟩,Z3207⟩,⟨⟨(R Z695 u6 6),Z5370,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1650 96),Z6134,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7402 u18 18),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3510⟩,⟨⟨Z1024,Z5577,Z1024,Z1024⟩,⟨(R (R Z1950 u6 6) u34 34),Z6514,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R u55 Z2802 55),Z7704,(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3793⟩,⟨⟨Z1283,Z5730,Z1283,Z1283⟩,⟨(R Z2135 u97 97),(R Z6787 u4 4),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3041,Z4900⟩⟩⟩,⟨⟨⟨⟨Z177,Z5063,Z177,Z177⟩,⟨Z1348,Z5766,Z1348,Z1348⟩,⟨(R u75 Z2228 75),(R Z6849 u4 4),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3092⟩,⟨⟨(R u75 Z542 75),Z5255,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1534 32),(R (R Z5956 u4 4) u6 6),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R Z7009 u6 6),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z770,Z5414,Z770,Z770⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6326,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2661,(R Z7496 u18 18),Z2661,Z2661⟩,Z3616⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5634,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u55 Z1996 55),Z6612,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u113 Z2934 113),Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5104,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1399,Z5816,Z1399,Z1399⟩,⟨(R u112 Z2273 112),(R Z6892 u6 6),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3125⟩,⟨⟨(R u75 Z564 75),Z5286,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1578 32),(R Z6020 u4 4),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R Z7029 u6 6),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3392⟩,⟨⟨Z936,Z5524,Z936,Z936⟩,⟨(R Z1843 u4 4),(R Z6376 u18 18),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7538 u18 18),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3665⟩,⟨⟨(R u85 Z1185 85),Z5669,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z6672,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2984,Z3876⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5143,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1445 96),Z5844,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,(R Z6944 u6 6),Z2315,Z2315⟩,Z3166⟩,⟨⟨Z654,Z5336,Z654,Z654⟩,⟨(R u32 Z1629 32),(R Z6080 u6 6),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R Z7094 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3452⟩,⟨⟨(R Z986 u81 81),Z5560,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1892 u33 33),Z6430,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7560 u18 18),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3759⟩,⟨⟨(R u96 Z1238 96),Z5703,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6723 u4 4) u6 6),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3023 u51 51) u57 57),Z4816⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z5192,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1502,Z5863,Z1502,Z1502⟩,⟨Z2346,(R Z6966 u6 6),Z2346,Z2346⟩,(R u55 Z3222 55)⟩,⟨⟨Z721,Z5376,Z721,Z721⟩,⟨(R u96 Z1654 96),Z6144,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2604 113),(R Z7406 u18 18),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3527⟩,⟨⟨Z1029,Z5582,Z1029,Z1029⟩,⟨(R u98 Z1956 98),Z6532,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7710,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3816⟩,⟨⟨Z1290,Z5740,Z1290,Z1290⟩,⟨(R u98 Z2167 98),(R Z6792 u4 4),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3046,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4984,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1302 u81 81),Z5745,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2189,(R (R Z6799 u4 4) u18 18),Z2189,Z2189⟩,Z3051⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z5224,(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨(R u85 Z1509 85),Z5868,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2352 48),(R Z6987 u6 6),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3250⟩,⟨⟨Z740,Z5393,Z740,Z740⟩,⟨(R u98 Z1749 98),Z6168,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2626 u119 119),Z7414,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3555⟩,⟨⟨Z1040,Z5589,Z1040,Z1040⟩,⟨(R u98 Z1963 98),Z6580,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2887 u119 119),Z7775,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3827⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5068,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1357 u74 74),Z5779,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u75 Z2233 75),(R Z6860 u4 4),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3104⟩,⟨⟨(R u75 Z550 75),Z5261,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1549 96),(R Z5980 u4 4),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2402 48),(R Z7015 u6 6),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1801,Z6340,Z1801,Z1801⟩,⟨Z2673,(R Z7515 u18 18),Z2673,Z2673⟩,Z3642⟩,⟨⟨(R u85 Z1128 85),Z5641,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2014,Z6628,Z2014,Z2014⟩,Z2946,Z3863⟩⟩,⟨⟨⟨Z310,Z5123,Z310,Z310⟩,⟨(R u75 Z1406 75),Z5827,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2281 112),(R Z6898 u6 6),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3141⟩,⟨⟨Z611,Z5293,Z611,Z611⟩,⟨(R u96 Z1599 96),(R Z6032 u6 6),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2456 48),(R Z7068 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3399⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5531,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1848 98),(R Z6394 u18 18),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,(R Z7544 u18 18),Z2749,Z2749⟩,Z3675⟩,⟨⟨(R u32 Z1203 32),Z5683,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),Z6688,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2994 u114 114),Z3881⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5152,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R (R Z6951 u6 6) u18 18),Z2333,Z2333⟩,Z3180⟩,⟨⟨(R Z666 u69 69),Z5359,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1643 96),(R Z6096 u6 6),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),Z7151,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3467⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5565,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1899,Z6444,Z1899,Z1899⟩,⟨(R u55 Z2789 55),Z7605,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3764⟩,⟨⟨Z1254,Z5712,Z1254,Z1254⟩,⟨Z2121,(R (R Z6729 u4 4) u6 6),Z2121,Z2121⟩,Z3030,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5749,Z1307,Z1307⟩,⟨Z2203,(R (R Z6804 u4 4) u18 18),Z2203,Z2203⟩,Z3075⟩,⟨⟨(R u10 Z475 10),Z5234,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1520 32),Z5872,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R Z7001 u6 6),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z749 u11 11),Z5404,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6300,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2647,Z7436,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5597,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1974,Z6596,Z1974,Z1974⟩,⟨Z2892,Z7801,Z2892,Z2892⟩,Z3831⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5072,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1371,Z5787,Z1371,Z1371⟩,⟨(R u48 Z2249 48),(R Z6868 u4 4),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3109⟩,⟨⟨(R u75 Z557 75),Z5265,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1559 96),(R Z6000 u4 4),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),(R Z7020 u6 6),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5508,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1812 u97 97),(R Z6352 u18 18),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2677 u114 114),(R Z7521 u18 18),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3649⟩,⟨⟨Z1134,Z5649,Z1134,Z1134⟩,⟨Z2025,Z6648,Z2025,Z2025⟩,Z2965,Z3868⟩⟩,⟨⟨⟨Z332,Z5133,Z332,Z332⟩,⟨(R u32 Z1425 32),Z5831,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z6933 u6 6),Z2295,Z2295⟩,(R Z3153 u117 117)⟩,⟨⟨Z622,Z5305,Z622,Z622⟩,⟨(R u96 Z1603 96),(R Z6058 u6 6),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),(R Z7082 u18 18),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3434⟩,⟨⟨Z971,Z5541,Z971,Z971⟩,⟨(R u98 Z1858 98),Z6408,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2756 u50 50),(R Z7550 u18 18),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3701⟩,⟨⟨(R u32 Z1218 32),Z5694,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z6710,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2999,Z4751⟩⟩,⟨⟨⟨Z386,Z5173,Z386,Z386⟩,⟨Z1485,Z5856,Z1485,Z1485⟩,⟨Z2339,(R (R Z6956 u6 6) u18 18),Z2339,Z2339⟩,Z3189⟩,⟨⟨Z671,Z5365,Z671,Z671⟩,⟨(R u96 Z1647 96),Z6118,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),Z7164,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3505⟩,⟨⟨Z1019,Z5573,Z1019,Z1019⟩,⟨Z1924,Z6504,Z1924,Z1924⟩,⟨(R u55 Z2796 55),Z7617,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3771⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5726,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u97 97),(R (R Z6779 u4 4) u18 18),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3034,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5060,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z5760,Z1335,Z1335⟩,⟨Z2223,(R Z6832 u4 4),Z2223,Z2223⟩,Z3081⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z5247,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u32 Z1531 32),Z5943,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z7006 u6 6),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z766,Z5410,Z766,Z766⟩,⟨(R (R Z1787 u3 3) u33 33),Z6320,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7493 u18 18),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3613⟩,⟨⟨Z1095,Z5624,Z1095,Z1095⟩,⟨Z1990,Z6604,Z1990,Z1990⟩,⟨(R u113 Z2928 113),Z7826,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5091,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u75 Z1389 75),Z5813,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2260 48),(R Z6877 u4 4),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3119⟩,⟨⟨(R u75 Z561 75),Z5272,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1575 32),(R Z6008 u4 4),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),(R Z7025 u6 6),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3339⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5519,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1817 u97 97),(R Z6370 u18 18),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2686 49),(R Z7534 u18 18),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3658⟩,⟨⟨(R u55 Z1167 55),Z5661,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2044 48),Z6664,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2975,Z3873⟩⟩,⟨⟨⟨Z346,Z5139,Z346,Z346⟩,⟨(R u32 Z1432 32),Z5835,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R Z6940 u6 6),Z2312,Z2312⟩,Z3158⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5330,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R Z6074 u6 6),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R Z7088 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3446⟩,⟨⟨(R Z983 u81 81),Z5550,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨Z2775,(R Z7555 u18 18),Z2775,Z2775⟩,Z3724⟩,⟨⟨(R u96 Z1232 96),Z5700,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6718 u4 4) u6 6),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3018,Z4774⟩⟩,⟨⟨⟨Z404,Z5186,Z404,Z404⟩,⟨Z1499,Z5860,Z1499,Z1499⟩,⟨Z2343,(R Z6963 u6 6),Z2343,Z2343⟩,Z3208⟩,⟨⟨Z706,Z5371,Z706,Z706⟩,⟨(R u96 Z1651 96),Z6136,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2512 113),(R Z7403 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3512⟩,⟨⟨Z1025,Z5579,Z1025,Z1025⟩,⟨(R u98 Z1951 98),Z6516,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u55 Z2807 55),Z7705,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3794⟩,⟨⟨Z1284,Z5731,Z1284,Z1284⟩,⟨Z2136,(R Z6788 u4 4),Z2136,Z2136⟩,Z3042,Z4903⟩⟩⟩,⟨⟨⟨⟨Z184,Z5064,Z184,Z184⟩,⟨Z1351,Z5767,Z1351,Z1351⟩,⟨Z2229,(R Z6855 u4 4),Z2229,Z2229⟩,Z3093⟩,⟨⟨(R u75 Z545 75),Z5257,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),(R Z5958 u4 4),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),(R Z7010 u6 6),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z774,Z5416,Z774,Z774⟩,⟨Z1796,Z6328,Z1796,Z1796⟩,⟨Z2662,(R Z7498 u18 18),Z2662,Z2662⟩,Z3617⟩,⟨⟨(R u85 Z1122 85),Z5635,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1997 55),Z6618,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R u113 Z2936 113),Z3859⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5110,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u75 Z1400 75),Z5823,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2274 112),(R Z6893 u6 6),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5287,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1579 32),(R Z6022 u4 4),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z7030 u6 6),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3393⟩,⟨⟨Z941,Z5526,Z941,Z941⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z6380 u18 18),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u49 Z2698 49),(R Z7539 u18 18),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3666⟩,⟨⟨(R u85 Z1186 85),Z5671,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z6680,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2985,Z3877⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5144,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),Z5845,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2326,(R Z6945 u6 6),Z2326,Z2326⟩,Z3167⟩,⟨⟨Z656,Z5337,Z656,Z656⟩,⟨(R u32 Z1632 32),(R Z6082 u6 6),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),Z7100,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩,⟨⟨(R Z988 u81 81),Z5561,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6432,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7564 u18 18),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3760⟩,⟨⟨(R u96 Z1241 96),Z5704,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z6724 u4 4) u6 6),Z2110,Z2110⟩,(R (R Z3025 u51 51) u57 57),Z4822⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z5197,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u85 Z1503 85),Z5864,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2347,(R Z6983 u6 6),Z2347,Z2347⟩,Z3224⟩,⟨⟨(R Z723 u74 74),Z5381,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1655 96),Z6148,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2605 113),(R Z7408 u18 18),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩,⟨⟨Z1030,Z5583,Z1030,Z1030⟩,⟨(R u98 Z1957 98),Z6570,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7711,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3820⟩,⟨⟨Z1292,Z5741,Z1292,Z1292⟩,⟨(R u98 Z2170 98),(R (R Z6793 u4 4) u18 18),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3047,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32180 ok32180)
