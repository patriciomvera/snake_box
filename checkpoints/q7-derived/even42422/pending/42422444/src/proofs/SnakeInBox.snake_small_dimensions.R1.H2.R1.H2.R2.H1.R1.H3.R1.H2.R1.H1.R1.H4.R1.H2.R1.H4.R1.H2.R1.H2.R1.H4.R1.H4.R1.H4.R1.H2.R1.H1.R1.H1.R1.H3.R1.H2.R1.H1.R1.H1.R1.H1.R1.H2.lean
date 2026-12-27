import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s13071 : Store4 := (node (node (node (node (node (lf 1204363) (lf 17114325167) (lf 1135041812513849524) (lf 76970511974412)) (node (lf 7674638256168252833928) (lf 43435743043599) (lf 3408153) (lf 2818883606)) (node (lf 270367) (lf 1108007568621101266) (lf 3187075) (lf 135247849472038)) (node (lf 16443187381) (lf 17114587351) (lf 5829855753602429288464) (lf 1108019656671526982))) (node (node (lf 40134926016521) (lf 46734412161093) (lf 9445854497302812360888) (lf 693632412638461966)) (node (lf 954862087250813074) (lf 5436448785) (lf 3326251) (lf 134148203560982)) (node (lf 1384489) (lf 14564368537) (lf 963877532305375248) (lf 1044950569250865190)) (node (lf 3825655849) (lf 1982658) (lf 7822338307344378200092) (lf 3825655849))) (node (node (lf 1155085) (lf 57729259970569) (lf 14020102025499227422780) (lf 1107963581578133518)) (node (lf 972878685320454280) (lf 8043744303020015894674) (lf 3342661) (lf 1126010965704917014)) (node (lf 11879686285) (lf 138003407855771) (lf 954870334661230632) (lf 135247849635882)) (node (lf 67623924949019) (lf 16980222125) (lf 10805100582) (lf 67623924949019))) (node (node (lf 43432789811215) (lf 981896882577490058) (lf 1056889) (lf 1098959680723795988)) (node (lf 86322065875085) (lf 119311307415701) (lf 3162467) (lf 882790193923768346)) (node (lf 11879702701) (lf 14832804045) (lf 954873085252239432) (lf 137447141326898)) (node (lf 16980091061) (lf 16846332147) (lf 74771488718856) (lf 16980091061)))) (node (node (node (lf 188425) (lf 96718788214909369626001440) (lf 1684412239320891446) (lf 666610813532012558)) (node (lf 115459056894099) (lf 114912858300559) (lf 3522841) (lf 111055640772630)) (node (lf 1319071) (lf 135254830145746) (lf 3375485) (lf 1107993268392067110)) (node (lf 1098981675520925844) (lf 17114587295) (lf 6715317487938654404632) (lf 9224471030620763357266))) (node (node (lf 110512261177481) (lf 178126521466949) (lf 2056315) (lf 78070023536654)) (node (lf 47830836387863) (lf 16174948559) (lf 3277107) (lf 107756837699606)) (node (lf 15637815465) (lf 1794139) (lf 954870333587488792) (lf 1126015363751493670)) (node (lf 12416639145) (lf 132506789159081) (lf 7600878300367170224158) (lf 12416639145))) (node (node (lf 1207006484530167821) (lf 119310502109321) (lf 2089087) (lf 81367216078868)) (node (lf 1270064576834273307) (lf 1744981) (lf 3260747) (lf 84665214222362)) (node (lf 1417357) (lf 6241869909) (lf 963877534318641198) (lf 1098989367538040874)) (node (lf 104466222637210) (lf 16913105068) (lf 639585917232857096) (lf 104466222637210))) (node (node (lf 927828394321764490) (lf 114912724082885) (lf 2105585) (lf 909808493555925012)) (node (lf 6936696433977169445004) (lf 134704470204565) (lf 3309923) (lf 1125984577425653786)) (node (lf 11879686289) (lf 1826911) (lf 963882483530252364) (lf 1098986069003124804)) (node (lf 1564735) (lf 16846315731) (lf 909801896486158344) (lf 1564735)))) (node (node (node (lf 319503) (lf 1548473) (lf 1144050661371822262) (lf 78068681195534)) (node (lf 1243039680132481045) (lf 131406606491791) (lf 3359007) (lf 134148203528214)) (node (lf 12148121769) (lf 5973385289) (lf 3383707) (lf 127550328717350)) (node (lf 65424633258007) (lf 1827033) (lf 9297870665461944008728) (lf 65424633258007))) (node (node (lf 109962438246537) (lf 116561924366530) (lf 13946306040904549089338) (lf 1125977980355887118)) (node (lf 47832447049751) (lf 16174948553) (lf 3359031) (lf 111055641034774)) (node (lf 1044936280432255112) (lf 67626072629275) (lf 900827138327379996) (lf 137447141163050)) (node (lf 12416524441) (lf 8255299691) (lf 81366410862612) (lf 12416524441))) (node (node (lf 112711552966797) (lf 50033081294923) (lf 140204578824415) (lf 945837291111366676)) (node (lf 6862900449933387776138) (lf 64327135043605) (lf 3277139) (lf 909811792090546202)) (node (lf 131403519221903) (lf 6241820701) (lf 1135014320695902262) (lf 107756837699634)) (node (lf 4094124061) (lf 139654084813006) (lf 882780298318888968) (lf 4094124061))) (node (node (lf 82208726765350394861289480) (lf 14027432133) (lf 3178765) (lf 84664945688598)) (node (lf 8117414157133615890572) (lf 9002984002601856041108) (lf 3482023) (lf 1071941381092065306)) (node (lf 16174686353) (lf 8523604047) (lf 963886881576763476) (lf 1044946171204288582)) (node (lf 12819325111) (lf 1675407239156768852) (lf 76970511745036) (lf 12819325111)))) (node (node (node (lf 581671) (lf 1614019) (lf 66528440393833) (lf 945833992576483342)) (node (lf 117110136316053) (lf 1071978770998050958) (lf 3506473) (lf 4697964566)) (node (lf 30239724216359) (lf 14564384969) (lf 878294295977984016) (lf 137447141326886)) (node (lf 16510288055) (lf 1777873) (lf 7600878297068635340824) (lf 16510288055))) (node (node (lf 13624254603) (lf 1468220762757857351) (lf 1135045111048782010) (lf 945833992576876558)) (node (lf 84628054252200188107210760) (lf 185823237144659) (lf 3522881) (lf 134148203790358)) (node (lf 1342130966965370923) (lf 122610245066907) (lf 927848736225869854) (lf 111055641034794)) (node (lf 33539064487979) (lf 8255266859) (lf 10805100566) (lf 33539064487979))) (node (node (lf 918828892453707914) (lf 1486246157188972619) (lf 9445881521099734106334) (lf 81367216209940)) (node (lf 1286173) (lf 121510330785941) (lf 3318163) (lf 1107970178647638042)) (node (lf 3288719405) (lf 14832853205) (lf 954870335869190202) (lf 127550328717362)) (node (lf 12685107373) (lf 16175194289) (lf 945830694041731080) (lf 12685107373))) (node (node (lf 114908697059469) (lf 13758931085) (lf 3178773) (lf 909811792090447894)) (node (lf 122606218076303) (lf 65426781003847) (lf 3252619) (lf 115454224187430)) (node (lf 1482805) (lf 14967070927) (lf 981902379597906006) (lf 1126010965704917062)) (node (lf 12819292335) (lf 139104664330421) (lf 945832893064986636) (lf 12819292335))))) (node (node (node (node (lf 1597579) (lf 17114325151) (lf 1135043461982617780) (lf 1107962482066505740)) (node (lf 10403094675) (lf 61028197556239) (lf 3424537) (lf 3355754518)) (node (lf 270365) (lf 122060287959250) (lf 3219847) (lf 107756837699622)) (node (lf 12685058197) (lf 14967038111) (lf 6420151563962208682000) (lf 1126034055449444422))) (node (node (lf 40134926082057) (lf 1459212463857270853) (lf 9445854497302812229816) (lf 78070023503886)) (node (lf 954862087519248530) (lf 5436416017) (lf 3359023) (lf 137447141097494)) (node (lf 10920724719606218145800) (lf 16711885001) (lf 1135014318145765392) (lf 1071972167417741350)) (node (lf 3825655833) (lf 1908841) (lf 9298077833243826683932) (lf 3825655833))) (node (node (lf 42333143965709) (lf 128107132035269) (lf 16980599029) (lf 1125977980356050958)) (node (lf 1269787) (lf 8929188018558074372242) (lf 3293511) (lf 1098993765584617494)) (node (lf 1450157) (lf 138003407790235) (lf 1135014319756378152) (lf 137447141326890)) (node (lf 67623924883483) (lf 16913400012) (lf 17247551526) (lf 67623924883483))) (node (node (lf 43433863553039) (lf 981897982089117834) (lf 2105599) (lf 81368558485524)) (node (lf 121506572230805) (lf 134704738771093) (lf 3195235) (lf 84667093368858)) (node (lf 11879702697) (lf 16980353237) (lf 963880284506996808) (lf 1126010965704917042)) (node (lf 12684992669) (lf 16443662547) (lf 945830694041829384) (lf 12684992669)))) (node (node (node (lf 319497) (lf 1564861) (lf 140204444672215) (lf 666610814874189838)) (node (lf 1220629) (lf 131406606491851) (lf 3244315) (lf 115454224154646)) (node (lf 1319069) (lf 5973401685) (lf 3391869) (lf 1126007667169984550)) (node (lf 31339772796967) (lf 1056857) (lf 6420178589958019465240) (lf 31339772796967))) (node (node (lf 110512261243017) (lf 954875284611965122) (lf 68727732002875) (lf 882783596854001678)) (node (lf 47832447000599) (lf 14027432137) (lf 3309875) (lf 945863679390810134)) (node (lf 12416524425) (lf 67626072694859) (lf 963877532842246168) (lf 107756703334442)) (node (lf 12416622761) (lf 136904835670185) (lf 9297978755151535980574) (lf 12416622761))) (node (node (lf 112710479093899) (lf 128106595131529) (lf 140204578889967) (lf 882786895388655636)) (node (lf 1270064576834289691) (lf 64327135158341) (lf 3293515) (lf 84665751093274)) (node (lf 1433647) (lf 6241869853) (lf 1135014320159031342) (lf 1126010965704917034)) (node (lf 137451705696443) (lf 1957999) (lf 639585918575034376) (lf 137451705696443))) (node (node (lf 927837190414786698) (lf 121509793849541) (lf 3252619) (lf 945837291111759892)) (node (lf 8117288054694580748428) (lf 9003002018649834406084) (lf 3342691) (lf 9224254827052323602458)) (node (lf 16174686381) (lf 6376087631) (lf 981896882039767116) (lf 1126007667170000964)) (node (lf 4228309039) (lf 1126035163149394130) (lf 666609713215078412) (lf 4228309039)))) (node (node (node (lf 581647) (lf 1548465) (lf 1144050661371592886) (lf 882783596853772302)) (node (lf 1243039680132513813) (lf 1071978771065200842) (lf 3227943) (lf 135247849373718)) (node (lf 1409192) (lf 5973286937) (lf 878285499884830736) (lf 130849266253862)) (node (lf 93696104730989123407757334) (lf 1827025) (lf 9371657641756916432920) (lf 93696104730989123407757334))) (node (node (lf 109962438312073) (lf 5302198343) (lf 1144052860663513306) (lf 882783596988366862)) (node (lf 5838921751) (lf 14027399313) (lf 3350935) (lf 115454224416790)) (node (lf 32438747504683) (lf 121510733439179) (lf 963877533110681628) (lf 107756837699626)) (node (lf 16711622825) (lf 7449960523) (lf 81372517810196) (lf 16711622825))) (node (node (lf 774704907479523466) (lf 58829979623499) (lf 140204578824383) (lf 1098959680723664916)) (node (lf 8043492070650799079562) (lf 102762974726248130400518164) (lf 3293523) (lf 945840589646381082)) (node (lf 131404458745999) (lf 8389369933) (lf 900827140340645946) (lf 1126007667169984562)) (node (lf 8389107771) (lf 139654084812974) (lf 74771488489480) (lf 8389107771))) (node (node (lf 82209907429036952849055752) (lf 114912724033677) (lf 3326221) (lf 84665214124054)) (node (lf 17044242358287) (lf 9003002017000365523092) (lf 3178869) (lf 1125984577425817626)) (node (lf 168228903354419) (lf 6375989279) (lf 981901280086278228) (lf 1071967769371164742)) (node (lf 12819325103) (lf 1675405039931916340) (lf 76969169698828) (lf 12819325103)))) (node (node (node (lf 1122313) (lf 1663171) (lf 136905775554793) (lf 1071934784021905422)) (node (lf 117110136348821) (lf 5436465229) (lf 3244331) (lf 111055640805398)) (node (lf 3691323431) (lf 16711885015) (lf 878301992559493136) (lf 945866977925742630)) (node (lf 16510337207) (lf 9445732885817342951584) (lf 9297978751853001097240) (lf 16510337207))) (node (node (lf 10403045515) (lf 1646665) (lf 1144052310303523002) (lf 1044913185855422478)) (node (lf 84628054252200188107194376) (lf 185823505580115) (lf 3178821) (lf 135247849635862)) (node (lf 1417261) (lf 138003676356811) (lf 963877533244899358) (lf 115454224416810)) (node (lf 34638576115755) (lf 7181262891) (lf 17247551510) (lf 34638576115755))) (node (node (lf 918828892453732493) (lf 120410416455883) (lf 9445881518900173848766) (lf 882786895388786708)) (node (lf 15944730714125) (lf 134704470319301) (lf 3408225) (lf 1125984577425555482)) (node (lf 3288719401) (lf 14832853197) (lf 963877535123947578) (lf 130849266253874)) (node (lf 12685107357) (lf 16175145169) (lf 1107960283042988040) (lf 12685107357))) (node (node (lf 114908697043081) (lf 14832738445) (lf 3293461) (lf 1098962979258581014)) (node (lf 122608365592719) (lf 47834326425623) (lf 3277175) (lf 107756703334438)) (node (lf 64324987412501) (lf 17114587355) (lf 1135024766928781398) (lf 1071972167417741382)) (node (lf 12819292319) (lf 1135043461982863572) (lf 1107962482066243596) (lf 12819292319))))) (node (node (node (node (lf 1597587) (lf 9371806279240076607646) (lf 69826975031351) (lf 1125976880844423180)) (node (lf 14161191059) (lf 61028197523471) (lf 3473689) (lf 107756703236118)) (node (lf 270361) (lf 135254427492562) (lf 3244411) (lf 945863679390810150)) (node (lf 16443220149) (lf 17114587343) (lf 7600743184681767469072) (lf 9224317903835385970762))) (node (node (lf 92919001391241) (lf 178125984563269) (lf 9445854497302006923448) (lf 945833992576614414)) (node (lf 954862087519273109) (lf 14027448525) (lf 3162419) (lf 4698030102)) (node (lf 10920940896786848227336) (lf 14564270233) (lf 878304192119652376) (lf 1098993765584617510)) (node (lf 3825541145) (lf 136905372803273) (lf 9298113862040845713436) (lf 3825541145))) (node (node (lf 1206988891270283277) (lf 114912455598217) (lf 139105067245789) (lf 81366410772500)) (node (lf 32437673631771) (lf 8929206032956583854226) (lf 3162443) (lf 1126015363751493654)) (node (lf 12684992653) (lf 9224371956933029675210) (lf 954870334929666092) (lf 945866977925742634)) (node (lf 138001394393243) (lf 16913399980) (lf 135248588226630) (lf 138001394393243))) (node (node (lf 43433863667727) (lf 1679437) (lf 2105597) (lf 945837291111596052)) (node (lf 121508719730843) (lf 134705007206597) (lf 3228003) (lf 945840589646479386)) (node (lf 11879702673) (lf 14832738461) (lf 981894683016511560) (lf 909834881834991684)) (node (lf 16980091053) (lf 16846348531) (lf 1071931485487251464) (lf 16980091053)))) (node (node (node (lf 581641) (lf 1564857) (lf 140204444672183) (lf 78067875889166)) (node (lf 46731190542357) (lf 122609439694991) (lf 3293467) (lf 127550328455190)) (node (lf 1319065) (lf 5973401673) (lf 3416479) (lf 111055641034790)) (node (lf 30239992635415) (lf 106390194915959185433296928) (lf 7379409281792660979736) (lf 30239992635415))) (node (node (lf 92369178460297) (lf 112163609419970) (lf 69827243499579) (lf 78070023602190)) (node (lf 3691241495) (lf 16174948557) (lf 3326259) (lf 1098986069003108374)) (node (lf 15637881001) (lf 50033349713947) (lf 1135014318682636312) (lf 4698030122)) (node (lf 12416622745) (lf 136355549880488) (lf 9150548930943806783542) (lf 12416622745))) (node (node (lf 95118293082253) (lf 1044953874766045380) (lf 140204578889951) (lf 81368558256148)) (node (lf 120407060603027) (lf 46734814781461) (lf 3162451) (lf 882790193923670042)) (node (lf 61026049810471) (lf 6241820749) (lf 900827140072210486) (lf 1126015363751493674)) (node (lf 137451571470490) (lf 13503584176538449985582) (lf 74769341005832) (lf 137451571470490))) (node (node (lf 927837191354318991) (lf 13758980293) (lf 3350935) (lf 1071938082557181972)) (node (lf 8117414157133615939732) (lf 8117540287063797563540) (lf 3244399) (lf 909811792090808346)) (node (lf 11879653521) (lf 6376054863) (lf 1135019269370642508) (lf 9224281871739832057924)) (node (lf 4228243487) (lf 2007157) (lf 76968364261388) (lf 4228243487)))) (node (node (node (lf 319511) (lf 1515697) (lf 1144050111280234678) (lf 78070023372814)) (node (lf 99516339626131) (lf 999913480378728590) (lf 3260711) (lf 137447141064726)) (node (lf 1474728) (lf 8120901657) (lf 878287698908119056) (lf 134148203790374)) (node (lf 12752191671) (lf 1810649) (lf 7600842268271616311320) (lf 12752191671))) (node (node (lf 9597722763) (lf 5839069255) (lf 1144052860663513274) (lf 9224254820455253835790)) (node (lf 1253401) (lf 16174948497) (lf 3408193) (lf 127550328717334)) (node (lf 1342130966160048171) (lf 138003542139035) (lf 1135014318951071772) (lf 945863679390810154)) (node (lf 16711622809) (lf 7449960491) (lf 10804838422) (lf 16711622809))) (node (node (lf 918820095555379338) (lf 1486246156383649867) (lf 140204578693311) (lf 1107966880112623636)) (node (lf 8043618171440365453450) (lf 119311307530437) (lf 3342675) (lf 1044919782924927002)) (node (lf 104465417232526) (lf 6241755165) (lf 918841538850160698) (lf 111055641034802)) (node (lf 8389107741) (lf 139654017433774) (lf 693629114103578632) (lf 8389107741))) (node (node (lf 79724190736521) (lf 14027432077) (lf 3375377) (lf 882790193923571734)) (node (lf 86441664369572614550765582) (lf 9003002018649834291348) (lf 3277173) (lf 3355787302)) (node (lf 168229171789875) (lf 8523603999) (lf 1117009268907638868) (lf 1098989367538040902)) (node (lf 12819325087) (lf 1675407238955171892) (lf 882782497342275596) (lf 12819325087)))) (node (node (node (lf 22541666230281) (lf 1728707) (lf 136905775554777) (lf 1125977980355657742)) (node (lf 810733705035423890) (lf 5436465225) (lf 3260715) (lf 115454224187414)) (node (lf 3691372583) (lf 14564368585) (lf 900827137522073616) (lf 1071967769371164710)) (node (lf 1515577) (lf 2900074) (lf 9371765728147973521432) (lf 1515577))) (node (node (lf 13624270987) (lf 57729259987013) (lf 2072701) (lf 1071934784022298638)) (node (lf 828750302635262088) (lf 185823505596499) (lf 3260741) (lf 137447141326870)) (node (lf 26941055131661) (lf 138003407855819) (lf 878297596123529256) (lf 127550328717354)) (node (lf 32439015923739) (lf 16980517069) (lf 84667093229594) (lf 32439015923739))) (node (node (lf 1171471) (lf 981897982156300482) (lf 1056895) (lf 81368558387220)) (node (lf 85837127663781805736280084) (lf 117112149942421) (lf 3514795) (lf 882790193923702810)) (node (lf 3288719377) (lf 16980353243) (lf 981891933633462330) (lf 134148203790386)) (node (lf 12685058221) (lf 9445818464106941382832) (lf 74771488653320) (lf 12685058221))) (node (node (lf 7674638256168252850316) (lf 8117504253868195217548) (lf 3326229) (lf 1107970178647539734)) (node (lf 999903581619609754) (lf 65426781003799) (lf 3309943) (lf 4698030118)) (node (lf 11363716799950966136852) (lf 14967070879) (lf 1144031966183538774) (lf 1108000964973576262)) (node (lf 17114325175) (lf 1135043461982863540) (lf 945832893065019404) (lf 17114325175))))) (node (node (node (node (lf 13020315786) (lf 1056817) (lf 1684415537923153974) (lf 9224470992137856385036)) (node (lf 14161240211) (lf 131405666967755) (lf 3490073) (lf 4697931798)) (node (lf 270353) (lf 135254830153943) (lf 3277179) (lf 1098986069003108390)) (node (lf 16443154581) (lf 14966972575) (lf 5829873772398985314328) (lf 9224444004624952574026))) (node (node (lf 110511187435657) (lf 178126521434181) (lf 9445854496202495295672) (lf 1125977980355788814)) (node (lf 30238650343447) (lf 14027448521) (lf 3227955) (lf 111055640870934)) (node (lf 11879653513) (lf 16711884953) (lf 900827138058944536) (lf 1108000964973576230)) (node (lf 12416639157) (lf 136905372803241) (lf 7379517371482252951582) (lf 12416639157))) (node (node (lf 1207006484530069517) (lf 128107668906181) (lf 9445872513900345000124) (lf 81366679207956)) (node (lf 50031738724379) (lf 8929206034056095482002) (lf 3244363) (lf 1126034055449444374)) (node (lf 1548461) (lf 8191345281055680184474) (lf 954870335063883822) (lf 1071967769371164714)) (node (lf 138001528610971) (lf 16107798700) (lf 639585915353808904) (lf 138001528610971))) (node (node (lf 783713206245908618) (lf 42336231399437) (lf 2105593) (lf 882786895523250196)) (node (lf 121506572181645) (lf 121510330671253) (lf 3260771) (lf 1098962979258777626)) (node (lf 11879686313) (lf 16980353181) (lf 1135017070347386952) (lf 945863679390826564)) (node (lf 16980091037) (lf 16577880275) (lf 1125974681821003784) (lf 16980091037)))) (node (node (node (lf 188431) (lf 1564849) (lf 1144050661371822294) (lf 78068144324622)) (node (lf 46732801187861) (lf 131405532717199) (lf 3391773) (lf 130849265991702)) (node (lf 1319057) (lf 5973401625) (lf 3441021) (lf 115454224416806)) (node (lf 65424633258023) (lf 1827037) (lf 7600770210677578252312) (lf 65424633258023))) (node (node (lf 109961364504713) (lf 116561655931074) (lf 13946297033705294348346) (lf 945833992576712718)) (node (lf 5838725143) (lf 14027432081) (lf 3391797) (lf 1126007667169984534)) (node (lf 15637749897) (lf 67626072694811) (lf 878304192388087836) (lf 111055640870954)) (node (lf 16711622837) (lf 131957033337000) (lf 9298113888429124780108) (lf 16711622837))) (node (node (lf 112711552868493) (lf 1044953874766045320) (lf 140204578889919) (lf 909808493555531796)) (node (lf 120409073901723) (lf 64327135158293) (lf 3227987) (lf 84667093270554)) (node (lf 91277957943850287122137102) (lf 8389369941) (lf 963877534855512118) (lf 1126030756914511914)) (node (lf 137451705688218) (lf 140203907735759) (lf 74770146312200) (lf 137451705688218))) (node (node (lf 927837191354310794) (lf 13758980237) (lf 3547567) (lf 1107966880113016852)) (node (lf 8117414157133615939724) (lf 9003002018649834406036) (lf 3285391) (lf 945840589646643226)) (node (lf 16174686377) (lf 6376054815) (lf 963883583041880142) (lf 945866977925742662)) (node (lf 8523341871) (lf 68727329169461) (lf 76968632696844) (lf 8523341871)))) (node (node (node (lf 581655) (lf 9445588753034933305504) (lf 2039929) (lf 909805195020648462)) (node (lf 117108525703317) (lf 1071971074416656526) (lf 3457321) (lf 107756703268886)) (node (lf 1474732) (lf 14564384981) (lf 878288798419763216) (lf 135247849635878)) (node (lf 135252682408119) (lf 1810641) (lf 7379517368183718068248) (lf 135252682408119))) (node (node (lf 10403029131) (lf 5839118407) (lf 1144052860663316666) (lf 909805195021041678)) (node (lf 84628054252200188107210772) (lf 1728595) (lf 3473729) (lf 130849266253846)) (node (lf 1342130966965354539) (lf 122610245066955) (lf 878294296917508126) (lf 1126007667169984554)) (node (lf 1531963) (lf 8255266891) (lf 17247289366) (lf 1531963))) (node (node (lf 918828891648401546) (lf 1486246157188956235) (lf 140203773386943) (lf 693635709831168020)) (node (lf 8043618172539877081226) (lf 121510330785989) (lf 3391829) (lf 1098962979258679322)) (node (lf 130854635831471) (lf 8389369885) (lf 927848738104918074) (lf 115454224416818)) (node (lf 12685107381) (lf 16175194345) (lf 74771488620552) (lf 12685107381))) (node (node (lf 97316511015053) (lf 14832738501) (lf 3522833) (lf 84667093172246)) (node (lf 105014032031887) (lf 1761367) (lf 3211639) (lf 4697964582)) (node (lf 168229171806259) (lf 14967070935) (lf 1135023667417153620) (lf 1107996566926999622)) (node (lf 17114325179) (lf 136905641074869) (lf 76970511876108) (lf 17114325179)))) (node (node (node (lf 40133852274697) (lf 1613893) (lf 136905641238745) (lf 693632410490978318)) (node (lf 954848893111279762) (lf 5436448841) (lf 3309867) (lf 130849266024470)) (node (lf 1324087980348211239) (lf 16711885013) (lf 954870333050617872) (lf 1126010965704917030)) (node (lf 3825655861) (lf 1990851) (lf 6715326497336932417564) (lf 3825655861))) (node (node (lf 13624369291) (lf 40136939708425) (lf 14020102025499227619420) (lf 1098956382189174798)) (node (lf 972878685320454292) (lf 120410953392339) (lf 3293509) (lf 945866977925742614)) (node (lf 33538124898317) (lf 120410684874907) (lf 900827139132686376) (lf 134148203790378)) (node (lf 67623924949035) (lf 16174915757) (lf 84671052955674) (lf 67623924949035))) (node (node (lf 25840603766799) (lf 927853687049044106) (lf 1056893) (lf 945837291111497748)) (node (lf 85837127663781805736280076) (lf 134704738771141) (lf 3539297) (lf 84667093303322)) (node (lf 3288670225) (lf 14832853149) (lf 1135014320964337722) (lf 135247849635890)) (node (lf 12685058205) (lf 16577896691) (lf 882780298319118344) (lf 12685058205))) (node (node (lf 7674638256168252850312) (lf 61028197556295) (lf 3375385) (lf 1125984577425457174)) (node (lf 999903581619609742) (lf 65426780905495) (lf 3449251) (lf 115454224252966)) (node (lf 12416622741) (lf 14967038159) (lf 1144052856904466556) (lf 1126015363751493702)) (node (lf 12819226783) (lf 1117027414004367540) (lf 1125976880844193804) (lf 12819226783))))))
set_option maxRecDepth 524288 in
private def p13071 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ef22cfc17b0f5516262cf80a90b11212619682ba908f00dc07080588813038404180a283ab0644204413988da04e206fc1d50087010c06f484588c61382421c3b50269210616587d0907f142c1fc483d837e1e9241dc32b057913ee20384fb0f591eae3d581728f1f05343c747f1847a1fc2075c0eb01de077c050434187d20d0404382c484ab09fc12a483985920ca41624307871e0c1a41bc3ab07fd14062808116906b0d0404387f8906700643a84831832205da27fc21d09fd20be10e87e48fd308743f4482d83ba058410b411f831e047a415c18f02e51986165866090531a141658690895304540898179027605cc2548134904f005c34748258016174a411c0150e1d208600a86b6903f0054354481d8016175240dc1ab0261206636780830cb9205e0bf8114902b060408a481381b201223ebc7d71023127c25584ee901f1c3c406c0170d150d2e21c843503fa0d2a405c137033712a40ba4199833608340cc4809837a1eba403c1910f491fee00685d885b70b6c28147f987d209723f1c07700a513e627c82bc89fb09fc2474449898e0aea211c423075910de21e8449086d0ae615c84fc8fb701d401847d78f7e132c19682c705761f1e13282c90a05031e1fc87c7018d0fce20c83f28fa30ae41ce478d8f261eb424d87a309dd16560e285948b8705ec0b945bb855e01fa2cac1c7042d14461b381e701e114161f98463094914060bc817489f3131c163444587c2111421c44f5859a135a279c219000d13be0de84e982ea04dc26fc1790276045a204c4c309ee102226dc70309b3005c34242b98f7e0ae226bc4cd057112de1f78174896700dc04180e101a912b619682bc891b0ba4281406380c61652131c03f04c508c610c82308883117c2204467806e135a082c4670fad037608180dc80e3041c0384073820e01ca05dc105017502de08280b68173041405c443f88be10fa23ec4b3095911ee259847c88e712cc239447789b21232234c4d908f5119627784f488c71404279439d89d20e721c6c4df07190fe626d838c841312dc10440f5820203d21a5c4630ff1097e23283f8821f043c3fd40c78696031a085c2190fc50206087808080ff043c03f40ed821603b2116c219045901f6087807c81d7042c07540e9821603a2077c10b01dd042610d825e81ff042407f40fd821203f21eec46907b90b0e10e82c28583087416042c78776095a115c21904550b1610e82c484bb0874163410d8436097205fc10d017d098610d8260884f119c213445b88c6116a212c4670849108e23384228843119c210445988c61162223c465088d078e10c8476819b0d7c066405183c60142272c177095204da25cc209071a1f6c25c44a98fa212a2269c03500ea015a218c39d0f4a13a427284d909f2134c2828431057913b626382bc85330e743c684ec852f0a641c982968947144425145b78b76170c2dd85b6867f10642044263867e098a27dc4ef09f5141e27785068b6f005c2db44e789ce0af2402c3b90f2913ae275839c8863101421848038776123a400c23d04491ffe19887fd876e1e723fdc16900f91fe61bd845a8fef0e0418047f585560d6c1cd43f987f20d8c22340f1821603c2220c1d508811fbe18c837f054e0e6a063c10303a2031c06e4231878208c227fc0370fdd13c61ef83a089bb070c09b4485890a125e2788496890713fc24144d78106001a258c5110961037e26b80de890f137424347e7807a001a3d4c0830fcd124628884908a07086411844f78a0613da11ac235044d11de125822c88df11bc23b450d897608a2270c4e10739123e1ce87a904a91206247850d09011fce01f80068a17143428544bf89b212fa244c46f09111fc611284bb873a12ec28084e08fdf021c00347ed8076035a3f5c49b099d1fa604387e78076001a25ac03700ad0b4e1c684b505a503360ef810b012a0334076458b843a0c0a031c06300c2162a3f2c3e107411f8601b800684b7086415383790fc61f841cd825b063a08c23f1c35906b608c22cac58f00be16523c7c39d0f1e04d23f0c2a705291f7e10c822e8fbb00dc02947db88de137a26bc38d091e143426d405182160d9402880ee896b136c28684d6895f096c1a3417d82fa0824257850d09691f6606584cf091713e4245472b83821caa3ebc3ab084d1f561f283a0817b043405e47d383621f3a3e8c4ef09391f3e19087cc8f3f1e7c09b40c1821a0c9406047cd821a0302263c4c7099d1f2e10d82628f93112c20a47c78a1a123a271c187022d130e271839c89431364261446d88da128212cc3bb04b21e7c09c44c789f2131a3e2c2cb0f791f0e16587c185761336114879b099911e628084788193036c06447b582ea1ed415d47bf89b2134a273c4e707391ef61ce82bb09cf139c268c4ef09a11eee13683c28f730af43dbc1770f6b134c26c84aa8f67063c3d2c39d0f4a05da3d8c0db01251ebe0c781768f5b139c1ce47ab8f4a0e72238c50108e11ea63c684c68f4f0e740ba87a589ce1e8e27784a88f231e4409b47a184ca1e72235c46b04b11e7e24f84cb89b2132a3cec46b04ad1e2e1da878a88d711ac263479b8a0212ea3ccc03500ea01aa3cbc035000d1e561ce878f0271126e27c849a88d711ac3c9c4e507391e2e3c58791873a1e3e24d878d89f213922ddc015003216ea3c5c14d0271) (q (ReplayFast.packedGroup 6 0x1edc43648ef865e00140c8801509e21c5a475c3df11d61ef220dc3df08360fea476c0150d49232e16483df119523ae16487ad11971e8c2838175119610ba3cfc7b30d0d06460c8879e916f22dc35c48e98cc61a92473c1c103861cb211ac4e10fa21e6c11a48e58026183a3bcc8e50ef20eec3a148e587720edc39c46a7802e1a9a46dc0150e3113b6197877884df006435e4253859a135426084eb10e2094c11440cd89da09bc0a480cd06e101fe0b6807e8b93002c2e4485387ae0eba1afc44306bd0c7e1fe885f063d116e101845a86bf10041fe885311b502b6056835e919f0eec34047858886233c43c44cd859a04243e58265065213323a6c44308010c7e18f8424899b1334438474b865221e23a2c74b0e8a0edc3a6474b87720eec3c247478e960ec43a348e3800205240c9802900ad23860a484d291bf0edc19587c48e3f0cb438f48dd800a1f5246dc31f05d912c616684b08d3b005434e48d9802a1a6a258c001096119f61a182fd04c2099427a46558cfa020c32a48d7893604ec44c48d3859a234a46ac0110c1d13be43684cf09de1352469c17b067d23461988256919f10cc0fb845a919b061408b46258c4a003c34546198022186235fc0150d7d13be24d847d09dd232e21e8179080123261e7813b09c5231e45e85f0918b004431048c38cee021c35948c18d0e22fe00886148f4b004431644a5894a118c1f94637802218da33dc67b0106194a09cc7a509d6047409c48bd84ce08a245dc34304c111ee23d86e2911701d402a4663802a1bf223dc0830cc50cfe27a8229098211ec23e888a85730bf415c833e9173005438648b7802a1c5224bc001097e1efc114849705750e2600a86f681fb0e2407e466583821d0a32bc665010e021432b48b58d3a021432348ab91561a2a459c43d07e919ce32380830ce5128e32280830ce1053e251814e846708cc11248b1865a0e7423587bf046e12b2327c64f010619e2457c2cb109122b600b86889157021432248a9870e03f2332c66501061b92453c44b0875229600b88a380321a0a450c1f501f909061478240913f11dc2554753802e1a4239bc3430f95184e00986128dd71cdc37581bd0ea50d7e0e0835e805b01d4016489d80ea014a44dc0190d2122660de81368b9b003400c80170b991ee600b85ce86bb02b43dc403186ba00c244bc38f072e0a4a05ec0bd0059225600080750f3201a40ff80fc8c27005c30943258032185205ec0bd017e0c9401845bb871e0e5418144bb80a616ec02c42278976089a224c32d08910336066805881cf09ec073805891270ed42754891837a11f40598176857b1eb423584d1046e0af2447c201082122360f881ce83ab10640ea488b82e622260558090910f112c2194883865a095a429c35906c209822e5c00b0b951fe619e88530ff21f2a308c8830f9e188a179c0150c210bc6179839505e111262248256910b0cac1db87bc91070064437487383820cbc3dc486f802e1832427c1c1065e1ed230cc0150c311f3e00a86148f9302743e780a28f8304243e5826506521f02258c7bd0a1a125e194826504c1057e083815e80e70684039422f843208ba23fc26d10dd110617487de83db0db40f6440f848e21ca202c3e50f910eb61f2840e871b0d5c2204309870a0c2207fc20301fd04161918104864f0ad442741b5836a0c9a120c2650211089e120822686bb06c405f430f87ae0eb20f7c35d088d05860b0815483270524089411983f20552039c1ef061e02ac20281190172064c258847e803f007c1518073071908261f483a082bf057c00e81a50412125c092478f876a1e3a440c3d707a521fe14787ca90fb06fc1dc879089db00e41378260891304bc089446f89da095a05dc32b0f3901ce244846f0176036c039408f811e08a2222c35b0889209600a8019104921ee1bb8302808b040c0838044806700cc03f416982d20202172c32105d50b7e16f82e5042d1f66136826086bf0d7c19787d890f30f84221843890ef05241b8827904bf0f1c12f83c890eb0b7428148558592028a402c3b50739098e10d8262835307c408b81a902291fe615283e9100a0fa43fc8855058921ce16a87de90e30b3415d486f90a20de4130479f85fa1ee21e7c2c707761e7a1b8c149022d0d7e19782bc81e303441af80f0821f00b401982b3021d09561d982548613086c1e782a905250c161848391060907b61b983710a76080c2be40f580be07b407a40ff871203fa436c32f0575100e0a38143039d05060a08145039d08c6118840290d70a3c084422f87360dfc1178317042d1fbe1bb87ee90d3099c112486786560aea432c36501e1218e08b81ab02252186095811290bf04ac08a485d85620f7242dc11303ba045242cc1d7022d215e20884150636109a3f7c3190fdd06a60d4816703b2073a1dec2eb09c60bb212fc1e1077a097c2814855862e0dfc10b483d877220f2207c44b081d214e19e8260820b06cc082485184da0422427c17101010c9e19380be8903120405b484d867a0fa41308001058920b613c822c900b0d6c1b082c485b30b643e6c0a3013e06b43e647f587ae0f1a2dbc5b7105916562db85948fdf16dc3fa439b8b6e1fba12dc5b704b5085e2db839a839f16dc10b41cd839a082c0e7423985f208e21e6c1bf10090a6614c83cc8f4f06fc3d3484b859e) (ReplayFast.packedGroup 6 0x2da0d3c1d7034d010e150804281bf117c14d80de870311641bd8381058112960bd84a51055082e105821302a9141e0a6884286cb096c13685b8809701441b28219000e045c02581df01dd120603c805481d703ac04f4401840603f206ec6470c9206f40468351090203721efc2d70a050e360d981ce8207040c1ab883f07190ea60b783a910b90b4e188822105a50eae12387de855f107c10b4027804e03020b4c2af02d104161d58105084a0f7c2004427884e04c40b384e2885f075c0f981ce87df1e8c268850702ea0aec1f7842e84b721443ec825b0b69096613f814d04b11bbe1538216899b0aac26646ed8d0e1a4c17c868a8d4b0b843ef469184f2140a33ec32901a919ee109821503110d9e04282dd0585076e06981db0395079e1b381e701d918a61f288a68487090c1164209843a082225ec32b08d50b16008862885870b0c25e82c485c312f417044f5897a13d20d3c4bd034d19ce25e87f885bf12f416f4141897a0502201c4bd080506a625e81a8845f12f411745b7897a16da2cac4bd0b290e6e25e839a84b712f412d4217897a085a0e7c4bd039d12161db832b08dd049601e887e803b0684055801d016e12140924169809e05a2331c113045a0efc1d745c1807a11fa00fc313003d16e601e886a8983099c16344bd897a13022dac26d045904d61dd81348983170400b85b4897b006400a85b888570f9444342e185c20b9c10b43f5898212f425f847d08ca0e740ba842b07e919860d981670261026619080988cbf140c126465b82da020232ac111080113c610683a5084a13c421344ed8caa1bb4276876e8cab19543bf83310ddd1956196832b0de5193e10d87f28c07086c10c83c507920d94156827c856b07c40ca407d856a01f22f4c1270225069e0d3888c833706f40cd88988133026405f432f865e1ca436983310e350cbe2f4832f06561b422f4c71f0db505c60b887050e0e0b3c32d417182e2198432f417185a20b34392406b80ce22a4035407d82e201f22e1c3c7078607941b1844689fb0e4c1cc830289eb0d6418b8377042d137608883ae858b0b143ef44d784ce095a266c2b1078512b61d984fc894f072c0fa80d2894712b42638882858b140c3f782c487a30f5c1e8449791961bda245c18702290246234809088670a3c3e043b1877213721afc03f11750d7601f8736803f041c00f426f81c20342056c017015907661c88346819707640e440af888610ca056c0ad117209bc19680af0196122c25384cf02ee02cc25640af815e0d720c8c00b0bd102b600a80ad001e188c01e8190815b086c00a86f7015a1f5446d40ad815a22441dc84ea815b02b4439426f837a0e22129c12f0229090610d87e6843f087c4738241043e0d7c12983b1059a09bc00c869305f2233c3e8426f80321a22120c3b104a60d7c120821f04de0014327865505f21f9433d8841077619ca129c21f0d0e087c12083b10d7622dc166835f0d6209bc0c7825308fa1a643d785c3077606dc35c874b0f7911ee22183c886bf128c000835f099a0b3424b847b043e201400c868f051e004c30644a386be0b3424b8001099a11ec10f88050d6e0a3c460447b88f60d7c045826f043e000415b84a311ba1a4c17c84f504ca22ec04444a3803211ee10f869886bf090410f84a3043e090400c88b6819b0004066424186be090410f88a286bf087c12086a4867f0eec1da877284830cfc120835f043e11e646788b084830d7c120821f0d11090613780050fca0d7c19f847905f2087c340847b076a1a3c10f86910596090223dc21f10821a4223cc21f04de00141af87d50d25090610f80010026135c120860c86bf006419f434387761e3219fc21f0d3206f41d886bb067e1ac41dd879e867f087c343821f0d320ec435d826f000a2024255849705961f9435c421f802e198c10f833f002a1bdc1dd870c867f0ec43db82cd043e11e41ce87d102f212fc17e82290eee099c08b81490c05087e137821f11ba206423d826f00021b8c33e875e843f09bc00082b7043e1edc04582cd01120d0c130826511a60cfc27a817905fa23743c083e106bd1ede3db8819802e198c1d880150002064637b8717037a20c40c8800f08fa0ca4196862311261c3443f871287632374137c3b110321a541d8826f1033005c1d888da88f313843e887ab08f222221d8c8190762239e45186a491cb0b3411a43b187621a7e0df83b9096313ac236847d09d110c6166888487630ec440c8431059a221434d43b191ce20640008431099a12c41d8869f051e239230fc0130c3d239e34c8819802e005437e801708620b341c483b911ce1f42218c819086223ac00c84a291d7005c40c48e7816620f240cc431103222de33b80830c99206621887b7802a2062321c28f0c4f004c313449d8022190a218c49d002e10c434a80190939139600a86bc893b10c435e88db0863139421888a30939139600b849c8863127427280170f6e22dc1dc81c1065e10c2465c0170d0110c621888eb0d25139624e832f116e0ee400b84e4916f127444dc01700321a023dbc019093913963e2889a893b23a447387b711ce0cbc06182b7011222dc1dc88ef0d0e138c09d84dd09ca127c24e818f0f7e1aec46582ba916f0cbc0028699032213c43a047b7916e0ee43db48b7865e1f1445b47b78e7e1bdc34c82cb031a))) (q (ReplayFast.packedGroup 6 0x294041805081770ccc10b40b7841e12d2058c2cf094902ae0d9842681530edc05d409d84be045a046c32309e101fe041809c8073086c01c407d905a09e40a4819307520f1a014c2b3005201fa039c4fd09e901be20a84110b7613f41c1831b042d010e3dc85e080670a3c1ae40218dda008438b82fb0e4d008617e82ff0e1d007600e87e4803f10e41bd8434803b1c1c05581dd07c2110c1fd81af0436086410e8111003a0084019801f05ee010c10780ca80c70e541cc827c808706bc1f081cf034e07dc0578415084a0e540ec4033887210d41bd8347072a0e5c1ad84250786112c011c16b07b90086266824c803f0f84221870707f606bc0558111043a086c0ee801f03ea073c0b583c301fa033a00fc3e108861c1c1fd81af015604440ee80210292008c07483c302d6073c0fb81b507c2110c1fd83ed0392007c2b88533011a14aa011c1af0292087410c821b004602bc0fb840280470d6c1a3839304f900860c38706803f14ec2b4857b0ae2158c2be810106ea117c14f401d8e0e02ac0ee83e108860fec0d7819702d6073c0f483a5074e0f5c1df841f08360e8c0018111043a0fb42148187032603a40108439086a0d2c1bd8309055e1fdc22d806f00fa06d40118073003a14942af85570aa614bc2aa831308be0a6c081401d803a148c28f851b0a26145c28c851d0a2a074c18881a10162023406e401d869a007c22f8207071615dc2a185510a6a14b4046801c803f041c019850b087e159c2a585430aa214d42b6852d061a05740d081d1003e010a019c0630066074c2b3407383da0dbc29c4063806614fc0af85268067041c186834e80470d3429d85690af615c42b785210ac6156c299810106e6031418880de804302ac0cb83bf0886044438381dd030e0f841fd83a7032603a41a681af02d6073c1d283db07ae107c20d821d04360fb421481b703ee07d40d381f3015e0ca4039834706d20ddc1bc81b502ca00cc010843f0a12143c2488483004614ec2a4854f0a42018c2954073836e087410d81af071e225c180816500fa06d4010843f0a12143c2488483004614ec2a4854f0a4215f4295837500c7029c07a402380461584298854d0a4e0c2c05b402384360c34054825900c60b4c01181a5017100862b3857f0a96150c2a8857b0a5a0084039419787c2110c38383fb035e02ac10c821b078619542018193075e0aac13e835b088a07dc05741118e0e02ac0ee83e108860fec0d78197078607f4156811104050abe10085b684070014001848b0806064c43281f704060342156c2190436110c1f08435015e071c1ad814104f907f622183e107f61c1c0d780ab03ba065c0fe8435038e100a0fec3c305560e640d78403035e113c1aa419788860f840b58595039e10e421a845308aa113c19a819707320f6c2124197855e0f72067c44307c210d4057835b06fa033c1a340ab87c2110c1fd8707035e02ac15a843503fa10340cb40ab87c2110c1fd87e5039202aa0b2c00300de01a40b2842e83930874182831b10f6102c05740ab88f6110c1e282ad07c20fec0e480ab08360f5c20f878506b6085a055c7e508860f841fd8707035e044c10e847b08860f1415683e102de06141ee81cf08a610d4057859501550936191824c839311ec22183c5055a0f841fd8707035e0d441c881c9082a10921a8c443078a0f841fd83a70225018e03185850b0201942c142598c2e186c306861504b2183a0e4c391089902ae15681c9015611e40f983d481570d6c1bc84ae815302a405880ab0b1e16342c3836d0b2102a62c4847f06de02a41a885970b32166c22e829d020511fe2d485a70b560db61b6829d08be040a23cc3dd041e07221fcc0150d650c7619e810c846709b42da831d0a05036e136885108fe140c11682a705c102660d68098819b036c06687970c1a004c34340cd84661a140668680846720b413c88e2819b033434483bb0292122434683f90d0d033611984790d1d00e601c80cd000d11e601c80db000e1a1c10f80130d1618340438125051e0cdc44a423384661a0a1fcc7f100260994470860c84670ed4119821f0d161e34043867084670ed406d878d0fc219c206dc21d0d160864342868701b608d410d88cf0d11036e10e868b0d0e086c34480db08f219c206dc21b0d12233c10c86850d0e086c344839d097e036c2f682670466123a06dc21d0d16086434282cd0c8a036c1648187081101ae01a807500d5092e097824b0cc50d5e07087dc86ab13742124353843a0f9c1d040d988e21e6c024822901b221521a8c59d0162164a168c2d10ca61ab416686c285a30d4432882d10d550d4616782cb0c950d3e15183f8869b0d341a9834f06a2168a1a9c34d0b420d5c2d7434d869a0d4c1aa85a4804300840118512889b11342288425042a0f72169c5370a32017c29e429f853e0d3416940db90521a2a05bc08d016d024e06d846902f6024a38dc269042d1c1e1f0874c815f0f840574661810e193a25bc5c1007a0b7c144885087ff061c271848b0cc20ffa04ec0e101390fce42283f284eb052413a847a887b0a9c1598068885710f426887a307ca112c2158435065206dc25b82ba82130a24084464987d20d9a25ec3b70979191e1dc87a6896b10bc0ff80d088b3060c0e741e780b60f2425a81e6854300d43f141a38252044a05bc1a30156) (q (ReplayFast.packedGroup 6 0x4c2046c2e90882122c0c38836810309e4086404b8806065a015c08d010a08640158797055d00c63c688c48057023416e87df10ea0aac132802b014600c4127831903ba0ca400c87790f3a0642018c08d010a21d416e87df03460aac157802b081e0ea4040803101820c1c0f4403185ba1f7c43a82ab010a038c17080f90672076c3f682c103e608bc036402b811a0abc16e87df10ea09940d180850fd2076412081cd009609dc04f80310056066408983bf08060eac07d8259070208140a5801901be070427287950ffe1b7a06fc2430e71028e16e8085057e198405140c185ba0214051c0eb0182084407580ef035a028a046c21904ee0414173811904da08cc08585b50a0602742e1814303de008c10b828b01be07441bd808d07d60e8208cc1190d3a046413880150d360e4c35141198032095a046c3d502320554046841283b700ec0ed425f80321812109c32b0776097a011c02310ba084c22342578ef20bbc1fc88ed04ae1392173c24b104909c600c877884af0cac1aa84cb0f7e095a121c2e70ea908c61388242820b0ba42718441091612340c38231078204121a8c01106a10eae0a9845707a50b1e19582c686c7132c3df82c70f8e219a1a8c0190b950d3e00a86c485cf1e34107426b80321d0a134c269045a140c173803084d309ac13480310d490c8e00c877481cb084407242f7806a222a096c12d102d0416191810483fb0cac0fe427784ee0b9c28142878f5a1f44232842b05ee0a1a170c2e10756085a011c7bb03de008a14fc29f006102ee0e480ba851b239430440bb869e16d4119826d0cbe02ec146434f83a60b6c2da823304da008c32f8363088e0d44109834e87b70364262425790ce1f1c12b41e78052079a1e1c66b043e199a16fc2c905960b7a1a6c3bb06990ece1dd86b086431024190807e8763178c10f85de875f18e410f863286e70b343bd436d86521e8219ac21d06d9039619a859501c90b7e00e875c803f0f8400e8443003e0b7a0b5c16b0d510d36196801d0592112415d8265099e235c23d433b8a22180a074c33b01d1008e1a680230f750d7643687eb076104861ae812086df099c242412182421cba12cc36f06e5072e0e581d704b10eb63538754817b01d405e403f807e096a1c9c32b0ffa1f1c3de41ed87ea08a20e9c26d07d221340f6839303a503a601e80e90f950ea61f18366874f086c23343a58002042c12d42db84da0b6a1d1c2cb04f90e3640980d081db0b3c076411f829a047a1c5c13b0f4614021c1c37d002218d213dc1bf0f2103b60bd83f2812b14140ba4053800201d40a4837109a6014c13d81df012a03b21bfc179063d0df61e6811d10790cc619881c30191039607280d486ef00543604173837e06f433f412187760ee43b1411f831e12a4090811f0926125424d87a30a0e137c0b9437386e61d1c1da878686eb0054357437387721d1a0b6c16d09750dbe1dd83b3076e1d3a1b6c3e307410da622c811686bb0eec1db873086ab12ac24f81bf09d1074e16a81d283db0b540f640e3872a038a1a8c26d0b85079613681e4816f083405b434f90ba16d2028c05109150d3613683c8857f09ac1ef40fd810603f2039c2bf00e50b661db88d0820b06cc08240e3810e038c16c434b865a097e12f87bc866f00ec27943338faa1aea067c00b019d0c9e01d80e111150c761b082ec863700641774313802a17ba179c2f3061d09861dd8260861b006414c430b803223b2184c2670f850c0600c875481e303c406b42f387ee0072177c0150d610b5e1bf858a850f0a1c1d642d380320fe215cc0190ead0ad6136835e8567020c32742b184361f92157c019051d0ab600882f2855300442e4429f8676037a085c03d01b6042a14dc00b0bb90a6600a8698851f00443e7428d85ae037a12fc2c904bd0a26166827c84a309e42694239847a1fc41288238834f0f940d34287882e0fc212fc7a10a05097612f825c815302a43e3888484ff08643f2416584fe05341db879508d610b40b2427d84ce1432137c26710010986133879d1072143212fc019002a19da12ec6cf002e19c2118c18709c60ba41184051830e138c220802b05d20144281425984221f22124c4631165083e10786d083b305fc42f403184920762017c031005d076e0ed80d6849b006434c424585520f4a107c0150cf1081e09d878e84071b2c00c86e283fb0fbc3d641f5898e219a086c1490fe9037e086828701bd07be15885b483cb1eec3ec81e5078d03a614480e883cb07940f741ed85ae02ec10b826103a2000412e41e986b60d8416041c183821cb433286de838307a40e081c30ec107a637181bf0de5077616e8085058107060e081bd0e850766122821683a7074c16b831d0dde08b20e9c26b0e350206040865b064e085421141d186ee0dfc0864109807a04220e4c271048a08b20dac2650151069e10c83a0834b03fc03741a387ce0d9a05dc3370175068637581a1038606fc37041a18e561b720cbc1a3039d042e01e826d04661f64281810b096e0bba0b5c6b905961aca0b3c167071905961d9829882bf0b2c15c4111802a17c2083c03f010e19ca081c2cb0469040629e800681fb00dc13740f5883213ea074c28d042d037e145821681bb005435a40cf802a173a065c0150d2d03160418674814b0ee41dd876c814320cc37d40518142) (ReplayFast.packedGroup 6 0x193c16687af01621884255863f08d20f8400e844306fe1ec2028c241024a0f0c10f804706521df4064889f0f5d01160088015096206f40228047009309040284047843e230a022c1b7002a01cc05a80ab031e130c3d584f702f2021408b813b0d6213ac2398045073a132c25f8267100621a4260850d0092011c151836b06220d2404780c6816b18a4194839d09961efc260876f10e219a2055c77d0cde0a243bb40918022186431b82890c15016e412801500e604bc2448253027605e400880ab0196202c0cd81b70122036402d4091827618e4305863d021e0b3428380b50122127a06cc85b00e600ec35986b7043e053407884a901ee050c08d81570201032e1da833f0ef6038c31e40ab84a604bc17980aa818b0064060c01506fa1af2055c12f04a6216c0c481af061d02961dc83548117099c16681f5058d021622e84610b8a063c203406380c60c72039c30b061a021403980190ef2022c14787e901d5021600c80ab00e6022c04282410cc20292055c08b0032021407a40a580620ee424e408b85a601cc01580a50156022c1dc8374811702ac015883301560294045807300560e0c12080150f1a0312055c08b0156087c12082ac8157087c0458241014a01cc00a801106fa1872052c0cb0116005410f824111a9022e05284e30292036415c80a500e603643a284e30276022c13d80dc811701cc06c874501560294271813b030e00ac04585fd0e6a099c00a88b501810376039834f01b302ac08680a509c604ec06c832b01fa087c06e80e700321802073c3bb09c604ec0c380e681fb036405280ab021a138c09d802b01ba20ca06cc0a50156043403980fd043e097c1dd84e30276061c06c410d8156029408c83b70656138c09d81870196087c18980e789ae099c1ed40dd877609ea055c8d9014a138c09d812910fa0eb2052c12d0242047c05280dd077202ac08280730116004431780350292039c22381450cae043437241458ffe09941e4412d82421a7c06e410d821a0db4423411f8d7e0296052812101ba047c05588df06fa05241dc812d036a211a096c6e711621d7208fc0a502420374055832306e205e410f807305960c0408281bf025a047c3da412d877213ba06ec0dd00e60d3a06ec121014a02ac0948073028a05241dd8073059600441ce84bf0f7e22bc09686310dd2037442387610bce099411f8222825b13ac23e837102f201cc00a87bd02ea0ca40db812c828b0054363412d896605ca094c07306ed048634e8119014a048419583b7002a1f143504121814a046405587490e5e0b2c1b88179109e083c0558149108e09941b88179014a07b43a4411f841e0ca4086411980e609aa086c0e1006e129c25941058306051408b40fd80e600ac1ba40d984ce0302065c02b019502ae05580190eba006405580a50eae1d54300807302420e8a055c0a500e6006406c80fd01560df43c440ab80e61dd40558267020a06fc19582c7079e0e2c264410580e61e0a07ec0a50032036407e807306fa1dfa07ec07305960bbc1dd83a3110a181206cc73f0e7601cc165873901b222142ff40d980e60c24195874281570df430340a5805600643a8801900561da4055802b0ece00ac03980a501b206fc0fe802b0ec9036601580730ed502ae015873280b7016c3784073841202ac03982b88183036427040ab815601cc060801905be1cb41dd8011073a18b425f87bf10921b8c07e8759044e178406e88bd0c0103760a480dc81fb037c3ad878f0276002c24485e081df073c2ca80e981ee03f206ec07506ad030606080ab043e09040398300818301cc15640ab80e600ac419407380320fe406080730156006401580ef103e037408282ef07761eb400a87a30d761ae43d7818f01d1041610f8015048222fa077c73d0e661d0439f8699031e057a074c1b701dd01ce00c83f9061a0f9400c80e909c6122c0c38443003a04ec0a383fd0592059c22780af086a0ca40db81a90576133c26a8073093611f4202850702ee063435b40e9861a0064015881f020a0eec00a80eb09c21ae40b5879b0f8a03a419486b70f1606dc25988c6820b005400886b101c6185207cc2410c9e00c2055c3e10916061c221801d07fa0b8c18f80aa81eb090416240ef89c2118c16584190f8a03d41f88329086d03a6165828681c7087c12040c181820abc06fc12d01be114c2018113022e04a422c40df910204b40a9815108060da2060c019061a208400a800b0ba6081c244405b8f1e04ec244881c80a3193c310402b8056192400c88ed055e00ac074805104d20e3c060405180b603a4071802b00a20764210801901de037c0c7810507761dbc3ba877108320c140cc80f90d6104160ec84210e761cfc39e8419060a066434c80f985fa16b2077c2af04321ea400c80eb053103a61578019021603a414d83bb032103a6157801901d20a6206fc74107761dda040c2790292064c431809f078d016e125805b02160d4202dc24b01c60064015808100b60a6c1fc833f01be047c41040df867e1ddc3eb80de8103092c1a8407d810201f2075c0150f1a19da074c78d01bd038e0d3802a81bf086400587a90ba903061c880e881371a4413c814906e2026c02c40a381060cda046c03504e6120202dc27704620b84228829107a101461f0808d05d201441ff4029813600a402d409f82de)))) (q (q (ReplayFast.packedGroup 6 0x10610d802f043a00c4182801f004214ec0588045019a00141cf800306f20e142bc80af009207c42a4854f00be029c290852b004a064a017c21d003e00c40108305008a00141cf8003043600bc0a9820103fe07cc034804106f202bc2bc4041843a007c0188021060a033403a8045017a153c01781ff0a76029c295815300d2086c44b81f30402000c1498399087a0a9405f82f7064e025c1a380d4805f01d402280bd00ba087400f803100420c14001821b0082006c3cc80670a9203ec03883cb005e03241cc829280630114001805300ea00c403380f700d500c60298075008a02f41cf80030436054c100803100d21054097889707361f6a02cc2450529014e00f800f0199011600f821d000a08641cf800300a6050402280cf011e045c0c1820b03be01641788171032a151c2ac8545034a04cc06880ad0de9035610e800504320e7c001821b087602bc2ae85730ad6159411081a0815f10ec06b832e811f0504022808f022d01a603a80030f3201a405781ff020a0112067c14110b20112024c20b0091032e00584e680e3087418280210a42153c0ae807103d6053c23a402f84360a5c03a8003005d02be00180750f3201a40ff80af02ad032603a821d073e000c10d879900ce225c1c3829306060a94193806b080222841a3802108760cbc2bc406f80de1c34141871280df0a14140871c80b3087410c805880d708741cf800300ea01ac03380bd080201ba047c1df011d02f600180bc818f002c45840bd83f207ec03340518e0a1c3c11e8720801f003c00a80b08067002c1ce402980a20dc40c9882d04f205240148690801702f40058033001a1a1a05ec009006502ee164801d02e1008e1238022813f06b40d881148017002c019409584da0b5411540918176042a02cc2f1060a05c401085708067007c24b83bb006602aa01fc403091100ce24b83b9013e025401f805900661b3c369833d024a187a019c1070066189202cc7290e321b6c3218262807f025424b83b9013e0adc02c80910e161b6c085803e8123125c04f809500b2024438182b50d9d024604f8497012a01640488033056a184a048c0bd0d9901ce039871880b30ee402c86db043e193a02cc0590d9e00cc048405984361f94062805900661b5a04ac0c7012a087c10d8007019200f406240c9843e09040484095818e0adc10d8497077202543f2870b0e32042c313409589b6027c24b80c9012a1c52064c09f092e02f613685b90772005c05e8626812b09b410d83b90bae1c640f1822d0faa08cc28187110e2e1bf414f82c9083206f413b809502f61972063c4970772031c38c82090e1d031e24b809f0772031409280170d160cf434a40c5802621ba05dc26d03c602ea04fc497076a027a060c0a506560d8a05ec1d3074a0204120860c815b1be436480ad0d0102d604080b190de188a040c013010100be033838705260e64153802e80630e7c10681f903fe0804018806910ae105420e82d6815f08540b180bc815722b4386409f904e1c4a048c6230103003c3434073802e1a5202cc2cb007a10ca029c08502822334022401f8102007a023c0af03ee21e200fc01f008d00c60fc888e803f0c6c00f8031032604bc41240318062007c029809f00b200c400f805300e60f84221801d06e2064c0a48091105e0f241b081850302049c17680450722114c05784350b2a0d1a04fc44306e2064c0a480ab078a060404f40ab8886064c0a48275078a049c1ee409188860dc40c98149078a06041ec813080b3007c039805880a7006402980c10531014e00c8761003e014c3ab807300b210c43a840538032033c00f87a5043a1fa4029408582562052018c031010300e400f4059806a01460c9814904f2079c416403180620c3201ac14904a20142018c31b0102007c042837100e6064c0d5818903ae0784048801503be05241dd8011003200d404780310c1618e41d7863f109600dc33e4035877613843cd80730016171c01a805904ca174416882288103021400f807306e2064c0a481ab0312077c0f080910102023c3d283bb00e60044317828d0c55023e01a889c81030dc403981930356062433d881b06e207840eb81df055202440a483bb006a023c02c839f000a09941e2879d07ae0ca406a843909da00340404091829209e41e4408f80160ec43cb40858616007c10e82b70776006400880150f1a230c3cb861480a7014c3cb40818bce17840b285e480fb06fc02dc3bb0961014603e8080809307cc022c1cf028217a200fc30b002a093400c8045018a007c0e98015021622fa00fc01f002a00641d9401f803203ac00f804780320054039864c803f0054008801f0fd20c9200fc825008a031400c8047036e005435980490d760f940e4801f0d7205ec167884b06521384124843880931acc12581c90d6a007c05886b8808f005410c87b30665011600c881f003204440628209002a004402280cb00921e3402380f8809300540398091027206dc0de81bb03721ac400a804700e6099c024817909d60e74401879d0a1a1eac23684bf06d60ca41a4818b023a089409a829d062204ec09e80510b7a16fc25c40518076035419d8006809301cc08b813b0f1e14341b9866c808b2094062805b0022005402283bb00a206f402380490d61014600880730d62086c3ea80510c320ebc305863b0c82) (q (ReplayFast.packedGroup 6 0x1c0558011000a0d3436740178002009a00ac0010022007c00a870e8013000400f80088023007c37b4007800e007c01b86ce800f007c37b805311d1000e18586fd000600ac18580ab004200440038033018e12fc12e826f007e1c22008c0ab05f2004401f801d04b9004605580170d0a00cc250806500e1000e0218021061600ac0558003007e092c03786d4800700ac18580ab0086008437e8701000617cc17c86fb04ce0174101836f0021008618580010dfd0056060807280230014039400f837e070c3654007808e176a000c007000223a2003c8a50003000410e8011007a001a000c04d009e005405580210002012436740018bee00041f4805900e611dc2658331001e1972000c5f7006a00043814035866a0d9c01d802d00b2197416480928043087401a8010802b0054010404f809a0e24010404d802e0082025c02b0021008600f8021009219c2000c6f7000217da024c7e900230044308400980121c3a023c0030bf500060008260807f000419b403b80020b0a01bc0010c9d00d600087968057000412040038002000a003c001000d00960008024802300440404023803e02aa00cc12f10a5000601a801900461c6401b80010032008c005c0050d9d000600582b70002030c037802b011100de00c80230016087c38140358032008c005821f056e1c0c1d280a9015500a600286cc8017002c00a80290016005c37e80870d9e1bdc0de800b06a6019c38b40298046208c0054027803e1c3a011c0170015006600a800b80160062010c01f00a61a02005c00b10ee007c01180ab0d061a0434a85ed014a030423b8021066222aa005c01f0046002c05586830d020d0c3384023800200641b28019074a074c00083a50046096a00cc019003e1a1200cc019043e007c010c671010e1a2a00cc019003e1a1a00cc0190d02014c341401d865a032a007c2d90dee0994007870304ce17dc1b881790c8e1bf2007c429013a21d4281813b0e1e0b241ae4009803a1c0c10f8687001201b4007401d806a00a2002c01f003a00b401080050016009c26c401d803e0ac400e4021803e001400e81071019001600f8004803b0014010803f006e00741648057006e20bc4068004806f001404284ff10190086002800b09b2002c0278021041202ac05d806880430014062804f01560014005803b056e00fc1338027005a0f8422180370916061c0a383fd02ce071c02384350652113c010805e807f001400584d88077001400584d9000a099c024804d0e46095426284710f36200439087fb0076020c0ec8489007e012c09d80f70719013613380df009a1c82024c34105920122027c04f041217e2027c005001617d4022c027005a00741648056806f007423d84e300c500160058703006e1c3c02785f7000a0524022865d00ee11ea027c0370e1e002c3818079005a013c16582b300d202aa03cc70f00161c0c214807908860f8400587030e1e099c03d865d0916061c27186f707fa050c0a381b302ce165402384350652113c01084f8806f002c38183e9010e041c05586f7006e09842fb4037868220d418b80870016001401b814906e220bc431867b05ea03940c4407980f202aa005c209003e002c04183370169012e0e281c70095002e13f804f0016092c2e6400b809e007c0168219002e1f5403f864500161a0a03fc01f1019013e00f80450e1d002e346800b0d25011632e802d0dfa0b3c343804f0166011203cc2b30cba1c641af807784ca0b34024406d8006175a030c2fb0089015617f8060800b038401b8083000a015406980f700da05040bf809f00fd01b602a84b301060384002803701a603dc00181cb038a028c27f88470542138c04a81cf02fe023a02ac083000a000c27f80e1006e01541c88149108e026c04b40558106001400180e100aa0e541ac87cc80ab01e4423800500da01dc02a83a709fe0d1410b832102fe1654074814080f300140368077074e020c00184ff06b605a41a2810510c603ba036c0e1013101560418005000613fc0708037072e0e64046807900aa0a943e6806d05d601fc3e9848a80db03843ee8005006e020c0bf814101ee02dc036409982921f7204bc095077a1f32002c083000a038401b8149032605b41ab4095872a0d843e6402b8056036c055408f88120b9403f4085804e00b203dc2cd00d101d61658068800b00dc002400b801603b2038c00b057901be005834a80d7002c3eb4069801609f2033c00b100d0196005823880c3002c0ea405f801611ba02ec00b09450166005881080af002c11a405380161e32027c00b0b3d013600587f08093002c286404580161f42020c00b0f5900c60058792805f002c09b402d8ea61c52011c2db04da0afc01e81090b82079410b80230129009e0058102804b004c058800380061e5a002c0070007006c10c821d003e000c106819d0256027c40b8861010a217c01682f102e206bc0b085470a5215042ba815b062a048c24c8487001e02e2001c01f043a086c0228031060a008401780b1000603fc0ff8005052e0e1c02c4005843615bc1ea806e8007007c10e802f016200c40108305008a03340028219000614ec07980410ade019403085490a4201240fc854f014e14ac01380250ac604540898099009a013c2b880d10ad208843664041805e000c10d8041052a01ec152814900ad) (ReplayFast.packedGroup 3 0x7c012400980160024011800f806e000400f86d30dfe014c008400b8012008c00f800b00661efc002800f10da01841598670801f0024011800b006e0044018849b003e0b2c01684e30276003c017400b8016002401182cd059600e400f85eb0b6616c4018849b0cb200440df8647107a0f34017819f02b207ac09f817c801300240088001003e01f437f401191360012005c0570009002602084d1097a20ec11b8004800f0114002c009003e17dc4748017000a0044003801f01561c0c035800b0029001600b8007003e02ac03a802d000a01cc00f80070156005c03a802d04ce0044045832b037e232432e4005803e))) (q (ReplayFast.packedGroup 2 0x1cc3f2802d00aa19c2004c0110002007c37f8013016200fc02986d2800f001c008801f001602ac006801f00120282006c05b0df5002e002802b0c25002600881bf037a00a438540078012007c0398007001e007c0558001003e001401984bf001a176400585f904ce21a4256823b00a20064391400b800a) (q (ReplayFast.packedGroup 1 0xa000c011000e0004025821300450006000801f101d000e0028007003e173406280110012006c00f8219000600fc0488023049601ac06086d90daa) (ReplayFast.packedGroup 0 0xf8003000201ca001c007034e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13071 : (runProg 6 (evenMask 217) (s13071,get4 s13071 0) p13071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h82 h83 h85 h89 h99 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s13071 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1607 96),(R Z2997 u114 114),(R (R Z6983 u89 89) u99 99)⟩,⟨Z405,Z1990,Z3433,(R (R (R Z7320 u75 75) u83 83) u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2236 u99 99),Z3866,(R (R Z7586 u83 83) u89 89)⟩,⟨(R u82 Z1348 82),(R u112 Z2433 112),Z4734,(R Z7794 u99 99)⟩⟩,⟨⟨Z160,Z1723,Z3100,(R Z7073 u99 99)⟩,⟨(R Z509 u66 66),(R u48 Z2045 48),Z3525,(R (R Z7340 u75 75) u85 85)⟩,⟨Z989,(R u112 Z2281 112),Z4028,(R Z7612 u83 83)⟩,⟨(R u32 Z1418 32),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z5158,(R u32 Z1418 32)⟩⟩,⟨⟨Z247,Z1834,(R Z3182 u54 54),(R Z7143 u99 99)⟩,⟨(R Z616 u75 75),Z2131,Z3641,(R Z7376 u75 75)⟩,⟨(R u82 Z1133 82),Z2340,Z4288,(R (R Z7658 u85 85) u99 99)⟩,⟨Z1485,(R u118 Z2780 118),(R (R Z6414 u83 83) u99 99),Z1485⟩⟩,⟨⟨Z309,(R Z1922 u117 117),(R u48 (R u32 Z3283 32) 48),(R Z7224 u83 83)⟩,⟨Z702,Z2177,Z3765,(R Z7434 u89 89)⟩,⟨(R u96 Z1229 96),(R u112 Z2385 112),Z4564,(R (R Z7704 u89 89) u99 99)⟩,⟨(R u96 Z1558 96),(R u113 Z2924 113),(R (R Z6830 u89 89) u99 99),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u32 Z1642 32),(R (R Z3023 u51 51) u57 57),(R Z7042 u89 89)⟩,⟨(R (R Z455 u75 75) u89 89),Z2007,Z3439,(R (R Z7324 u75 75) u83 83)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2241 u75 75) u99 99),Z3873,(R Z7595 u83 83)⟩,⟨(R Z1356 u89 89),(R u112 Z2437 112),Z4909,Z7831⟩⟩,⟨⟨Z186,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3105,(R (R Z7109 u85 85) u99 99)⟩,⟨Z519,(R u112 Z2064 112),Z3559,(R (R Z7353 u75 75) u99 99)⟩,⟨(R u82 Z1028 82),Z2295,Z4096,(R Z7617 u83 83)⟩,⟨(R u96 Z1444 96),Z2673,Z5250,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1859,Z3211,(R (R Z7177 u75 75) u89 89)⟩,⟨(R (R Z643 u5 5) u9 9),Z2136,Z3666,(R (R Z7411 u83 83) u85 85)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R u48 Z2349 48),Z4400,(R Z7664 u85 85)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6737 u89 89),(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨(R Z348 u67 67),Z1951,(R u112 (R u96 Z3310 96) 112),(R Z7257 u99 99)⟩,⟨Z718,Z2182,Z3773,(R Z7443 u89 89)⟩,⟨(R u96 Z1241 96),Z2401,Z4600,(R Z7738 u99 99)⟩,⟨Z1572,(R u113 Z2936 113),(R Z6848 u99 99),Z1572⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u96 Z1648 96),(R Z3047 u115 115),(R (R Z7057 u75 75) u89 89)⟩,⟨(R (R Z483 u2 2) u9 9),Z2023,Z3460,(R (R Z7329 u75 75) u83 83)⟩,⟨(R u82 Z920 82),(R u48 Z2253 48),Z3881,(R (R Z7599 u83 83) u99 99)⟩,⟨Z1376,(R u112 Z2473 112),Z4935,Z1376⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1763 u66 66) u114 114),(R Z3131 u57 57),(R Z7127 u89 89)⟩,⟨Z531,(R u112 Z2073 112),Z3572,(R (R Z7362 u75 75) u99 99)⟩,⟨(R Z1040 u83 83),Z2315,Z4152,(R (R Z7642 u85 85) u89 89)⟩,⟨(R u96 Z1456 96),(R u49 Z2692 49),(R Z6181 u83 83),(R u96 Z1456 96)⟩⟩,⟨⟨Z293,Z1873,Z3251,(R Z7181 u75 75)⟩,⟨Z665,Z2156,Z3703,(R Z7415 u83 83)⟩,⟨Z1184,(R u48 Z2361 48),Z4508,(R (R Z7688 u89 89) u99 99)⟩,⟨(R u32 Z1522 32),(R (R Z2834 u115 115) u117 117),(R Z6769 u75 75),(R u32 Z1522 32)⟩⟩,⟨⟨Z374,(R u118 Z1962 118),Z3372,(R (R Z7294 u75 75) u83 83)⟩,⟨Z723,Z2186,Z3830,(R Z7457 u99 99)⟩,⟨(R u96 Z1247 96),(R u48 Z2409 48),Z4652,(R Z7770 u99 99)⟩,⟨(R u96 Z1599 96),(R (R Z2967 u50 50) u57 57),(R (R Z6923 u75 75) u99 99),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R u113 (R u65 Z1695 65) 113),Z3054,(R Z7061 u75 75)⟩,⟨Z501,(R Z2029 u99 99),Z3514,(R (R (R Z7334 u75 75) u85 85) u99 99)⟩,⟨Z941,(R u112 Z2273 112),Z3988,(R (R Z7604 u83 83) u99 99)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R u112 Z2481 112),Z4994,(R (R (R Z1410 u75 75) u83 83) u89 89)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1786 u33 33) u51 51),(R Z3156 u117 117),(R Z7138 u99 99)⟩,⟨Z590,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3619,(R (R Z7367 u75 75) u99 99)⟩,⟨(R (R Z1068 u5 5) u17 17),Z2334,Z4224,(R (R Z7652 u85 85) u99 99)⟩,⟨Z1471,(R u49 Z2699 49),(R (R Z6258 u75 75) u99 99),Z1471⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1897 u5 5) u33 33),Z3258,(R (R Z7216 u83 83) u89 89)⟩,⟨Z671,Z2169,Z3756,(R Z7421 u83 83)⟩,⟨(R u32 Z1203 32),(R u112 Z2375 112),Z4528,(R (R Z7699 u89 89) u99 99)⟩,⟨(R u96 Z1547 96),(R u118 Z2870 118),(R Z6811 u83 83),(R u96 Z1547 96)⟩⟩,⟨⟨Z383,(R u118 Z1969 118),Z3412,(R Z7299 u75 75)⟩,⟨Z765,Z2203,Z3854,(R (R Z7571 u83 83) u85 85)⟩,⟨Z1307,(R u112 Z2429 112),Z4676,(R Z7775 u99 99)⟩,⟨(R u96 Z1603 96),Z2991,(R Z6964 u83 83),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u96 Z1608 96),(R Z2998 u114 114),(R Z7007 u99 99)⟩,⟨(R u65 Z437 65),Z1993,Z3434,(R (R (R Z7321 u75 75) u83 83) u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2237 u75 75) u99 99),Z3868,(R (R Z7588 u83 83) u99 99)⟩,⟨(R u82 Z1350 82),(R u112 Z2434 112),Z4737,(R Z7795 u99 99)⟩⟩,⟨⟨Z161,(R (R Z1733 u33 33) u50 50),Z3101,(R (R Z7098 u83 83) u99 99)⟩,⟨(R Z510 u66 66),(R u48 Z2048 48),Z3536,(R (R Z7342 u75 75) u85 85)⟩,⟨(R Z1010 u18 18),(R u112 Z2285 112),Z4044,(R Z7614 u83 83)⟩,⟨(R u32 Z1419 32),Z2628,Z5163,(R u32 Z1419 32)⟩⟩,⟨⟨Z262,Z1856,(R u118 Z3189 118),(R Z7144 u99 99)⟩,⟨Z618,Z2133,Z3649,(R Z7380 u75 75)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z2341,Z4308,(R (R Z7659 u85 85) u99 99)⟩,⟨Z1486,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6416 u83 83) u99 99),Z1486⟩⟩,⟨⟨Z310,(R Z1923 u117 117),(R u112 (R u96 Z3300 96) 112),(R (R Z7239 u89 89) u99 99)⟩,⟨Z704,Z2178,Z3767,(R (R Z7435 u89 89) u99 99)⟩,⟨(R u96 Z1232 96),(R u112 Z2386 112),Z4568,(R Z7711 u89 89)⟩,⟨(R u96 Z1559 96),(R u113 Z2927 113),(R Z6832 u89 89),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u96 Z1643 96),Z3031,(R Z7044 u99 99)⟩,⟨Z459,Z2017,Z3445,(R (R Z7325 u75 75) u83 83)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2243 48),Z3874,(R Z7596 u83 83)⟩,⟨Z1362,(R u48 Z2466 48),Z4923,Z1362⟩⟩,⟨⟨Z187,(R Z1759 u114 114),Z3114,(R Z7118 u89 89)⟩,⟨Z522,(R u112 Z2067 112),Z3560,(R Z7355 u75 75)⟩,⟨(R u82 Z1029 82),Z2312,Z4100,(R (R Z7633 u85 85) u89 89)⟩,⟨(R u96 Z1450 96),Z2674,Z5256,(R u96 Z1450 96)⟩⟩,⟨⟨Z282,Z1860,Z3248,(R Z7178 u75 75)⟩,⟨(R (R Z644 u5 5) u9 9),Z2144,Z3668,(R (R Z7412 u83 83) u89 89)⟩,⟨Z1148,(R u48 Z2352 48),Z4416,(R Z7666 u85 85)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2787,(R Z6739 u99 99),(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨(R Z349 u67 67),Z1955,Z3322,(R Z7258 u99 99)⟩,⟨Z719,Z2183,Z3774,Z7452⟩,⟨(R u96 Z1242 96),(R u48 Z2403 48),Z4604,(R Z7740 u99 99)⟩,⟨(R u32 Z1577 32),(R Z2942 u89 89),(R Z6904 u83 83),(R u32 Z1577 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u96 Z1649 96),(R Z3050 u115 115),(R Z7058 u75 75)⟩,⟨(R (R Z484 u2 2) u9 9),(R Z2024 u99 99),Z3501,(R (R Z7330 u75 75) u83 83)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u48 Z2260 48),Z3976,(R (R Z7601 u83 83) u99 99)⟩,⟨Z1385,(R u112 Z2474 112),Z4936,Z1385⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u3 Z1772 3),(R Z3152 u117 117),(R Z7128 u99 99)⟩,⟨(R u3 Z532 3),(R u112 Z2074 112),Z3613,(R (R Z7363 u75 75) u99 99)⟩,⟨Z1044,Z2326,Z4168,(R (R Z7643 u85 85) u99 99)⟩,⟨(R u96 Z1457 96),(R u49 Z2693 49),(R Z6183 u83 83),(R u96 Z1457 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1879,Z3252,(R Z7185 u75 75)⟩,⟨Z666,Z2162,Z3704,(R Z7416 u83 83)⟩,⟨Z1194,(R u48 Z2362 48),Z4516,(R Z7696 u89 89)⟩,⟨(R u32 Z1523 32),(R (R Z2835 u115 115) u117 117),(R (R Z6770 u75 75) u99 99),(R u32 Z1523 32)⟩⟩,⟨⟨Z379,Z1963,Z3380,(R (R Z7295 u75 75) u85 85)⟩,⟨Z735,Z2187,Z3842,(R Z7460 u99 99)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2410 48),Z4656,(R Z7772 u99 99)⟩,⟨(R u96 Z1600 96),(R (R Z2970 u50 50) u57 57),(R (R Z6960 u83 83) u89 89),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨Z141,(R u113 (R u65 Z1704 65) 113),Z3080,(R Z7064 u75 75)⟩,⟨Z504,(R u48 Z2032 48),Z3521,(R (R Z7335 u75 75) u85 85)⟩,⟨(R u3 Z944 3),(R u112 Z2274 112),Z4004,(R Z7605 u83 83)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R u112 Z2487 112),Z5000,(R (R (R Z1412 u75 75) u83 83) u89 89)⟩⟩,⟨⟨(R u65 Z231 65),Z1818,(R Z3157 u117 117),(R Z7139 u99 99)⟩,⟨Z591,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3632,(R (R Z7368 u75 75) u99 99)⟩,⟨Z1095,Z2335,Z4232,(R (R Z7653 u85 85) u99 99)⟩,⟨Z1477,(R u49 Z2700 49),(R (R Z6260 u75 75) u99 99),Z1477⟩⟩,⟨⟨(R Z299 u66 66),Z1899,Z3262,(R Z7217 u83 83)⟩,⟨Z676,Z2170,Z3759,(R Z7422 u83 83)⟩,⟨(R u32 Z1206 32),(R u112 Z2376 112),Z4532,(R (R Z7701 u89 89) u99 99)⟩,⟨(R u96 Z1548 96),(R u118 Z2878 118),(R Z6816 u83 83),(R u96 Z1548 96)⟩⟩,⟨⟨Z392,(R u118 Z1970 118),Z3418,(R Z7304 u75 75)⟩,⟨Z770,Z2204,Z3855,(R (R Z7578 u83 83) u89 89)⟩,⟨Z1317,(R u112 Z2430 112),Z4688,(R Z7778 u99 99)⟩,⟨(R u96 Z1604 96),(R Z2993 u114 114),(R Z6969 u83 83),(R u96 Z1604 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1624,Z3018,(R Z7008 u99 99)⟩,⟨(R u65 Z441 65),Z1996,Z3436,(R (R Z7322 u75 75) u83 83)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2239 u75 75) u99 99),Z3869,(R Z7590 u83 83)⟩,⟨(R u82 Z1351 82),(R u112 Z2435 112),Z4743,Z7802⟩⟩,⟨⟨Z184,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3103,(R Z7100 u83 83)⟩,⟨(R Z511 u66 66),(R u112 Z2058 112),Z3553,(R (R (R Z7344 u75 75) u89 89) u99 99)⟩,⟨(R Z1015 u18 18),(R u112 Z2286 112),Z4080,(R Z7615 u83 83)⟩,⟨(R u32 Z1430 32),Z2671,Z5176,(R u32 Z1430 32)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z1857,Z3190,(R (R Z7175 u75 75) u83 83)⟩,⟨Z621,Z2134,Z3661,(R Z7382 u75 75)⟩,⟨(R u82 Z1138 82),Z2342,Z4344,(R Z7660 u85 85)⟩,⟨Z1502,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6595 u99 99),Z1502⟩⟩,⟨⟨Z320,Z1924,(R u112 (R u96 Z3306 96) 112),(R Z7241 u89 89)⟩,⟨Z707,Z2179,Z3769,(R Z7437 u89 89)⟩,⟨(R u96 Z1235 96),(R u112 Z2389 112),Z4572,(R Z7733 u99 99)⟩,⟨(R u96 Z1560 96),(R u113 Z2930 113),(R Z6835 u89 89),(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u96 Z1644 96),Z3032,(R (R Z7055 u75 75) u83 83)⟩,⟨Z472,Z2018,Z3447,(R (R Z7326 u75 75) u83 83)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2247 48),Z3875,(R (R Z7597 u83 83) u99 99)⟩,⟨Z1374,(R u48 Z2471 48),Z4927,Z1374⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1761 u66 66) u114 114),Z3121,(R (R Z7119 u89 89) u99 99)⟩,⟨(R u3 Z529 3),(R u112 Z2070 112),Z3561,(R Z7359 u75 75)⟩,⟨(R u82 Z1030 82),Z2313,Z4116,(R (R (R Z7634 u85 85) u89 89) u99 99)⟩,⟨(R u96 Z1451 96),(R (R Z2676 u114 114) u115 115),Z5695,(R u96 Z1451 96)⟩⟩,⟨⟨Z287,(R Z1865 u99 99),Z3249,(R (R Z7179 u75 75) u99 99)⟩,⟨Z651,Z2145,Z3697,(R Z7413 u83 83)⟩,⟨Z1161,(R u48 Z2359 48),Z4476,(R Z7672 u85 85)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z2813 u51 51),(R (R Z6766 u75 75) u83 83),(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨(R Z351 u67 67),(R u118 Z1956 118),Z3328,(R Z7261 u99 99)⟩,⟨Z720,Z2184,Z3821,(R Z7453 u99 99)⟩,⟨(R u96 Z1244 96),(R u48 Z2406 48),Z4616,Z7747⟩,⟨(R u32 Z1580 32),Z2946,(R (R Z6919 u75 75) u83 83),(R u32 Z1580 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R u96 Z1652 96),(R Z3051 u115 115),(R (R Z7059 u75 75) u99 99)⟩,⟨Z491,(R Z2025 u99 99),Z3503,(R (R Z7331 u75 75) u83 83)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u48 Z2261 48),Z3980,(R (R Z7602 u83 83) u99 99)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u112 Z2477 112),Z4971,(R (R (R Z1407 u75 75) u83 83) u89 89)⟩⟩,⟨⟨(R u65 Z221 65),(R u3 Z1774 3),(R Z3153 u117 117),Z7136⟩,⟨Z565,(R u112 Z2076 112),Z3615,(R (R Z7364 u75 75) u99 99)⟩,⟨(R (R Z1065 u5 5) u17 17),Z2331,Z4184,(R Z7645 u85 85)⟩,⟨(R u96 Z1458 96),(R u49 Z2694 49),(R (R Z6242 u75 75) u83 83),(R u96 Z1458 96)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1894 u5 5) u33 33),Z3253,(R Z7186 u75 75)⟩,⟨Z669,Z2164,Z3706,(R Z7417 u83 83)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u48 Z2363 48),Z4520,(R (R Z7697 u89 89) u99 99)⟩,⟨(R u32 Z1535 32),(R (R Z2839 u115 115) u117 117),(R Z6784 u99 99),(R u32 Z1535 32)⟩⟩,⟨⟨Z380,(R u118 Z1966 118),Z3392,(R Z7297 u75 75)⟩,⟨Z749,Z2188,Z3847,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2411 48),Z4664,(R Z7773 u99 99)⟩,⟨(R u96 Z1601 96),(R (R Z2971 u50 50) u57 57),(R Z6961 u83 83),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨Z158,(R u113 (R u65 Z1705 65) 113),Z3081,(R Z7067 u75 75)⟩,⟨(R Z506 u66 66),(R u48 Z2035 48),Z3522,(R (R Z7336 u75 75) u85 85)⟩,⟨(R u3 Z953 3),(R u112 Z2279 112),Z4012,(R Z7608 u83 83)⟩,⟨Z1413,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5001,Z1413⟩⟩,⟨⟨(R u65 Z233 65),Z1821,Z3158,(R Z7141 u99 99)⟩,⟨(R Z612 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3637,(R (R Z7369 u75 75) u99 99)⟩,⟨Z1098,Z2338,Z4260,(R (R Z7654 u85 85) u99 99)⟩,⟨Z1483,(R u118 Z2774 118),(R Z6313 u99 99),Z1483⟩⟩,⟨⟨Z300,(R Z1918 u117 117),(R u48 (R u32 Z3274 32) 48),(R (R Z7218 u83 83) u99 99)⟩,⟨Z694,Z2171,Z3763,(R Z7424 u85 85)⟩,⟨(R u32 Z1209 32),(R u112 Z2377 112),Z4536,(R (R Z7702 u89 89) u99 99)⟩,⟨(R u96 Z1556 96),Z2891,(R (R Z6820 u85 85) u99 99),(R u96 Z1556 96)⟩⟩,⟨⟨Z403,Z1972,Z3420,(R Z7305 u75 75)⟩,⟨(R Z773 u75 75),Z2205,Z3856,(R (R (R Z7579 u83 83) u89 89) u99 99)⟩,⟨(R Z1333 u18 18),(R u112 Z2431 112),Z4692,(R Z7780 u99 99)⟩,⟨(R u96 Z1605 96),(R Z2994 u114 114),(R Z6975 u85 85),(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R u32 Z1640 32),(R (R Z3021 u51 51) u57 57),Z7035⟩,⟨(R u65 Z450 65),Z2006,Z3437,(R (R (R Z7323 u75 75) u83 83) u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2240 u75 75) u99 99),Z3870,(R Z7594 u83 83)⟩,⟨(R u82 Z1353 82),(R u112 Z2436 112),Z4904,Z7814⟩⟩,⟨⟨Z185,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3104,(R Z7106 u83 83)⟩,⟨Z518,(R u112 Z2061 112),Z3557,(R (R Z7345 u75 75) u89 89)⟩,⟨(R u82 Z1027 82),(R u112 Z2287 112),Z4084,(R Z7616 u83 83)⟩,⟨(R u96 Z1440 96),Z2672,Z5248,(R u96 Z1440 96)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1858,Z3207,(R (R Z7176 u75 75) u85 85)⟩,⟨Z628,Z2135,Z3665,(R Z7396 u75 75)⟩,⟨(R u118 (R u82 Z1139 82) 118),Z2343,Z4396,(R Z7663 u85 85)⟩,⟨Z1508,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6732 u75 75),Z1508⟩⟩,⟨⟨(R Z347 u67 67),Z1931,(R u112 (R u96 Z3309 96) 112),(R Z7248 u99 99)⟩,⟨Z715,Z2180,Z3771,(R Z7441 u89 89)⟩,⟨(R u96 Z1238 96),(R u112 Z2390 112),Z4584,(R Z7734 u99 99)⟩,⟨(R u96 Z1561 96),(R u113 Z2933 113),(R Z6838 u89 89),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u96 Z1645 96),(R Z3046 u115 115),(R (R Z7056 u75 75) u85 85)⟩,⟨Z478,Z2019,Z3452,(R (R Z7328 u75 75) u83 83)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2249 48),Z3876,(R (R Z7598 u83 83) u99 99)⟩,⟨Z1375,(R u112 Z2472 112),Z4929,Z1375⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1762 u66 66) u114 114),(R Z3130 u57 57),(R Z7121 u89 89)⟩,⟨(R u3 Z530 3),(R u112 Z2071 112),Z3564,(R Z7361 u75 75)⟩,⟨(R u82 Z1031 82),Z2314,Z4148,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u96 Z1452 96),(R (R Z2677 u114 114) u115 115),Z5800,(R u96 Z1452 96)⟩⟩,⟨⟨Z289,(R Z1869 u99 99),Z3250,(R Z7180 u75 75)⟩,⟨Z660,Z2146,Z3701,(R (R Z7414 u83 83) u99 99)⟩,⟨Z1173,(R u48 Z2360 48),Z4492,(R Z7684 u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),Z2821,(R (R Z6768 u75 75) u89 89),(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨(R Z352 u67 67),(R u118 Z1960 118),Z3339,(R Z7263 u99 99)⟩,⟨Z721,Z2185,Z3823,(R Z7454 u99 99)⟩,⟨(R u96 Z1245 96),(R u48 Z2408 48),Z4628,(R Z7769 u99 99)⟩,⟨(R u32 Z1581 32),Z2965,(R (R Z6920 u75 75) u85 85),(R u32 Z1581 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R u96 Z1658 96),Z3052,(R Z7060 u75 75)⟩,⟨Z498,(R Z2026 u99 99),Z3512,(R (R Z7333 u75 75) u85 85)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u112 Z2269 112),Z3984,(R (R Z7603 u83 83) u99 99)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u112 Z2478 112),Z4992,(R (R Z1409 u75 75) u89 89)⟩⟩,⟨⟨(R u65 Z225 65),(R u3 Z1783 3),(R Z3155 u117 117),(R Z7137 u99 99)⟩,⟨Z588,Z2083,Z3617,(R (R Z7366 u75 75) u99 99)⟩,⟨(R (R Z1067 u5 5) u17 17),Z2332,Z4192,(R Z7651 u85 85)⟩,⟨Z1466,(R u49 Z2698 49),(R (R Z6244 u75 75) u83 83),Z1466⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1896 u5 5) u33 33),Z3257,(R Z7191 u89 89)⟩,⟨Z670,Z2167,Z3708,(R Z7420 u83 83)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u48 Z2364 48),Z4524,(R (R Z7698 u89 89) u99 99)⟩,⟨(R u96 Z1546 96),(R u118 Z2867 118),(R (R Z6809 u83 83) u99 99),(R u96 Z1546 96)⟩⟩,⟨⟨Z382,(R u118 Z1967 118),Z3399,(R (R Z7298 u75 75) u99 99)⟩,⟨Z764,Z2189,Z3852,(R (R (R Z7569 u83 83) u85 85) u99 99)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2428 112),Z4668,(R Z7774 u99 99)⟩,⟨(R u96 Z1602 96),Z2988,(R (R Z6962 u83 83) u99 99),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨Z159,Z1712,Z3092,(R Z7069 u83 83)⟩,⟨(R Z507 u66 66),(R u48 Z2041 48),Z3524,(R (R Z7339 u75 75) u85 85)⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2280 112),Z4024,(R Z7611 u83 83)⟩,⟨(R u32 Z1414 32),(R u113 Z2518 113),Z5061,(R u32 Z1414 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1822,(R Z3179 u54 54),(R Z7142 u99 99)⟩,⟨(R Z614 u75 75),Z2110,Z3639,(R Z7370 u75 75)⟩,⟨Z1103,Z2339,Z4276,(R (R Z7657 u85 85) u99 99)⟩,⟨Z1484,(R u118 Z2776 118),(R Z6315 u99 99),Z1484⟩⟩,⟨⟨Z308,(R Z1920 u117 117),(R u48 (R u32 Z3280 32) 48),(R Z7220 u83 83)⟩,⟨Z695,Z2176,Z3764,(R (R Z7425 u85 85) u99 99)⟩,⟨(R u32 Z1218 32),(R u112 Z2378 112),Z4548,(R (R Z7703 u89 89) u99 99)⟩,⟨(R u96 Z1557 96),(R u113 Z2921 113),(R Z6829 u89 89),(R u96 Z1557 96)⟩⟩,⟨⟨Z404,Z1989,Z3432,(R Z7306 u75 75)⟩,⟨(R Z775 u75 75),Z2209,Z3861,(R (R Z7581 u83 83) u89 89)⟩,⟨(R u82 Z1347 82),(R u112 Z2432 112),Z4732,(R Z7781 u99 99)⟩,⟨(R u96 Z1606 96),(R Z2996 u114 114),(R Z6981 u85 85),(R u96 Z1606 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13071 ok13071)
