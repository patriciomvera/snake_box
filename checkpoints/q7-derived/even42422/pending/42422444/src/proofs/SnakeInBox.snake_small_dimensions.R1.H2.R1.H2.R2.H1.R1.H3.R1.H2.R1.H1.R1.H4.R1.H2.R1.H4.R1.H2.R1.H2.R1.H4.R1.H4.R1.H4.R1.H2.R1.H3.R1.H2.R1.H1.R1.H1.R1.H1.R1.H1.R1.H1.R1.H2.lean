import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987276527599660) (lf 57349) (lf 57349)) (node (lf 11879702673) (lf 6715389554328785485864) (lf 11879702673) (lf 11879702673)) (node (lf 1761481) (lf 74770146476040) (lf 1761481) (lf 1761481)) (node (lf 3309863) (lf 891795194289618966) (lf 3309863) (lf 3309863))) (node (node (lf 43433863667727) (lf 918844288233209928) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 9371846803936382615596) (lf 12416639157) (lf 12416639157)) (node (lf 66528037642281) (lf 1062926485121449996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 108858631045156) (lf 3375457) (lf 3375457))) (node (node (lf 84626873552489231146975240) (lf 7379382255796850196496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9371806279240076607646) (lf 7896161328929044070458) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139104933028083) (lf 1071934784022134798) (lf 139104933028083) (lf 139104933028083)) (node (lf 1116982327450206224) (lf 1126034055449444390) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 26940786663461) (lf 8043600154838469885976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1108019656671526945) (lf 1695823) (lf 1695823)) (node (lf 1139548161054703804) (lf 945837291111743508) (lf 1139548161054703804) (lf 1139548161054703804)) (node (lf 810737553727979550) (lf 1126035154961088580) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 4630683653) (lf 1116988376039227438) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 7527091329569755938856) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844770185290) (lf 1062924286098440200) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3424565) (lf 1107967979624923158) (lf 3424565) (lf 3424565))) (node (node (lf 79724190736521) (lf 954875284275494988) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751533025091634) (lf 7822230230848925761582) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68726792233005) (lf 9076861010750892507148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211639) (lf 134148204068900) (lf 3211639) (lf 3211639))) (node (node (lf 12550660253) (lf 7379508356586416799760) (lf 12550660253) (lf 12550660253)) (node (lf 46734412161093) (lf 74775448141832) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905775538391) (lf 9076897040647423164430) (lf 136905775538391) (lf 136905775538391)) (node (lf 878301993096364056) (lf 1062958370958917674) (lf 878301993096364056) (lf 878301993096364056))) (node (node (lf 1342097980676988938) (lf 7379454319987958022172) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1071970524325265550) (lf 639585918440816648) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204511707326) (lf 1071938082557460500) (lf 140204511707326) (lf 140204511707326)) (node (lf 1116982328389730334) (lf 9076870056433054236754) (lf 1116982328389730334) (lf 1116982328389730334)))) (node (node (node (lf 110511187435657) (lf 1080962877555081268) (lf 110511187435657) (lf 110511187435657)) (node (lf 134152768102548) (lf 8043699242826365239336) (lf 134152768102548) (lf 134152768102548)) (node (lf 6376087639) (lf 9003083039456151584776) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 135247849373732) (lf 3227975) (lf 3227975))) (node (node (lf 29139004497941) (lf 963886881576763476) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 7822338320538517733428) (lf 12685107381) (lf 12685107381)) (node (lf 140203907735759) (lf 675618012786769934) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 111055640870950) (lf 3416479) (lf 3416479))) (node (node (lf 12684861581) (lf 6346436649659320827928) (lf 12684861581) (lf 12684861581)) (node (lf 117661570228418) (lf 1107966880112713748) (lf 117661570228418) (lf 117661570228418)) (node (lf 16712130745) (lf 891794094777729044) (lf 16712130745) (lf 16712130745)) (node (lf 1135014318682636312) (lf 108858631045170) (lf 1135014318682636312) (lf 1135014318682636312))) (node (node (lf 129754184654988) (lf 6863008536317934354460) (lf 129754184654988) (lf 129754184654988)) (node (lf 1089990970819895490) (lf 675614713312362504) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 3514795) (lf 82470351699990) (lf 3514795) (lf 3514795)) (lf 900827139132686376))) (node (node (node (lf 42334217805837) (lf 1144014371850010678) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322647) (lf 7896017206044386557996) (lf 135802505322647) (lf 135802505322647)) (node (lf 1925315) (lf 7305586270103599759372) (lf 1925315) (lf 1925315)) (node (lf 3227987) (lf 6979731492) (lf 3227987) (lf 3227987))) (node (node (lf 47832447000599) (lf 1144031966183538774) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 7896107283534492270646) (lf 4228309039) (lf 4228309039)) (node (lf 132507124990128) (lf 1107963581577854990) (lf 132507124990128) (lf 132507124990128)) (node (lf 756694357259911184) (lf 108858631045158) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 270353) (lf 9371720692151699734552) (lf 270353) (lf 270353)) (node (lf 1053955576194228418) (lf 135248588226596) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9372081034555501134042) (lf 1125981278890672148) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 927848736091652124) (lf 1108019656671526962) (lf 927848736091652124) (lf 927848736091652124))) (node (node (lf 130853696299150) (lf 9298113862040845713436) (lf 130853696299150) (lf 130853696299150)) (node (lf 47834326425623) (lf 74773770305544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 1125982378402299926) (lf 3490073) (lf 3490073)) (lf 878300894926897196)))) (node (node (node (node (lf 155655) (lf 878300895061114926) (lf 155655) (lf 155655)) (node (lf 16174686381) (lf 9371720700947792756776) (lf 16174686381) (lf 16174686381)) (node (lf 2040021) (lf 1098953083654062088) (lf 2040021) (lf 2040021)) (node (lf 3195179) (lf 1107967979624628246) (lf 3195179) (lf 3195179))) (node (node (lf 113810124972175) (lf 963880282359513160) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 9371864818334892130348) (lf 12416622761) (lf 12416622761)) (node (lf 16846266603) (lf 909804095509184524) (lf 16846266603) (lf 16846266603)) (node (lf 3490145) (lf 1107994367903711268) (lf 3490145) (lf 3490145))) (node (node (lf 10330428900450345582600) (lf 6641584550441164013584) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 401441) (lf 9371927876426256826426) (lf 401441) (lf 401441)) (node (lf 139104664330421) (lf 1071934784022282254) (lf 139104664330421) (lf 139104664330421)) (node (lf 878287699444989976) (lf 129749620244522) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 57727112241161) (lf 9371783742546483036184) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 630578717038575624) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089087) (lf 1098959680724041748) (lf 2089087) (lf 2089087)) (node (lf 878304192522305566) (lf 9076743949046417866822) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 1543626759) (lf 878301994975412276) (lf 1543626759) (lf 1543626759)) (node (lf 29140480991253) (lf 7379535391378320605224) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119115) (lf 9002902895471056437256) (lf 16846119115) (lf 16846119115)) (node (lf 3391803) (lf 9076897045045469675542) (lf 3391803) (lf 3391803))) (node (node (lf 792713258540826760) (lf 1117004868713644108) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 137451705696443) (lf 6863008549512073887796) (lf 137451705696443) (lf 137451705696443)) (node (lf 132507057627309) (lf 666610812592488462) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408249) (lf 1099008059235991588) (lf 3408249) (lf 3408249))) (node (node (lf 12483543196) (lf 7896107262643771342864) (lf 12483543196) (lf 12483543196)) (node (lf 5167947781) (lf 76968230133772) (lf 5167947781) (lf 5167947781)) (node (lf 140204310192311) (lf 675621311321653268) (lf 140204310192311) (lf 140204310192311)) (node (lf 900827138058944536) (lf 129749620686890) (lf 900827138058944536) (lf 900827138058944536))) (node (node (lf 26941055131685) (lf 9371702679952213475356) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465169) (lf 9002650693891923230728) (lf 5436465169) (lf 5436465169)) (node (lf 1056889) (lf 9076861015148939018260) (lf 1056889) (lf 1056889)) (node (lf 1144021518340046878) (lf 1108016358136594536) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 109962438246537) (lf 837769597188259894) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339772698647) (lf 9371900844932887904296) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054863) (lf 9002650696090946486284) (lf 6376054863) (lf 6376054863)) (node (lf 3457353) (lf 108856349114404) (lf 3457353) (lf 3457353))) (node (node (lf 99516339658901) (lf 1117009266760155220) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 9298113875234985246772) (lf 12685058221) (lf 12685058221)) (node (lf 1144046262788374734) (lf 9076473702282449567758) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3359103) (lf 134148203626534) (lf 3359103) (lf 3359103))) (node (node (lf 10551816850933027094542) (lf 7379454317788934766616) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 57729259986953) (lf 8657387556) (lf 57729259986953) (lf 57729259986953)) (node (lf 69827377979483) (lf 1062930883167944724) (lf 69827377979483) (lf 69827377979483)) (node (lf 878288799225069596) (lf 1062960569982206002) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 26941189349391) (lf 9371765730346996776988) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734814781461) (lf 675614715459846152) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408145) (lf 1107967979624366102) (lf 3408145) (lf 3408145)) (lf 954855490918711336))) (node (node (node (lf 112711552966797) (lf 918841538850160698) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682399894) (lf 7379517379178834346028) (lf 135252682399894) (lf 135252682399894)) (node (lf 1597603) (lf 76970377641996) (lf 1597603) (lf 1597603)) (node (lf 3375445) (lf 135247849472036) (lf 3375445) (lf 3375445))) (node (node (lf 84023517438318590189256710) (lf 1135039058432458864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341871) (lf 7822338321638029361206) (lf 8523341871) (lf 8523341871)) (node (lf 16846332147) (lf 1071934784022036494) (lf 16846332147) (lf 16846332147)) (node (lf 810737552788455440) (lf 1071967769371164710) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 2751766533) (lf 6715425574329711493144) (lf 2751766533) (lf 2751766533)) (node (lf 59928551710789) (lf 130849265991713) (lf 59928551710789) (lf 59928551710789)) (node (lf 2072701) (lf 945837291111530516) (lf 2072701) (lf 2072701)) (node (lf 963877533110681628) (lf 945864778902454340) (lf 963877533110681628) (lf 963877533110681628))) (node (node (lf 3288719405) (lf 7600815249972386922526) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248672278) (lf 1107960283042971656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3440925) (lf 82470351749142) (lf 3440925) (lf 3440925)) (lf 878304193461829676)))) (node (node (node (node (lf 872488965) (lf 918829992434565166) (lf 872488965) (lf 872488965)) (node (lf 8855234388183685070992) (lf 7379508369780556333096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2039961) (lf 945830694041829384) (lf 2039961) (lf 2039961)) (node (lf 3326251) (lf 9076689879462610255894) (lf 3326251) (lf 3326251))) (node (node (lf 113260302041231) (lf 1080973872671359048) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622825) (lf 9298113870836938735660) (lf 16711622825) (lf 16711622825)) (node (lf 16846250187) (lf 1098955282677383180) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 1071967769371164708) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 7822176171160722800656) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564849) (lf 7896161336625625464904) (lf 1564849) (lf 1564849)) (node (lf 1135041812513849524) (lf 8781596013080202592270) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 878294296514854936) (lf 108856349327402) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 89464347826477860678565896) (lf 8043681219631762702360) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532717255) (lf 630578721601978376) (lf 131405532717255) (lf 131405532717255)) (node (lf 115457138711704186097745982) (lf 9002902902068126203924) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (node (lf 918841536971112478) (lf 9076870049835984470086) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 4764917767) (lf 918833290969448500) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 7600959370658021179432) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 9002920909869565952008) (lf 8389369947) (lf 8389369947)) (node (lf 3408193) (lf 3355754532) (lf 3408193) (lf 3408193))) (node (node (lf 96766755176584) (lf 954876381639639118) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094124061) (lf 7896026217641687826484) (lf 4094124061) (lf 4094124061)) (node (lf 1080994218401956012) (lf 7748299121773691174926) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3506553) (lf 1108016358136594468) (lf 3506553) (lf 3506553))) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 78073983025166) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144050661371592886) (lf 7748308132271480815636) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 954852741401444376) (lf 1108019656671526954) (lf 954852741401444376) (lf 954852741401444376))) (node (node (lf 59926403964941) (lf 7822194192156302082076) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 666607514191822856) (lf 5436416017) (lf 5436416017)) (node (lf 3227907) (lf 9224470996535902896148) (lf 3227907) (lf 3227907)) (lf 878297596123529256))) (node (node (node (lf 5033271307) (lf 927841589735833654) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 9372062974519473537064) (lf 65424633258023) (lf 65424633258023)) (node (lf 6375989279) (lf 666609714020384780) (lf 6375989279) (lf 6375989279)) (node (lf 3293515) (lf 130849266024484) (lf 3293515) (lf 3293515))) (node (node (lf 116558702772373) (lf 1144030866671910996) (lf 116558702772373) (lf 116558702772373)) (node (lf 16980091053) (lf 9371927873127721943092) (lf 16980091053) (lf 16980091053)) (node (lf 1144045712696787118) (lf 78068681310222) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3473791) (lf 115454224400422) (lf 3473791) (lf 3473791))) (node (node (lf 86441664369572614550765582) (lf 7895963151853741735960) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 8657600548) (lf 13490512009) (lf 13490512009)) (node (lf 1702429936633724986) (lf 1125981278890655764) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 783715955829489692) (lf 1062964968028782642) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 61027123585067) (lf 7822320292945868685340) (lf 61027123585067) (lf 61027123585067)) (node (lf 12544308438262509879316) (lf 9076473698983914684424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3522833) (lf 891795194289373206) (lf 3522833) (lf 3522833)) (lf 981877088682983464))) (node (node (node (lf 112161730035853) (lf 954870335869190202) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655833) (lf 9371765739143089799212) (lf 3825655833) (lf 3825655833)) (node (lf 860229) (lf 76972793561100) (lf 860229) (lf 860229)) (node (lf 3424599) (lf 6979878948) (lf 3424599) (lf 3424599))) (node (node (lf 118208171548823) (lf 1144052854756982908) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 9371900852629469298742) (lf 12819325087) (lf 12819325087)) (node (lf 16846315731) (lf 78068681359374) (lf 16846315731) (lf 16846315731)) (node (lf 900809545336029200) (lf 129749620686886) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 10773132750418941878276) (lf 7822230218754297856024) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 100344237589254090412032012) (lf 115454224400417) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 114852675792889672658288700) (lf 891794094777843732) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1135014318951071772) (lf 111057654333508) (lf 1135014318951071772) (lf 1135014318951071772))) (node (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 14430134423) (lf 891787497707978760) (lf 14430134423) (lf 14430134423)) (node (lf 3408159) (lf 82467935895574) (lf 3408159) (lf 3408159)) (lf 918841537910636588)))) (node (node (node (node (lf 1409392645) (lf 954870335063883822) (lf 1409392645) (lf 1409392645)) (node (lf 1378131176279400466) (lf 8043591156435308150824) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 52232909905995) (lf 1098953083654127624) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277107) (lf 8707809041183276679190) (lf 3277107) (lf 3277107))) (node (node (lf 9346855575561) (lf 1144024267454660680) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064487979) (lf 9371927868729675431980) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727060930637) (lf 8707754992490189996044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457393) (lf 1098993765584617508) (lf 3457393) (lf 3457393))) (node (node (lf 10268876937) (lf 7379472327789397770256) (lf 10268876937) (lf 10268876937)) (node (lf 104466222612656) (lf 9298113888429124780108) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528440148023) (lf 1098956382189453326) (lf 66528440148023) (lf 66528440148023)) (node (lf 878297595049787416) (lf 130849266237482) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 12349415560) (lf 7896161310237346398232) (lf 12349415560) (lf 12349415560)) (node (lf 130855776895174) (lf 639585916293333000) (lf 130855776895174) (lf 130855776895174)) (node (lf 140204578824383) (lf 8707809040083765051412) (lf 140204578824383) (lf 140204578824383)) (node (lf 963859941058854942) (lf 9076897073632771997770) (lf 963859941058854942) (lf 963859941058854942)))) (node (node (node (lf 40133852274697) (lf 954870335466537012) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702591025301) (lf 9371846801737359360040) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 1071931485487693832) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 6979633188) (lf 3522881) (lf 3522881))) (node (node (lf 3422740499) (lf 1135020366734786638) (lf 3422740499) (lf 3422740499)) (node (lf 8389107765) (lf 9371783757939645825076) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574767) (lf 9076464695083194810382) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277179) (lf 1126035154961088548) (lf 3277179) (lf 3277179))) (node (node (lf 10478164998020239958028) (lf 8855139800492854706200) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468220762757849094) (lf 81368424128532) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13872528070710259515448) (lf 81366410887188) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 981874339165716504) (lf 129749620391986) (lf 981874339165716504) (lf 981874339165716504))) (node (node (lf 130304007577741) (lf 7527082315773431414812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1522266157712302098) (lf 666607518621007880) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 3326211) (lf 82467935780886) (lf 3326211) (lf 3326211)) (lf 878301994170105896))) (node (node (node (lf 1155085) (lf 981884785264377910) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 6862999537914772619308) (lf 65424633159703) (lf 65424633159703)) (node (lf 778273) (lf 9076464693983683182604) (lf 778273) (lf 778273)) (node (lf 3457359) (lf 4563812388) (lf 3457359) (lf 3457359))) (node (node (lf 1237015) (lf 1117010366271782998) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 7896044233139708969014) (lf 4228341815) (lf 4228341815)) (node (lf 111225898279995991730552880) (lf 945833992576598030) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 878285499884830736) (lf 135247849619494) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 104464276177038) (lf 7379472332187444281368) (lf 104464276177038) (lf 104464276177038)) (node (lf 1486230763086635018) (lf 129749620129825) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139105067229403) (lf 81370840088596) (lf 139105067229403) (lf 139105067229403)) (node (lf 900809546141335580) (lf 135247849914418) (lf 900809546141335580) (lf 900809546141335580))) (node (node (lf 131403519221903) (lf 9298077833243826683932) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416725) (lf 74771354386440) (lf 16443416725) (lf 16443416725)) (node (lf 3375385) (lf 1062931982679588886) (lf 3375385) (lf 3375385)) (lf 1144006675268616232))) (node (node (node (lf 43433863553039) (lf 1135009371618508858) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 958533) (lf 1125976880844144652) (lf 958533) (lf 958533)) (node (lf 3440987) (lf 135247849619492) (lf 3440987) (lf 3440987))) (node (node (lf 117659959230615) (lf 6420151563962208682000) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325175) (lf 7896107285733515526202) (lf 17114325175) (lf 17114325175)) (node (lf 8121131061) (lf 1098956382188945422) (lf 8121131061) (lf 8121131061)) (node (lf 954852740864573456) (lf 1108015258624950310) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 1324083581899038726) (lf 7379517368183718068248) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13758972044) (lf 108858631045153) (lf 13758972044) (lf 13758972044)) (node (lf 139105067245757) (lf 1071938082557018132) (lf 139105067245757) (lf 139105067245757)) (node (lf 774708756708950046) (lf 130849266532420) (lf 774708756708950046) (lf 774708756708950046))) (node (node (lf 7583703081) (lf 7379517371482252951582) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164759) (lf 1071931485487153160) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522847) (lf 82470351814678) (lf 3522847) (lf 3522847)) (lf 963864889196724268))))) (node (node (node (node (node (lf 90117) (lf 1135001675037114412) (lf 90117) (lf 90117)) (node (lf 16174686383) (lf 7379472340983537303592) (lf 16174686383) (lf 16174686383)) (node (lf 2040023) (lf 74771354435592) (lf 2040023) (lf 2040023)) (node (lf 3326247) (lf 945838390623371286) (lf 3326247) (lf 3326247))) (node (node (lf 81605370723237347941498886) (lf 927851485340483656) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639145) (lf 7822338316140471222316) (lf 12416639145) (lf 12416639145)) (node (lf 62129453998121) (lf 1107962482066243596) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 1062958370958917668) (lf 3408225) (lf 3408225))) (node (node (lf 10330320810210796666888) (lf 7526956208386795044880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516129) (lf 9371900854828492554298) (lf 516129) (lf 516129)) (node (lf 139104933028053) (lf 1098956382189010958) (lf 139104933028053) (lf 139104933028053)) (node (lf 1134996725959720976) (lf 1126035154961088550) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 31338833174565) (lf 9371765728147973521432) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 1108019657409740916) (lf 44535523139655) (lf 44535523139655)) (node (lf 139105000128700) (lf 81370840334356) (lf 139105000128700) (lf 139105000128700)) (node (lf 878300893987373086) (lf 9002920943954426413126) (lf 878300893987373086) (lf 878300893987373086)))) (node (node (node (lf 4630814725) (lf 1135002774548742190) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 7822239234749645635624) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 1071931485487398920) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359031) (lf 9003083047152732979222) (lf 3359031) (lf 3359031))) (node (node (lf 97316511015053) (lf 963882481382768716) (lf 97316511015053) (lf 97316511015053)) (node (lf 11585104751533025091626) (lf 7379517380278345973806) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 139104396091627) (lf 9224434963340837355532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3252619) (lf 135247849914404) (lf 3252619) (lf 3252619))) (node (node (lf 14698143901) (lf 7379517363785671557136) (lf 14698143901) (lf 14698143901)) (node (lf 5167980613) (lf 74773770280968) (lf 5167980613) (lf 5167980613)) (node (lf 136905775538359) (lf 675621310382129172) (lf 136905775538359) (lf 136905775538359)) (node (lf 837759151089598488) (lf 1107994367903711274) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 1342104577746755594) (lf 7527028272577902870556) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 5436465229) (lf 7305550239107557474312) (lf 5436465229) (lf 5436465229)) (node (lf 140204243271870) (lf 1098959680724336660) (lf 140204243271870) (lf 140204243271870)) (node (lf 1134996726899245086) (lf 9076897078030818508882) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 110512261177481) (lf 1116991674574110772) (lf 110512261177481) (lf 110512261177481)) (node (lf 134153036538004) (lf 9371864816135868874792) (lf 134153036538004) (lf 134153036538004)) (node (lf 6376087631) (lf 9076897037348888281096) (lf 6376087631) (lf 6376087631)) (node (lf 3260743) (lf 137447141064740) (lf 3260743) (lf 3260743))) (node (node (lf 46731190542357) (lf 981901277938794580) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 7896125296833490157620) (lf 12685107373) (lf 12685107373)) (node (lf 140203907735727) (lf 7305586271203111387150) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441021) (lf 115454224252966) (lf 3441021) (lf 3441021))) (node (node (lf 103914386137229) (lf 6420223625954293252120) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 82472029683734) (lf 1646665) (lf 1646665)) (node (lf 16712114361) (lf 909808493555646484) (lf 16712114361) (lf 16712114361)) (node (lf 1144003925751349272) (lf 1071965570347876402) (lf 1144003925751349272) (lf 1144003925751349272))) (node (node (lf 129754989961356) (lf 7379517370382741323804) (lf 129754989961356) (lf 129754989961356)) (node (lf 1089990970954113218) (lf 675614713446580232) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3547567) (lf 1062931982679572502) (lf 3547567) (lf 3547567)) (lf 918826693899681832))) (node (node (node (lf 95118293082253) (lf 900822190994817082) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168982) (lf 9150395803058917769260) (lf 104465954168982) (lf 104465954168982)) (node (lf 1925283) (lf 7748308127873434304524) (lf 1925283) (lf 1925283)) (node (lf 3277139) (lf 129749620244516) (lf 3277139) (lf 3277139))) (node (node (lf 30238650327047) (lf 1117012565295038554) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309023) (lf 8043681236124437119030) (lf 4228309023) (lf 4228309023)) (node (lf 16175186096) (lf 78068681326606) (lf 16175186096) (lf 16175186096)) (node (lf 878294295977984016) (lf 1071965570347876390) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 29140078370853) (lf 6715398552731947221016) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173263995074) (lf 137447141048353) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9372081034555501134010) (lf 81367216242708) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 954852741669879836) (lf 1126034055449444402) (lf 954852741669879836) (lf 954852741669879836))) (node (node (lf 1071961176731410574) (lf 9371900838335818137628) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426781003799) (lf 1062924286098178056) (lf 65426781003799) (lf 65426781003799)) (node (lf 3522841) (lf 82466727870486) (lf 3522841) (lf 3522841)) (lf 819749701120606252)))) (node (node (node (node (lf 155659) (lf 819750800632234030) (lf 155659) (lf 155659)) (node (lf 11879653521) (lf 7379481348182792060968) (lf 11879653521) (lf 11879653521)) (node (lf 1745049) (lf 1107960283043020808) (lf 1745049) (lf 1745049)) (node (lf 3244331) (lf 7748524306153106620438) (lf 3244331) (lf 3244331))) (node (node (lf 113811198713999) (lf 963880284506996808) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 7896161321232462676012) (lf 12416622745) (lf 12416622745)) (node (lf 15906726091) (lf 1062926485121482764) (lf 15906726091) (lf 15906726091)) (node (lf 3514795) (lf 1126008766681628708) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 7379454313390888255504) (lf 84122774184073) (lf 84122774184073)) (node (lf 96718788214909369626001440) (lf 8855355999663247949896) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1135043461982863572) (lf 1107963581578117134) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 734173610880778264) (lf 130849266090026) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 57727112224777) (lf 7527172385566955733016) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 630578717172793352) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243728991) (lf 1107966880113000468) (lf 69827243728991) (lf 69827243728991)) (node (lf 900809546275553310) (lf 1062958370959196230) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 2617368583) (lf 837768497676632116) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 7896044225443127574568) (lf 64324987412517) (lf 64324987412517)) (node (lf 137453652033738) (lf 9076689871766028861448) (lf 137453652033738) (lf 137453652033738)) (node (lf 3506491) (lf 9224470997635414523926) (lf 3506491) (lf 3506491))) (node (node (lf 79724123619464) (lf 1135019267223158860) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548349) (lf 7379517383576880857140) (lf 1548349) (lf 1548349)) (node (lf 139104127393965) (lf 666610812726706190) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424633) (lf 1108015258624950308) (lf 3424633) (lf 3424633))) (node (node (lf 14631026844) (lf 9371846788543219826704) (lf 14631026844) (lf 14631026844)) (node (lf 5704818693) (lf 891789696731193356) (lf 5704818693) (lf 5704818693)) (node (lf 1144050661371822294) (lf 675621312529612820) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 918823944382414872) (lf 134148204068906) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 33538124898341) (lf 6715389547731715719196) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448841) (lf 9224011622776840503304) (lf 5436448841) (lf 5436448841)) (node (lf 1056881) (lf 9003083046053221351444) (lf 1056881) (lf 1056881)) (node (lf 774711505823563816) (lf 1126034055449444456) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 109962438312073) (lf 900819991971561526) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424767508519) (lf 8043744278822639026216) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 5534689831825006821388) (lf 8523604055) (lf 8523604055)) (node (lf 3539273) (lf 111055640805412) (lf 3539273) (lf 3539273))) (node (node (lf 117108525703317) (lf 1135023665269669972) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 9371900851529957670964) (lf 12685058205) (lf 12685058205)) (node (lf 1144046262788374702) (lf 9224047654872394416142) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3383707) (lf 135247849472038) (lf 3383707) (lf 3383707))) (node (node (lf 10551960966121102950414) (lf 7527028270378879615000) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 57729259970569) (lf 3355738145) (lf 57729259970569) (lf 57729259970569)) (node (lf 69827377979451) (lf 1071938082556903444) (lf 69827377979451) (lf 69827377979451)) (node (lf 756694358065217564) (lf 1071967769371164722) (lf 756694358065217564) (lf 756694358065217564))) (node (node (lf 34637770743847) (lf 7379535384781250838556) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135158293) (lf 7305586267904576503816) (lf 64327135158293) (lf 64327135158293)) (node (lf 3440913) (lf 1125982378402283542) (lf 3440913) (lf 3440913)) (lf 954870334661230632))) (node (node (node (lf 94568470151309) (lf 927843788759089210) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 133056612024482) (lf 891789696731217932) (lf 133056612024482) (lf 133056612024482)) (node (lf 3391829) (lf 108856349327396) (lf 3391829) (lf 3391829))) (node (node (lf 84023517546404981246148614) (lf 1144046257687216240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341855) (lf 7896125297933001785398) (lf 8523341855) (lf 8523341855)) (node (lf 16443662547) (lf 1098956382188912654) (lf 16443662547) (lf 16443662547)) (node (lf 819744752043212816) (lf 1107996566926999590) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 3557138469) (lf 6862999526919656341528) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 4563746849) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727732084845) (lf 1098959680723828756) (lf 68727732084845) (lf 68727732084845)) (node (lf 1080953531236483100) (lf 108858631045188) (lf 1080953531236483100) (lf 1080953531236483100))) (node (node (lf 3288719401) (lf 7895963155152276619294) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248573974) (lf 1125974681820889096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3473693) (lf 1071939182068580374) (lf 3473693) (lf 3473693)) (lf 900814494413422636)))) (node (node (node (node (lf 1409359877) (lf 927837191689322542) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 7527082322370501181480) (lf 32439284441139) (lf 32439284441139)) (node (lf 1117010369560772760) (lf 74773770420232) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3457327) (lf 9224263832052555104278) (lf 3457327) (lf 3457327))) (node (node (lf 113261375783055) (lf 1117002669690388552) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 9371900847131911159852) (lf 16711622809) (lf 16711622809)) (node (lf 1941613) (lf 1107962482066341900) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 1107996566926999588) (lf 3309935) (lf 3309935))) (node (node (lf 10268893321) (lf 7895963147455695224848) (lf 10268893321) (lf 10268893321)) (node (lf 1548473) (lf 9371900862525073948744) (lf 1548473) (lf 1548473)) (node (lf 2023543) (lf 9002956941965119864846) (lf 2023543) (lf 2023543)) (node (lf 774708756306296856) (lf 115454224400426) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 101166882300040) (lf 9371846792941266337816) (lf 101166882300040) (lf 101166882300040)) (node (lf 113813078204559) (lf 8707493781512778776584) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457138711701987074490430) (lf 9076689878363098628116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 927831144039825438) (lf 9076897071433748742214) (lf 927831144039825438) (lf 927831144039825438)))) (node (node (node (lf 4765048839) (lf 918841538447507508) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 7822320299542938452008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869853) (lf 945830695518486536) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 4563714084) (lf 3440961) (lf 3440961))) (node (node (lf 1543675923) (lf 963883580894396494) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 9371765743541136310324) (lf 8389107771) (lf 8389107771)) (node (lf 1135037413930401964) (lf 666610817155891214) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539321) (lf 1126030756914511908) (lf 3539321) (lf 3539321))) (node (node (lf 10478020867438799912972) (lf 7600761203478323494936) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1468220762757857351) (lf 1071934784021995534) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1144050111280234678) (lf 8781325800401094754324) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 954870333587488792) (lf 108856349327410) (lf 954870333587488792) (lf 954870333587488792))) (node (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965201) (lf 666607514997129224) (lf 7583965201) (lf 7583965201)) (node (lf 3260675) (lf 82465922514966) (lf 3260675) (lf 3260675)) (lf 810740302842593320))) (node (node (node (lf 2885804043) (lf 954863187500105782) (lf 2885804043) (lf 2885804043)) (node (lf 65424633258007) (lf 7379481350381815316524) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523603999) (lf 666609715228344332) (lf 8523603999) (lf 8523603999)) (node (lf 3342667) (lf 134148203560996) (lf 3342667) (lf 3342667))) (node (node (lf 116560313385109) (lf 981902377450422358) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091037) (lf 7379535399074901999670) (lf 16980091037) (lf 16980091037)) (node (lf 1974385) (lf 78069889269774) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 6979878950) (lf 3506559) (lf 3506559))) (node (node (lf 10671546511) (lf 9371702677753190219800) (lf 10671546511) (lf 10671546511)) (node (lf 13490503816) (lf 108856349065249) (lf 13490503816) (lf 13490503816)) (node (lf 140204713140467) (lf 81367216209940) (lf 140204713140467) (lf 140204713140467)) (node (lf 878297595318222876) (lf 1098993765584617522) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 61026049810447) (lf 9371846795140289593372) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262509764628) (lf 74769341120520) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3211543) (lf 909809593067290646) (lf 3211543) (lf 3211543)) (lf 1080956280485314600))) (node (node (node (lf 1171471) (lf 963872585778118714) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 7379535393577343860780) (lf 8120639543) (lf 8120639543)) (node (lf 860197) (lf 1062926485121433612) (lf 860197) (lf 860197)) (node (lf 3490135) (lf 129749620391972) (lf 3490135) (lf 3490135))) (node (node (lf 118209782210711) (lf 5756068777307456864272) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 8043744286519220420662) (lf 17114325179) (lf 17114325179)) (node (lf 2007157) (lf 78069889318926) (lf 2007157) (lf 2007157)) (node (lf 900827137522073616) (lf 130849266532390) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 30239724216359) (lf 7896017195049270280216) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 115457378631748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 114852675792889672121417788) (lf 945837291111596052) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 1144003926019784732) (lf 115455700910148) (lf 1144003926019784732) (lf 1144003926019784732))) (node (node (lf 3288702993) (lf 7379508364282998194206) (lf 3288702993) (lf 3288702993)) (node (lf 16577650887) (lf 909801896485896200) (lf 16577650887) (lf 16577650887)) (node (lf 3440927) (lf 891795194289471510) (lf 3440927) (lf 3440927)) (lf 927836092177694764)))) (node (node (node (node (lf 2483134469) (lf 963865988708352046) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375302656018) (lf 9371756729744811786280) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 67626072694859) (lf 1107960283043086344) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309875) (lf 9002956946363166375958) (lf 3309875) (lf 3309875))) (node (node (lf 82209907429036952849072140) (lf 1144024269602144328) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232299) (lf 9298276000423524368428) (lf 67624059232299) (lf 67624059232299)) (node (lf 68727060930605) (lf 8707773006888699510796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 1108000964973576228) (lf 3482023) (lf 3482023))) (node (node (lf 12416393365) (lf 7379481334988652527632) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (node (lf 69826975031351) (lf 1107963581578412046) (lf 69826975031351) (lf 69826975031351)) (node (lf 810737553325326360) (lf 134148203773994) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 101166882300040) (lf 9371900836136794882072) (lf 101166882300040) (lf 101166882300040)) (node (lf 113813011087502) (lf 639585916427550728) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204310388927) (lf 8781596016378737475604) (lf 140204310388927) (lf 140204310388927)) (node (lf 963877533244899358) (lf 1071972167417921618) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 40134926016521) (lf 963869287243235380) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702859460757) (lf 7600977385056530694184) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369933) (lf 1098953083654569992) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 129749620146212) (lf 3547567) (lf 3547567))) (node (node (lf 5570224147) (lf 1135020368882270286) (lf 5570224147) (lf 5570224147)) (node (lf 4094009373) (lf 7822320306140008218676) (lf 4094009373) (lf 4094009373)) (node (lf 62129856700463) (lf 675618011847245838) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342715) (lf 4563746854) (lf 3342715) (lf 3342715))) (node (node (lf 85837127663781805736230924) (lf 9371648634557661675544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 963883583378350274) (lf 945837291111456788) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13872528070710259417144) (lf 81366679322644) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 1080953530968047640) (lf 134148203774002) (lf 1080953530968047640) (lf 1080953530968047640))) (node (node (lf 130304812884109) (lf 7822230220953321111580) (lf 130304812884109) (lf 130304812884109)) (node (lf 1522266157846519826) (lf 8781316786604770230280) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 3350935) (lf 891795194289356822) (lf 3350935) (lf 3350935)) (lf 837761900606865448))) (node (node (node (lf 24740957921293) (lf 1080963977066709046) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 7379508371979579588652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761889) (lf 675616912335618060) (lf 761889) (lf 761889)) (node (lf 3490127) (lf 108856349179940) (lf 3490127) (lf 3490127))) (node (node (lf 47830433718291) (lf 1135024764781297750) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228341807) (lf 8043618185729653817398) (lf 4228341807) (lf 4228341807)) (node (lf 111225898279994892218925104) (lf 78072305188878) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 734172510832263184) (lf 137447141310502) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 270367) (lf 7527046284777389129752) (lf 270367) (lf 270367)) (node (lf 1486237360156401674) (lf 130849265975329) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139105067229371) (lf 1071938082556919828) (lf 139105067229371) (lf 139105067229371)) (node (lf 900827138327379996) (lf 1099008059235991602) (lf 900827138327379996) (lf 900827138327379996))) (node (node (lf 131404458745999) (lf 9371864809538799108124) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497172) (lf 891787497707962376) (lf 134154714497172) (lf 134154714497172)) (node (lf 3408153) (lf 1071939182068547606) (lf 3408153) (lf 3408153)) (lf 783720904101576748))) (node (node (node (lf 25840603750411) (lf 1144016570873266234) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825541145) (lf 7822320301741961707564) (lf 3825541145) (lf 3825541145)) (node (lf 958501) (lf 76969169698828) (lf 958501) (lf 958501)) (node (lf 3490139) (lf 137447141310500) (lf 3490139) (lf 3490139))) (node (node (lf 117659959279767) (lf 6641512492847125954576) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819226783) (lf 9371846811632964010042) (lf 12819226783) (lf 12819226783)) (node (lf 66528305913909) (lf 1125977980355821582) (lf 66528305913909) (lf 66528305913909)) (node (lf 954870333050617872) (lf 1099009158747635750) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 1324087979945549830) (lf 7527091320773662916632) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 129756131049612) (lf 1107994367903711265) (lf 129756131049612) (lf 129756131049612)) (node (lf 139105067180221) (lf 1098959680723894292) (lf 139105067180221) (lf 139105067180221)) (node (lf 878296495940796446) (lf 134148204068932) (lf 878296495940796446) (lf 878296495940796446))) (node (node (lf 7583703057) (lf 7527091324072197799966) (lf 7583703057) (lf 7583703057)) (node (lf 135804116066455) (lf 1098953083654029320) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309861) (lf 1071939182068645910) (lf 3309861) (lf 3309861)) (lf 963877534184423468))))) (node (node (node (node (node (lf 155653) (lf 1144008874291871788) (lf 155653) (lf 155653)) (node (lf 11879686313) (lf 7822194198753371848744) (lf 11879686313) (lf 11879686313)) (node (lf 1761433) (lf 891787497708011528) (lf 1761433) (lf 1761433)) (node (lf 3457321) (lf 82470351962134) (lf 3457321) (lf 3457321))) (node (node (lf 81605370723245044522893318) (lf 954873083104755784) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416639129) (lf 7896125292435443646508) (lf 12416639129) (lf 12416639129)) (node (lf 66527500509225) (lf 76970377691148) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 1071965570347876388) (lf 3440993) (lf 3440993))) (node (node (lf 10330428900450345598996) (lf 7822104113566684741648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499745) (lf 8043744288718243676218) (lf 499745) (lf 499745)) (node (lf 139104933028021) (lf 1107963581577969678) (lf 139104933028021) (lf 139104933028021)) (node (lf 1144003925214478352) (lf 108856349179946) (lf 1144003925214478352) (lf 1144003925214478352))) (node (node (lf 22542605918217) (lf 7822257240352062128152) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232104534087) (lf 5460866824533992112136) (lf 52232104534087) (lf 52232104534087)) (node (lf 139105000063164) (lf 1062930883168206868) (lf 139105000063164) (lf 139105000063164)) (node (lf 819744752982736926) (lf 9076707920249398837318) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 2617319431) (lf 1144009973803499566) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 7896026211044618059816) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698569931) (lf 1125974681821151240) (lf 14698569931) (lf 14698569931)) (node (lf 3424567) (lf 9076870023447705403414) (lf 3424567) (lf 3424567))) (node (node (lf 97316511015049) (lf 963882483530252364) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845873339) (lf 7822320302841473335342) (lf 16845873339) (lf 16845873339)) (node (lf 139104396091597) (lf 9076897039547911536652) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277175) (lf 137447141605412) (lf 3277175) (lf 3277175))) (node (node (lf 14698373277) (lf 7527091316375616405520) (lf 14698373277) (lf 14698373277)) (node (lf 5704851525) (lf 1107960283781840904) (lf 5704851525) (lf 5704851525)) (node (lf 140204444672183) (lf 675621310516346900) (lf 140204444672183) (lf 140204444672183)) (node (lf 878304192119652376) (lf 1098993765584617514) (lf 878304192119652376) (lf 878304192119652376))) (node (node (lf 1342104577880973322) (lf 7822176177757792567324) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5436465225) (lf 639585920856735752) (lf 5436465225) (lf 5436465225)) (node (lf 1056895) (lf 1107966880113295380) (lf 1056895) (lf 1056895)) (node (lf 1135014319085289502) (lf 9224480037820018114642) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 92369178460297) (lf 1135006073083625524) (lf 92369178460297) (lf 92369178460297)) (node (lf 1499191) (lf 7896161319033439420456) (lf 1499191) (lf 1499191)) (node (lf 8523604059) (lf 9224470989938833129480) (lf 8523604059) (lf 8523604059)) (node (lf 3293511) (lf 3355787300) (lf 3293511) (lf 3293511))) (node (node (lf 46732801155093) (lf 1080980469741125716) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 9371864822732938641460) (lf 12685107357) (lf 12685107357)) (node (lf 132507191861423) (lf 7748308128972945932302) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506557) (lf 6979731494) (lf 3506557) (lf 3506557))) (node (node (lf 103364630315148) (lf 6641584554839210524696) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729259987013) (lf 82470351675414) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905708437688) (lf 945837291111481364) (lf 136905708437688) (lf 136905708437688)) (node (lf 1144021517937393688) (lf 1098987168514752562) (lf 1144021517937393688) (lf 1144021517937393688))) (node (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 675614713715015688) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 1071939182068531222) (lf 3244303) (lf 3244303)) (lf 918841537642201128))) (node (node (node (lf 112710479126669) (lf 900827140340645946) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408119) (lf 9297969755648862617644) (lf 135252682408119) (lf 135252682408119)) (node (lf 1990851) (lf 9076473701182937939980) (lf 1990851) (lf 1990851)) (node (lf 3293523) (lf 130849266090020) (lf 3293523) (lf 3293523))) (node (node (lf 47832447049751) (lf 1144034163059310682) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9371846809433940754486) (lf 8523341879) (lf 8523341879)) (node (lf 16175169712) (lf 78069889286158) (lf 16175169712) (lf 16175169712)) (node (lf 774708755769425936) (lf 1107994367903711270) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 3020234789) (lf 7379481339386699038744) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173398212802) (lf 3355754529) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9298289549712696230074) (lf 81368424202260) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 954870333855924252) (lf 1126035154961088562) (lf 954870333855924252) (lf 954870333855924252))) (node (node (lf 130854635823246) (lf 6420223629252828135454) (lf 130854635823246) (lf 130854635823246)) (node (lf 65426780905495) (lf 1071931485487136776) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 891795194289405974) (lf 3375389) (lf 3375389)) (lf 878301994438541356)))) (node (node (node (node (lf 1161938600137375748) (lf 837765199141748782) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16174686377) (lf 7527055300772736909352) (lf 16174686377) (lf 16174686377)) (node (lf 2040009) (lf 74771354501128) (lf 2040009) (lf 2040009)) (node (lf 3260715) (lf 891795196571336726) (lf 3260715) (lf 3260715))) (node (node (lf 113811198828687) (lf 981894680869027912) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 8043735273822407524396) (lf 16711622837) (lf 16711622837)) (node (lf 16846282987) (lf 1125976880844193804) (lf 16846282987) (lf 16846282987)) (node (lf 3539297) (lf 945866977925742628) (lf 3539297) (lf 3539297))) (node (node (lf 101715094462613) (lf 7527028265980833103888) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 9298077857433082495048) (lf 1564861) (lf 1564861)) (node (lf 1135043461982863540) (lf 8781541969884674048014) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 878288798956634136) (lf 134148203626538) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 630578717978099720) (lf 61028197523471) (lf 61028197523471)) (node (lf 115457138711704186634747966) (lf 1125981278890917908) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (node (lf 900827138461597726) (lf 1071965570348154950) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 4764852231) (lf 900818892459933748) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 9371783751342576058408) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869909) (lf 909801898499457032) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 9224480004834669281302) (lf 3350935) (lf 3350935))) (node (node (lf 96766755192972) (lf 1144026466477916236) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094124085) (lf 7527091336166825705524) (lf 4094124085) (lf 4094124085)) (node (lf 1135039063399416012) (lf 666610813532012558) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3449251) (lf 1126029657402867748) (lf 3449251) (lf 3449251))) (node (node (lf 14631256220) (lf 6346382606463792283672) (lf 14631256220) (lf 14631256220)) (node (lf 11953868503918762827780) (lf 1071933684510367756) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1144050661371822262) (lf 7305586274501646270484) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 918841536568459288) (lf 135247849914410) (lf 918841536568459288) (lf 918841536568459288))) (node (node (lf 24741897609229) (lf 7379472334386467536924) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 5534689829625983565832) (lf 5436448785) (lf 5436448785)) (node (lf 3195139) (lf 9076870022348193775636) (lf 3195139) (lf 3195139)) (node (lf 878296496611885096) (lf 9224471046013926146158) (lf 878296496611885096) (lf 878296496611885096)))) (node (node (node (lf 900812294652559497) (lf 900827140072210486) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307680295) (lf 9371909852132142661672) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376054815) (lf 666609713080860684) (lf 6376054815) (lf 6376054815)) (node (lf 3195211) (lf 6979665956) (lf 3195211) (lf 3195211))) (node (node (lf 117110136348821) (lf 1135023667417153620) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091061) (lf 8043744285419708792884) (lf 16980091061) (lf 16980091061)) (node (lf 1080995317913600174) (lf 78067876003854) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3408255) (lf 108856349327398) (lf 3408255) (lf 3408255))) (node (node (lf 10551960982613844549654) (lf 7600815246673852039192) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12101532530700077023240) (lf 8657453092) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69827243499579) (lf 1098959680723779604) (lf 69827243499579) (lf 69827243499579)) (node (lf 878294296783290396) (lf 1098989367538040882) (lf 878294296783290396) (lf 878294296783290396))) (node (node (lf 25841409253391) (lf 7822257242551085383708) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 675614717875765256) (lf 64327135043605) (lf 64327135043605)) (node (lf 3457297) (lf 82466727837718) (lf 3457297) (lf 3457297)) (lf 963862690173468712))) (node (node (node (lf 112160656195725) (lf 927848738104918074) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655861) (lf 7822239236948668891180) (lf 3825655861) (lf 3825655861)) (node (lf 893033) (lf 909804095509135372) (lf 893033) (lf 893033)) (node (lf 3424597) (lf 111055641018404) (lf 3424597) (lf 3424597))) (node (node (lf 84023517546408279781031942) (lf 1135043456478969976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 16846348531) (lf 1107963581577871374) (lf 16846348531) (lf 16846348531)) (node (lf 837759150552727568) (lf 1098993765584617510) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 3020201989) (lf 7379508360984463310872) (lf 3020201989) (lf 3020201989)) (node (lf 59928551710733) (lf 6979665953) (lf 59928551710733) (lf 59928551710733)) (node (lf 114852675792889672658419804) (lf 1107966880112787476) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 1116982328255512604) (lf 1107994367903711300) (lf 1116982328255512604) (lf 1116982328255512604))) (node (node (lf 3288719377) (lf 6641611579735509680158) (lf 3288719377) (lf 3288719377)) (node (lf 14430134471) (lf 74770146443272) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 1098960780235456534) (lf 3490077) (lf 3490077)) (lf 900827139401121836)))) (node (node (node (node (lf 2483101701) (lf 927848737299611694) (lf 2483101701) (lf 2483101701)) (node (lf 32439150206995) (lf 7822230227550390878248) (lf 32439150206995) (lf 32439150206995)) (node (lf 1794139) (lf 1062924286098292744) (lf 1794139) (lf 1794139)) (node (lf 3195187) (lf 7748542320551616135190) (lf 3195187) (lf 3195187))) (node (node (lf 113261375897743) (lf 1135017068199903304) (lf 113261375897743) (lf 113261375897743)) (node (lf 9150418326558640242840) (lf 8043744281021662281772) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 7584194637) (lf 1107962482066489356) (lf 7584194637) (lf 7584194637)) (node (lf 3342703) (lf 115455700910116) (lf 3342703) (lf 3342703))) (node (node (lf 12416393367) (lf 9371702673355143708688) (lf 12416393367) (lf 12416393367)) (node (lf 1548465) (lf 7896161338824648720460) (lf 1548465) (lf 1548465)) (node (lf 69827109511255) (lf 1062927584633618446) (lf 69827109511255) (lf 69827109511255)) (node (lf 878296495538143256) (lf 6979878954) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 12349472937) (lf 7822338305145354944536) (lf 12349472937) (lf 12349472937)) (node (lf 131405532717199) (lf 9076428662987640897544) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204578889967) (lf 8781559987581718446100) (lf 140204578889967) (lf 140204578889967)) (node (lf 954852741804097566) (lf 9224480031222948347974) (lf 954852741804097566) (lf 954852741804097566)))) (node (node (node (lf 1122313) (lf 927840490224205876) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 7896107275837910876200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820749) (lf 9076743914961557405704) (lf 6241820749) (lf 6241820749)) (node (lf 3473729) (lf 108856349081636) (lf 3473729) (lf 3473729))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 4094074925) (lf 7379535397975390371892) (lf 4094074925) (lf 4094074925)) (node (lf 1957999) (lf 8781316789903305113614) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1108019656671526948) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875768844) (lf 7822122132363240767512) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1468216364308684806) (lf 1098956383061966862) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2039929) (lf 9002686729286012026900) (lf 2039929) (lf 2039929)) (node (lf 963859940656201752) (lf 115454224400434) (lf 963859940656201752) (lf 963859940656201752))) (node (node (lf 33538124849165) (lf 9371720694350722990108) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 666607516205088776) (lf 50033618231379) (lf 50033618231379)) (node (lf 3293443) (lf 82466190950422) (lf 3293443) (lf 3293443)) (lf 878300894658461736))) (node (node (node (lf 5033287691) (lf 963870386754863158) (lf 5033287691) (lf 5033287691)) (node (lf 34638307581975) (lf 7527055302971760164908) (lf 34638307581975) (lf 34638307581975)) (node (lf 778333) (lf 8707529812508821061644) (lf 778333) (lf 778333)) (node (lf 3391821) (lf 135247849406500) (lf 3391821) (lf 3391821))) (node (node (lf 116560313417877) (lf 981902379597906006) (lf 116560313417877) (lf 116560313417877)) (node (lf 9298010295745849426076) (lf 7527109351664846848054) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 111225898279995991999184944) (lf 891790796242845710) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539327) (lf 130849266237478) (lf 3539327) (lf 3539327))) (node (node (lf 12819095703) (lf 6641602569237720039448) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 115454224138273) (lf 1663051) (lf 1663051)) (node (lf 140204713140443) (lf 81368424169492) (lf 140204713140443) (lf 140204713140443)) (node (lf 810737553593761820) (lf 1108000964973576242) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 61026049777679) (lf 7822338307344378200092) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416787) (lf 74769609555976) (lf 16443416787) (lf 16443416787)) (node (lf 3277079) (lf 945838390623125526) (lf 3277079) (lf 3277079)) (lf 1116985077504344104))) (node (node (node (lf 25840603766799) (lf 981886984287633466) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 7527109346167288709164) (lf 3825639465) (lf 3825639465)) (node (lf 892997) (lf 1098955282677268492) (lf 892997) (lf 892997)) (node (lf 3359067) (lf 130849266237476) (lf 3359067) (lf 3359067))) (node (node (lf 100066162573463) (lf 6198790635077291409424) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 68727597867093) (lf 78072305238030) (lf 68727597867093) (lf 68727597867093)) (node (lf 918823943845543952) (lf 134148204068902) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 30239321546759) (lf 9371756720948718764056) (lf 30239321546759) (lf 30239321546759)) (node (lf 130305886871693) (lf 134148203773985) (lf 130305886871693) (lf 130305886871693)) (node (lf 114852675792886373586534460) (lf 81370840186900) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 756694358199435294) (lf 1108000964973576260) (lf 756694358199435294) (lf 756694358199435294))) (node (node (lf 7583703085) (lf 7600869293167915466782) (lf 7583703085) (lf 7583703085)) (node (lf 14430036119) (lf 945830694041731080) (lf 14430036119) (lf 14430036119)) (node (lf 3473695) (lf 909809593067388950) (lf 3473695) (lf 3473695)) (lf 954857689941966892)))) (node (node (node (node (lf 4630618117) (lf 981880387217866798) (lf 4630618117) (lf 4630618117)) (node (lf 1378133375436873746) (lf 6863008542915004121128) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 104576584825608357357961290) (lf 1125974681821003784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326259) (lf 9076743922658138800150) (lf 3326259) (lf 3326259))) (node (node (lf 82209907429036952849072136) (lf 927853684363739212) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576115755) (lf 7379508373079091216430) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129722466349) (lf 1107962482066784268) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506545) (lf 129749620686884) (lf 3506545) (lf 3506545))) (node (node (lf 12416393353) (lf 7527055287578597376016) (lf 12416393353) (lf 12416393353)) (node (lf 1663171) (lf 74769206878216) (lf 1663171) (lf 1663171)) (node (lf 1684412239320891446) (lf 9003083042754686468110) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 878300893584719896) (lf 135247849619498) (lf 878300893584719896) (lf 878300893584719896))) (node (node (lf 32438747504683) (lf 9372062965723380514840) (lf 32438747504683) (lf 32438747504683)) (node (lf 130855776895118) (lf 639585916695986184) (lf 130855776895118) (lf 130855776895118)) (node (lf 140204511772910) (lf 9002956945263654748180) (lf 140204511772910) (lf 140204511772910)) (node (lf 981874339568369694) (lf 1098993765584797778) (lf 981874339568369694) (lf 981874339568369694)))) (node (node (node (lf 40134926082057) (lf 963877534721294388) (lf 40134926082057) (lf 40134926082057)) (node (lf 103366442524820) (lf 7822338313941447966760) (lf 103366442524820) (lf 103366442524820)) (node (lf 6241755165) (lf 1107960283043528712) (lf 6241755165) (lf 6241755165)) (node (lf 3342661) (lf 130849265991716) (lf 3342661) (lf 3342661))) (node (node (lf 5570453523) (lf 1144027565989544014) (lf 5570453523) (lf 5570453523)) (node (lf 8389107757) (lf 7896107282434980642868) (lf 8389107757) (lf 8389107757)) (node (lf 69826438094895) (lf 675618011981463566) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375485) (lf 4563812390) (lf 3375485) (lf 3375485))) (node (node (lf 10537312397) (lf 6641539518842936737816) (lf 10537312397) (lf 10537312397)) (node (lf 113263121064130) (lf 1098959680723755028) (lf 113263121064130) (lf 113263121064130)) (node (lf 13872528070710125199416) (lf 81367216193556) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 1116982327987077144) (lf 135247849619506) (lf 1116982327987077144) (lf 1116982327987077144))) (node (node (lf 103365905588364) (lf 7896017197248293535772) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410953392339) (lf 9002677715489687502856) (lf 120410953392339) (lf 120410953392339)) (node (lf 3449251) (lf 909809593067274262) (lf 3449251) (lf 3449251)) (lf 878304193193394216))) (node (node (node (lf 42333143965709) (lf 1116992774085738550) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 663585) (lf 675616912469835788) (lf 663585) (lf 663585)) (node (lf 3539279) (lf 111055640870948) (lf 3539279) (lf 3539279))) (node (node (lf 30238650343447) (lf 1135024766928781398) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 7527172402059630149686) (lf 4228341791) (lf 4228341791)) (node (lf 132507192107185) (lf 1071934784022020110) (lf 132507192107185) (lf 132507192107185)) (node (lf 734173610343907344) (lf 909835981346619430) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 270365) (lf 7822194189957278826520) (lf 270365) (lf 270365)) (node (lf 1486237360290619402) (lf 134148203511841) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139105067032763) (lf 1098959680723795988) (lf 139105067032763) (lf 139105067032763)) (node (lf 918823944650850332) (lf 1099009158747635762) (lf 918823944650850332) (lf 918823944650850332))) (node (node (lf 104465417232526) (lf 7896161312436369653788) (lf 104465417232526) (lf 104465417232526)) (node (lf 1761367) (lf 909801896485879816) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 1098960780235423766) (lf 3424537) (lf 3424537)) (lf 878297596391964716))) (node (node (node (lf 43432789794827) (lf 1144021520219095098) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639529) (lf 7896107278036934131756) (lf 8120639529) (lf 8120639529)) (node (lf 565285) (lf 76970377658380) (lf 565285) (lf 565285)) (node (lf 3539291) (lf 909835981346619428) (lf 3539291) (lf 3539291))) (node (node (lf 1253401) (lf 6715299469142098378768) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 7896125300132025040954) (lf 17114325167) (lf 17114325167)) (node (lf 8389566517) (lf 891790796242960398) (lf 8389566517) (lf 8389566517)) (node (lf 963859940119330832) (lf 1126030756914511910) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 1324087980348203014) (lf 7822239225953552613400) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 129756131049612) (lf 115455700910113) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104664527037) (lf 1107966880112853012) (lf 139104664527037) (lf 139104664527037)) (node (lf 783715955963707422) (lf 135247849914436) (lf 783715955963707422) (lf 783715955963707422))) (node (node (lf 11879702701) (lf 7896107270340352737310) (lf 11879702701) (lf 11879702701)) (node (lf 1108003719927611542) (lf 1107960283042988040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211559) (lf 1098960780235522070) (lf 3211559) (lf 3211559)) (lf 981891932693938220))))) (node (node (node (node (node (lf 90119) (lf 810743601377476654) (lf 90119) (lf 90119)) (node (lf 11879686289) (lf 7895981175048344272936) (lf 11879686289) (lf 11879686289)) (node (lf 1745097) (lf 74773770354696) (lf 1745097) (lf 1745097)) (node (lf 3522857) (lf 1098960780235669526) (lf 3522857) (lf 3522857))) (node (node (lf 96217938927759) (lf 954873085252239432) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 8043699245025388494892) (lf 16711622839) (lf 16711622839)) (node (lf 16040960235) (lf 891789696731267084) (lf 16040960235) (lf 16040960235)) (node (lf 3473761) (lf 1098987168514752548) (lf 3473761) (lf 3473761))) (node (node (lf 10330428900450345598984) (lf 6420223621556246741008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1056825) (lf 9371909862027747311674) (lf 1056825) (lf 1056825)) (node (lf 136905641074869) (lf 78072305451022) (lf 136905641074869) (lf 136905641074869)) (node (lf 734172511369134104) (lf 115454224252970) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 57727112241189) (lf 7896044216647034552344) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 5534653800828964536328) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104597409980) (lf 1071938082557165588) (lf 139104597409980) (lf 139104597409980)) (node (lf 837759151492251678) (lf 945864780378947654) (lf 837759151492251678) (lf 837759151492251678)))) (node (node (node (lf 4764803079) (lf 819754099167117364) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834789) (lf 9371765736944066543656) (lf 33538661834789) (lf 33538661834789)) (node (lf 16846119123) (lf 891787499989942280) (lf 16846119123) (lf 16846119123)) (node (lf 3359035) (lf 9224443976037650251798) (lf 3359035) (lf 3359035))) (node (node (lf 97316510998665) (lf 1080976071694614604) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889723) (lf 9371846805035894243374) (lf 16845889723) (lf 16845889723)) (node (lf 139104396091565) (lf 5534689832924518449166) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375481) (lf 1071986461069115428) (lf 3375481) (lf 3375481))) (node (node (lf 14698373279) (lf 7822320286348798918672) (lf 14698373279) (lf 14698373279)) (node (lf 4899512325) (lf 675616918576742412) (lf 4899512325) (lf 4899512325)) (node (lf 136905775308983) (lf 675621310784782356) (lf 136905775308983) (lf 136905775308983)) (node (lf 900809545872900120) (lf 1108000964973576234) (lf 900809545872900120) (lf 900809545872900120))) (node (node (lf 1417261) (lf 7895963154052764991516) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 8707502788712033533960) (lf 7583965263) (lf 7583965263)) (node (lf 1056893) (lf 9003074038853966594068) (lf 1056893) (lf 1056893)) (node (lf 1144003926154002462) (lf 1099009158747635816) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 109961364504713) (lf 1144013272338382900) (lf 109961364504713) (lf 109961364504713)) (node (lf 31339772796967) (lf 8043735271623384268840) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376087583) (lf 8781289767206029213708) (lf 6376087583) (lf 6376087583)) (node (lf 3342663) (lf 4563746852) (lf 3342663) (lf 3342663))) (node (node (lf 46732801187861) (lf 1080980471888609364) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 7896161325630509187124) (lf 16980091067) (lf 16980091067)) (node (lf 140203773255855) (lf 8781325797102559870990) (lf 140203773255855) (lf 140203773255855)) (node (lf 3539325) (lf 130849266090022) (lf 3539325) (lf 3539325))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 2550431777) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056315) (lf 81370840072212) (lf 2056315) (lf 2056315)) (node (lf 734173611149213724) (lf 1107994367903711282) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 26941189349415) (lf 7822239228152575868956) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 675614714251886600) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293455) (lf 1098960780235407382) (lf 3293455) (lf 3293455)) (lf 927833893154439208))) (node (node (node (lf 112711552868493) (lf 918836589504331834) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252279746710) (lf 9371756731943835041836) (lf 135252279746710) (lf 135252279746710)) (node (lf 1990819) (lf 76969169682444) (lf 1990819) (lf 1990819)) (node (lf 3342675) (lf 134148203626532) (lf 3342675) (lf 3342675))) (node (node (lf 84022336846697872777953286) (lf 1117024659922944112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243487) (lf 7600977392753112088630) (lf 4228243487) (lf 4228243487)) (node (lf 16577896691) (lf 78072305205262) (lf 16577896691) (lf 16577896691)) (node (lf 783715955024183312) (lf 1126008766681628710) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 3557105701) (lf 7527055291976643887128) (lf 3557105701) (lf 3557105701)) (node (lf 1679437) (lf 6979633185) (lf 1679437) (lf 1679437)) (node (lf 9372076526007534436538) (lf 909808493555695636) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 963859940924637212) (lf 909835981346619460) (lf 963859940924637212) (lf 963859940924637212))) (node (node (lf 1450033) (lf 7379454321087469649950) (lf 1450033) (lf 1450033)) (node (lf 12617996332616565440534) (lf 1098953083654012936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3391773) (lf 945838390623158294) (lf 3391773) (lf 3391773)) (lf 837764099630121004)))) (node (node (node (node (lf 1589410) (lf 900815593925050414) (lf 1589410) (lf 1589410)) (node (lf 16174686353) (lf 6715425583125804515368) (lf 16174686353) (lf 16174686353)) (node (lf 1646745) (lf 891787497708077064) (lf 1646745) (lf 1646745)) (node (lf 3309867) (lf 9002902903167637831702) (lf 3309867) (lf 3309867))) (node (node (lf 95668115996815) (lf 981894683016511560) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 16040943819) (lf 1062926485121548300) (lf 16040943819) (lf 16040943819)) (node (lf 3244399) (lf 111057654333476) (lf 3244399) (lf 3244399))) (node (node (lf 10268893333) (lf 7600815242275805528080) (lf 10268893333) (lf 10268893333)) (node (lf 1564857) (lf 8855365006862502707272) (lf 1564857) (lf 1564857)) (node (lf 1117027414004367540) (lf 8781559984283183562766) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 756694357796782104) (lf 135247849472042) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 89464347826477860678582280) (lf 7896107267041817853976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 630578719186059272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 115457138711704186634616894) (lf 8781541973183208931348) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 918823944785068062) (lf 1107994367903989830) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 2617434119) (lf 900827139937992756) (lf 2617434119) (lf 2617434119)) (node (lf 33538661720085) (lf 7527172394363048755240) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869901) (lf 8707773004689676255240) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 2818883620) (lf 3375425) (lf 3375425))) (node (node (lf 96766755192968) (lf 1144026468625399884) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094124077) (lf 7822239241346715402292) (lf 4094124077) (lf 4094124077)) (node (lf 1135039063399415980) (lf 666610814739972110) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473785) (lf 1099009158747635748) (lf 3473785) (lf 3473785))) (node (node (lf 14631256222) (lf 7379400274593406222360) (lf 14631256222) (lf 14631256222)) (node (lf 1630279) (lf 78073982910478) (lf 1630279) (lf 1630279)) (node (lf 1117028513516011702) (lf 7453160227091591118868) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 927831143637172248) (lf 1126029657402867754) (lf 927831143637172248) (lf 927831143637172248))) (node (node (lf 59926403964965) (lf 7527046286976412385308) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965257) (lf 666607514057605128) (lf 7583965257) (lf 7583965257)) (node (lf 3219847) (lf 9076897043945958047764) (lf 3219847) (lf 3219847)) (node (lf 783718705078321192) (lf 9224480056511715786868) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 2885787659) (lf 918834390481076278) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 9371927866530652176424) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604047) (lf 666609713215078412) (lf 8523604047) (lf 8523604047)) (node (lf 3244363) (lf 129749620178980) (lf 3244363) (lf 3244363))) (node (node (lf 98966516727957) (lf 1144030864524427348) (lf 98966516727957) (lf 98966516727957)) (node (lf 12684992669) (lf 9371909858729212428340) (lf 12684992669) (lf 12684992669)) (node (lf 1144046262788145326) (lf 78068144439310) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3441023) (lf 111055641018406) (lf 3441023) (lf 3441023))) (node (node (lf 10551960982613844549646) (lf 7822176175558769311768) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12101532530700077006856) (lf 4563697697) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1702428837122097210) (lf 1107966880112738324) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 774708756574732316) (lf 1107996566926999602) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 61026049810471) (lf 9371783744745506291740) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200348022960848916) (lf 9002686722688942260232) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3490065) (lf 82467935797270) (lf 3490065) (lf 3490065)) (lf 963877533915988008))) (node (node (node (lf 112161729937549) (lf 954865386523361338) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655849) (lf 8043600165833586163756) (lf 3825655849) (lf 3825655849)) (node (lf 958569) (lf 945832893064970252) (lf 958569) (lf 958569)) (node (lf 3408215) (lf 115454224400420) (lf 3408215) (lf 3408215))) (node (node (lf 100615985504407) (lf 1144050655733727352) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 7896161326730020814902) (lf 12819325103) (lf 12819325103)) (node (lf 16577880275) (lf 1125977980355788814) (lf 16577880275) (lf 16577880275)) (node (lf 878304191582781456) (lf 1108000964973576230) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 3557072901) (lf 7527082313574408159256) (lf 3557072901) (lf 3557072901)) (node (lf 44535388872717) (lf 135247849472033) (lf 44535388872717) (lf 44535388872717)) (node (lf 114852675792889672658419772) (lf 81368424267796) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1134996726765027356) (lf 1126008766681628740) (lf 1134996726765027356) (lf 1134996726765027356))) (node (node (lf 7583703087) (lf 6715425577628246376478) (lf 7583703087) (lf 7583703087)) (node (lf 16577650899) (lf 74771354402824) (lf 16577650899) (lf 16577650899)) (node (lf 3359007) (lf 1107967979624415254) (lf 3359007) (lf 3359007)) (lf 918828892922937388)))) (node (node (node (node (lf 4630585349) (lf 954858789453594670) (lf 4630585349) (lf 4630585349)) (node (lf 32439284424723) (lf 7896017203845363302440) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 1071931485487251464) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227955) (lf 945838392099880982) (lf 3227955) (lf 3227955))) (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 7584194605) (lf 1125976880844406796) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 1071972167417741348) (lf 3441009) (lf 3441009))) (node (node (lf 101715094446217) (lf 6715389541134645952528) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515697) (lf 8043735291414593568844) (lf 1515697) (lf 1515697)) (node (lf 69827109511223) (lf 1071934784022577166) (lf 69827109511223) (lf 69827109511223)) (node (lf 783715955561054232) (lf 129749620391978) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 11812544648) (lf 9371864807339775852568) (lf 11812544648) (lf 11812544648)) (node (lf 131405532684431) (lf 5534662808028219293704) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204578889919) (lf 9002920916466635718676) (lf 140204578889919) (lf 140204578889919)) (node (lf 954870333990141982) (lf 9076861044835752968266) (lf 954870333990141982) (lf 954870333990141982)))) (node (node (node (lf 22541666230281) (lf 954862087988478004) (lf 22541666230281) (lf 22541666230281)) (node (lf 93091568025198314593222676) (lf 8043681228427855724584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369941) (lf 1062924286098735112) (lf 8389369941) (lf 8389369941)) (node (lf 3506497) (lf 111055640772644) (lf 3506497) (lf 3506497))) (node (node (lf 5570207763) (lf 1117005968225271886) (lf 5570207763) (lf 5570207763)) (node (lf 4094074909) (lf 7896044232040197341236) (lf 4094074909) (lf 4094074909)) (node (lf 69826572574799) (lf 9002677718788222386190) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244411) (lf 1126034055449444388) (lf 3244411) (lf 3244411))) (node (node (lf 10478164998020239958036) (lf 7895909108658213191704) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1468220762355195910) (lf 81366276644884) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66528440393833) (lf 9076473705580984451092) (lf 66528440393833) (lf 66528440393833)) (node (lf 963877532842246168) (lf 6979878962) (lf 963877532842246168) (lf 963877532842246168))) (node (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 1522263958689046546) (lf 7305577260705321746440) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 3318163) (lf 82466727821334) (lf 3318163) (lf 3318163)) (lf 819747502097350696))) (node (node (node (lf 5033517067) (lf 963877534855512118) (lf 5033517067) (lf 5033517067)) (node (lf 65425170161703) (lf 7822203208151649861676) (lf 65425170161703) (lf 65425170161703)) (node (lf 778321) (lf 9002677717688710758412) (lf 778321) (lf 778321)) (node (lf 3457357) (lf 137447141097508) (lf 3457357) (lf 3457357))) (node (node (lf 954862087519273109) (lf 1080981569252753494) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 111225898279995991998988336) (lf 909805195020763150) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 734170311808974864) (lf 134148203773990) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 12819095695) (lf 6715389545532692463640) (lf 12819095695) (lf 12819095695)) (node (lf 50033081294923) (lf 6979616801) (lf 50033081294923) (lf 50033081294923)) (node (lf 140204713140411) (lf 945837291111497748) (lf 140204713140411) (lf 140204713140411)) (node (lf 819744752848519196) (lf 134148204068914) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 91277957943850287122169870) (lf 8043699236229295472668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916693) (lf 74770146426888) (lf 14295916693) (lf 14295916693)) (node (lf 3326231) (lf 82470351716374) (lf 3326231) (lf 3326231)) (lf 1134999476013858856))) (node (node (node (lf 43432789811215) (lf 1116994973108994106) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 9371783753541599313964) (lf 3825639449) (lf 3825639449)) (node (lf 892965) (lf 1107962482066227212) (lf 892965) (lf 892965)) (node (lf 3391835) (lf 134148203773988) (lf 3391835) (lf 3391835))) (node (node (lf 117658348617879) (lf 6346364587667236257808) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292319) (lf 9371927874227233570870) (lf 12819292319) (lf 12819292319)) (node (lf 68727597867061) (lf 1071934784022069262) (lf 68727597867061) (lf 68727597867061)) (node (lf 927831143100301328) (lf 135247849914406) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 10846928735012546469894) (lf 6863008534118911098904) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 15839371466) (lf 135247849619489) (lf 15839371466) (lf 15839371466)) (node (lf 139105067245805) (lf 1062930883168059412) (lf 139105067245805) (lf 139105067245805)) (node (lf 878294296917508126) (lf 129749620686916) (lf 878294296917508126) (lf 878294296917508126))) (node (node (lf 3288670225) (lf 7896017198347805163550) (lf 3288670225) (lf 3288670225)) (node (lf 16577650839) (lf 74773770321928) (lf 16577650839) (lf 16577650839)) (node (lf 3490079) (lf 945838390623223830) (lf 3490079) (lf 3490079)) (lf 954870334929666092)))) (node (node (node (node (lf 2483200005) (lf 1080959579020197934) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 12765696389844770185298) (lf 74773770567688) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3391797) (lf 1071939182069088278) (lf 3391797) (lf 3391797))) (node (node (lf 82209907429036952849055752) (lf 954875282128011340) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 7527082325669036064814) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315497005) (lf 8781713105571002810380) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 130849266532388) (lf 3539313) (lf 3539313))) (node (node (lf 828746454143238280) (lf 6715425569931664982032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 74769341095944) (lf 1728707) (lf 1728707)) (node (lf 140204444672243) (lf 9224443971639603740686) (lf 140204444672243) (lf 140204444672243)) (node (lf 819744752580083736) (lf 945864778902454314) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 32438747488267) (lf 6346436651858344083484) (lf 32438747488267) (lf 32438747488267)) (node (lf 130855776862350) (lf 639585917232857096) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204511772862) (lf 9076743921558627172372) (lf 140204511772862) (lf 140204511772862)) (node (lf 1080953531370700830) (lf 1108000964973756498) (lf 1080953531370700830) (lf 1080953531370700830)))) (node (node (node (lf 92919001391241) (lf 981883685752750132) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 7896125290236420390952) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 1125974681821446152) (lf 8389369885) (lf 8389369885)) (node (lf 3211591) (lf 134148203528228) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 963886879429279828) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 9371846808334429126708) (lf 8389107741) (lf 8389107741)) (node (lf 1648379043718479918) (lf 675618012249899022) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3391869) (lf 108856349179942) (lf 3391869) (lf 3391869))) (node (node (lf 12684861589) (lf 7822131139562495524888) (lf 12684861589) (lf 12684861589)) (node (lf 117661167575234) (lf 1098959681596850196) (lf 117661167575234) (lf 117661167575234)) (node (lf 16712130805) (lf 81368424153108) (lf 16712130805) (lf 16712130805)) (node (lf 1134996726496591896) (lf 909835981346619442) (lf 1134996726496591896) (lf 1134996726496591896))) (node (node (lf 129754989985965) (lf 9371756723147742019612) (lf 129754989985965) (lf 129754989985965)) (node (lf 1089988771796639938) (lf 9076464691784659927048) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 3482023) (lf 945838390623109142) (lf 3482023) (lf 3482023)) (lf 900812295390167080))) (node (node (node (lf 42334217707533) (lf 1135007172595253302) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 7822230229749414133804) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084340327048937504) (lf 675616913275142156) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3195219) (lf 115454224252964) (lf 3195219) (lf 3195219))) (node (node (lf 47830836387863) (lf 1144031964036055126) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 7822320307239519846454) (lf 8523341883) (lf 8523341883)) (node (lf 16175186156) (lf 1098956382188896270) (lf 16175186156) (lf 16175186156)) (node (lf 878288798419763216) (lf 945864778902454310) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 270361) (lf 7895981166252251250712) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 135247849357345) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204578660539) (lf 1107966880112754708) (lf 140204578660539) (lf 140204578660539)) (node (lf 927831143905607708) (lf 1108016358136594482) (lf 927831143905607708) (lf 927831143905607708))) (node (node (lf 130854635831471) (lf 8043735265026314502172) (lf 130854635831471) (lf 130854635831471)) (node (lf 65426781003847) (lf 945830694041714696) (lf 65426781003847) (lf 65426781003847)) (node (lf 3473689) (lf 1107967979624382486) (lf 3473689) (lf 3473689)) (lf 810742501865848876))) (node (node (node (lf 43433863536651) (lf 918844286085726280) (lf 43433863536651) (lf 43433863536651)) (node (lf 8120639513) (lf 8043681230626878980140) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642313) (lf 891789696731234316) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 945864778902454308) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 6862873421732043227152) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 9371864826031473524794) (lf 17114325151) (lf 17114325151)) (node (lf 68727329169461) (lf 909805195020877838) (lf 68727329169461) (lf 68727329169461)) (node (lf 1080953530431176720) (lf 1108019656671526950) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 1384489) (lf 7896026202248525037592) (lf 1384489) (lf 1384489)) (node (lf 15839371404) (lf 1098993765584617505) (lf 15839371404) (lf 15839371404)) (node (lf 139105000128748) (lf 891794094777991188) (lf 139105000128748) (lf 139105000128748)) (node (lf 878297595452440606) (lf 1108016358136594500) (lf 878297595452440606) (lf 878297595452440606))) (node (node (lf 11879702697) (lf 6641602578033813061672) (lf 11879702697) (lf 11879702697)) (node (lf 1761493) (lf 1125974681820905480) (lf 1761493) (lf 1761493)) (node (lf 3260711) (lf 1107967979624480790) (lf 3260711) (lf 3260711)) (lf 1080958479508570156))))))
set_option maxRecDepth 524288 in
private def p32758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16942c8458d8b4a163229cc5a90a7115be2d3856e813f058404f409b82c2026a26ac5ab09a9136e2d584da8213057c084410382be040a082c15f020904060af8100820f057c08345718b4e15c22b6c5a70ad915ce2d3857289af16ac26b465b8d1619ca316c68b0cb517de34585f6801b18b4006461d8c5a18722ebc62d0bad196634d86588caf1a6c32b46138d36184a338c6ad0ce1189635686248cef1b0433b46558d821952314c6c10c5119d6365867488bf1a1c22f46818d0a117a31bc68308bd18d6340845e861718dc18545b98c6a0c2a006c5b9001916b62d6800c883b169c2228549086210720a5c15b029505360ad814c829f056c0a7414982b6052204ec161013905460ad8150a1130ebc8444575857215d2836c16120d9413e2d5904e86c30c741b043bf863e0efa7d8c5ab1f610cfe18d833e867b0c6c19e43c1863e0f021e1c31f07850d9618e836486c70c741b1468d843a18340d146398616117c34686388c5f18bc185463b861618ec31c4619843a0694306c60d0c31429e0a98090a14b0e5c1a050a3814201ba850c153025d427e1e2909d882a0ee284dc35d201a0eea7f1c47108e611b473941e5817a3f8a0f0c1e106220792301c0330c053f0e05e83b68cff00b47e145b38b6600322e3c67f0b8d16c62d8800ca13314dc28e46a5884a0d92348c6910d491ae634886b88d1f0ce4304cfbb0c1119ee19c84bf0d1e190220ec41d0b1e19ec34586d28d4700cc7f68fb28d1f1a8c34750979f9e0d7284ac17d0b6b00342da8600961b00cc586509387c200c435a509182a603ea35ac3390c7f003431f86b50b5940be35a902ea11f054c04a4fc787020d72586cff102f92c2e7e381a294f32c3453c849b161542360ae80c304f60422845c03903e6016c83150898b5607e424184daa10f0b2c0a25085840e02b2349c4bf06b219443494117822e034a841c20f015d4206169858489b316ac26c507f81e2056283ec5090b0541ee15f8572a0f317bc2ec505b890e13421b9c32107560dca33ec45f20b605422fcc14d083e19f42fc507781be041283ac15d0576016c09d45758b4e10dc27f8574a0e708ac1188d708b9b117c2e681048c07180c0bd464b84fa06422e8c5d10c76192a838c0c308724162837c69d0b9f1a2c2e7506d83f60ecc04d506b82be09fc082905d0a79170621f82bf0b811b1636285ed8d1617b22e1c5c30bf13ffe7ff84da826f057409b506982ba09fc06181378212179c09b5049857e10fc2b890490a71419e0ae81368c0b1a6c302505982be4162319c30b020e18cc2eec6ad0bb94196319830aa0834104185506382be042404f85dd0d5a172a830c13d01a1188e3658622a03f407c09c505f84fe14e4084905d8d62178634585e0a09b13dc826505b8bde1a02361c45f0b9b177435686848b7f16fc2e6467d8b8619f22e0c5750d8a17042f681368bdf1b2c2f7466d8d8619b282cc1090bce04ea350c6b50d41415e2ff8fd10431415620d9046a0a7033428545e78bce1b042ed46998b7e1a62828c6af0c931a6c32446078b86181a827c1fb0766136a826c2b90ae9412e15f843f0a7a15d4824c6a90d7f1b0435f46c38d5a1b0a2f1c5c30bc5411e14f8fd9817a3f627f7c3bb0cc7003433186910b65180e3018fef066d41161028192a0870c2c29d90418b7a18ca1a0c31b068140fe80f813aa03b117c80e83d2a07b1694216854d2073117c81c858ea077117c80190398c3e1a02814c2790b5240a2364c6c90d961af2814c2ad0a9a40a281bc2c5206b0bb418c503385ea098a818c317061e0772817c63f066d40b6129825918f540ae1af839a8c6318c418550298b1e405e80b830aa04f325409e8d8aa04b0c6c0075023849e357a810c61f0bc92946276852a933b16942d4899c8d1b170c34646ab8b4a16a452845bd8b7a1aaa80fc45f0bce1b0434143cf885a11041e7423385b208ca1e7c3b508be0f3c80ec6830cd71b0433546898b821a2422f501b9d120f8474d501984da146c1859003202f18bc30fc6cb0d91174e35a85d284670ab41368213061608cc30f86c10c61405624484b2a027081416481bc846f08dc2f486218d5a1882808c2c9047d403e164820506311836348860ca01b193c330500b9fce0eea2e2c6a30b89164e2d2844b0b2516be31f85af0c9a0d62804c5950a65189e365862686770c6c19d50078cae1a6c2f550058b4a113c2c950038b4a164a800c6c10bcd3ffe18586990d3618d27fec6610d6f1a8c35b4fc79f8e3f227fdcfcb0c113fe62ff85d58d2217527f6cfed0669191633f86449fef0d747e381a48c23014c0e681a48b7716ec3084ff58c1e16de00685b58b6e16d27dfcfbf06693fce2dd86029fe3180c19c8fef8b76191a2fec5fd02f93fb6322867f0c013fae1dd8fe986723f9e31f86b50cbd193e351864e9fcb094410e4fe384a20f7c7ec4fe184363f5c1dc46658cfe19927efc6910cc53f76019817a9fb7073c0d04fd9877608747ebc6650cfe186a2fec5fd0b5e185410e4fd59f6e18527e9c22b04353f4634886189f9f003432786a30b613f3605080929f973edc0bc4fc980ae0d6a7e3c60f0ca319fc3284fc5870e3f0e1ae8fc186723efe7dd864c9f7b183c0d24fbb8d6a18fa305c6a30c153ee63048fb78d6a17f27dac38706713ece019817c9f630ebc0fc848309b1) (ReplayFast.packedGroup 6 0xc5c13151ff8766026c83784d6a3fb11fc29d51fb83fa07722adc2c70ab6160a8fcc2ad04da16e28fbc4bb09b147d60ff91f385ea07728f8c317062a08f28f7c2e901c2146c0b9810704ba188c2ec51ed84fe14ea8f5c0c323d304241e9866b0bb518ce13f86329fff07ec1d98ffea3cf139c24344d783f6135a8f2c6c50271478e251846aa3c3122c1ba83628bd717ac04f51b584f646d28efc3df2251410e13f9042a29f114c8a746a98d5214f28dac03703ee46d408451dd8c46096a8edc68123b319c41f451d78b7e16e28eac0dd04e243240a850bd96ce35341e48e7696cf0f1c1e58d3e9647014c85e4b1f96ce2c8c0c38b1e96cf06140c58b6681970b4c0658144a3a72dbc1158b5ea3a313d429c51cf809602ba8e6c0690289472e10380b0a39302f47f751c7806600328e2c2c90479021604281a4a387122427485770ac947060e087eea1d7124487551bf89e2436c1ff83c09ffb02dc20d83b91ffa153a8dec1df011d46ee2ca84c8a3730f841278fd88bcb419c0a685ef0bc946de08291b58bba41928d9c45305d6053a8d8c2bf0ae144d6876821c83870d1c89a41c183820c540e151af8802012a8d6c1fb076613628d5c31b063a13041cc51a988ca142c28782cd05120c628d3c2fb0986168a8d2c07505ce05428d1c3ad086a1a028d0c27f0a71467e20383ff067d467617c85290b4541f6166907c891f123c1ca83609e970f841db408381061714320833499ff33fc7a5838b071a3cfa7a5cf4b07123d0a8cdc4f71bf933fe6808cfd070e33fa8ccc201011602b28cbc55f0b3d442e17e910aa32b0be42cf5193899213448c8c20309c9463e19e8401068146361428262a01b106c806518b8916138c257518985ca18e27a0cf41068e3cda8c3c41b077546162969183880614ca8c0c41b213545fe21190daa2fb0bdc0798158a2f708141618318a2f312bc8bbc2cd0b0545d6262820309c545ce07683390bae191a8b8c5950a5545be12780b922db16d40bd516b8992022c26543f987f213bc1df5169818204128b3c2d904da18c28b2c43f00c2128409c86c50ae5458e13c84f70a71458617c85290b3d457e16884ab0b09457610780b0a2b7100420780f88287050c067515987f60d028abc5e70209090e038806d040e02ba120c243062609028aac02d0669454e20a838106c945463eb87d309361eaa81cc45305d640e28a7c2eb0b21453630f8590a297109c0955149824a158a8a3c46308ce45162b081270ac5450e0508046a28304e483685eb8b7e17aa89fc27f0a7644f626c86990d5d44ee127802f0bf91ade35b860b034612842a7513983de12e41d9913789b241bc04e513587ca096430151338172093c10c45d18ba20d32898c5bd0d0144be09e8070a25b014c04145c7827a0352042c5c70109418e01c9062a2570514094501f82ba0aec030901ea25309445864ff780ae3fda7f0c0bd1fc1121e243846aa24f061c85c51258fa61f6425c87aea247209425b881ea2431afc31b511fa09e41bc836511d885604ba88dc05706b144661af842aa22f152480751158bde0532368c6990da1444e245837506c1444602781a0a21f013c14f868ca21b121c264510b898e168a884c4f1084e0f02883c63f0669441617a9103850a0992880c201016112561c38494a1ff0acc2b886bf0c6143f67fa81a2a1f701e404e50f9884e436a87bc259198143d627283150b0d43ce18f800ea1e30b240fe83188c5b18b418550ef878e3572348c20909c117fe34885fea17300bc0bd50ad87be431234ac0b7004a42e22ddd0170b2112fe0d390ac893f133424bc20f0125125602b8497092a127c25f81a10b761a52876cfd10b65004e8768017002634fa876cbd900422eba875c5670ac20b1c2c350e5859a161a306d0e500d909a60d1860d0435099e134830f04cd43a60108d3ca1cf10541b38fc8a1cb0b3c0df50e3839a2e622fcc4470bf1438612c82511981437e1288bc6a1bb007c6aa50db89e20f0a86cc0a300d5435e11c850ea0d304f482580d101aa0a9415390688b5f0e1c2d78fb4a01b0d7480683b8a1ab004c5f350d3a01a0d722e3c5c70c1d434633183b6892f015c24b446d88da39c2349c20103bd125e1ac86930ca6125c2dd81a0a19f09fc31c50cd88da3a7a865c1d303410cce1c38332a19317dc18550c78bee18aa12bc1cd005605f2125c257049618e2862c033066d430e3148630a183099485fc28501ed147628e848502f542f60e681a0a0bf417c2c84fc1805a0e247e08358a17716dc30d8218a173004c00650b782a6023a859c2a5216542d610c80c51f8542ce1538318a163104406950af85a60512856c29703451aa635486bf0ae142ae0188336a0f711b483d50a987be0f8c6dd508b817a396283dc47708ea39c283bc3dd07020d02835c2d10b0d41a61458318a0bf1a24369504d9de211d4769502fa05e16b2825c13d02593f1e26884151f8d412623b84731de1406617290188bf3056c2fc503f82ba40fa81ec2df207940a616f9028a0670ec4845500f8b4e4122365c5a720951b062d4905e8d5b0a0c819469b887241a22e0c15d0b811a2e2d4906a8d0f057c83b4373886a0dca342c5a720f51a0e2d4904c8ce70a24807453d8b5214f229dc5a90a7504e60ae813882670574099413582ba04d209dc15d0275163e2d2858e8b23)) (q (ReplayFast.packedGroup 6 0x31ac5ed8d41027a0ca43468619034e073403580a119a90ca614b829f209610a474540eb81ce008c05d80eb08e2039c1c9801d004611d419481e1063a003c7268c711d3e073c40883751d39039e23880e6833f02ec8104191827a48a2075ce49049e00bc742927d039e11e423a8e8b0bfa3a1c95a8e8281cf0d542e980eb01ce11f424540e78ba603ac23e80e681d7093c05d802f0c8a4084300861b033d039e1f0824f017600bc8a985d71fe6187407580ed01ce05f40bd8219043a09ec0a382e703d60a5c1568b490b7204bc302841503220d1c8054603868e061430151538c8e199c8a951d585c6475280cc44b203119fe02a867e8cc702f433151eb887247aa7ffc5ab1ffd40e62d29038a4af495c92d5287816a4a1a00cc01d003147de1d391f6a52b073466d448b88ea122a8e4c13d02514256145823e8ba711f471c847d25be02f48e48e4d252a42542e983dd07223a7a94ac05319b5472666a8e49039a014c94a45d3849e00bc05e91350b5a472414b85d3082a03b40a3812ea5bf0e4c96f52ed88e22f82975c1cd0c3144ee0e6913aa5d315dc2b04f8f88e23e3a973c47119cd4a362388ee087230e441a04fb5805e4a321acc31d001d0cce1d5903e800f0e1c1998fb50646001c1ac50158aee405295ac42925694ae6195832725714b9623e84711b814b8e2bb84aea57300cc1db8fe7066d4a0627492b889231244940525589224952913c47d244d408694b803107c2408486852e18c4e0a8a7f2c345030e180a7ebc3df1fae3f92725c3ff0a5d122e727848b1c95489e2388e8081cf056c0af80e69e97106c1c392268c8b191433290ab064a3d2a94bc32b064e499a810c32524dd153e2a785b28d734084801454f9fa21ae410d92970a9d4b7e23e8e80a5bb15dc25652db88fa399a96cc20b015d4b5e23e92d588e23982969c3110b454b461418264a59f0bfc2d152cd8096011c965c20b03294b2623892aea58f11f4962c4711d454b0e2388ea4a58311f495fc4711c714af62388e4ca57711c47d452b98aee14420cfc17d033e087295bc1cf19e90cb61ab832ca56b0a5c8e14ea188e23a82959c47119b54ac62388e8e97c711f45f152af88ea3a72956c47d1d394256017824f039e425289ac02f049e44d2955c1d303492c2e1b581ad161549f6017824f24f94aa602b829f226949f614f927ca54f106c952c29f1fed4a8e02b835ca51f00ac14f8053251d4a86103922ea53f410429c465b8cb60faa928c05324a149ee93d852a8bc7178c36a4beb853e2faa94ed00302a2170e2e186d4a5370bcc2d152998ca63f2294bc569043e144294ac02f049e4252949c22d1d0d49460159250a5230bf426385a08caf195c2ef528f9fea1842946c24f21754a2e12c8d7ca51301ac1bf5287845a0862828c53b20a20d326b4c3cd1ad14a1621491e0a5070c440df528188520d8a928c5b724a149fe050806ca31f0d4419f43938726463a93ec1cf0bf949ee29782f90b4149e60c481788cff0e2433f52778cae117a93ac29f034949ce8f6905d020d49c62de91eca4df00c431f90aa9f7f3efc1ac526d803231a2934c01d24d149ae2ca85668033006c00c8d3e9eb708c47ad526980423132933d0ab1fce3d2a932c0ad008942661e49098a4c70f241e38da6a4c30f241e38da2a4bf08242724fb18bc61b1a34fc22918ad063e7d8818f0c0e1a7a927c22b045235aa84cc3c71ad53f5684c8fd5249d415e82b817aa4bb101c2059142a4b7362400f8e76a1d3008c87452598046008469c5257804600846a6525588520d92929c281047949463078b228cf70e3433d524f849e449a926c0a10089492e050806a9fd33fa41db524984a2180a923c3f722e1402e1f0900b215549161a28be0a4870f7c19b52419cc206247184335804e0d1c19a5235806248d291fd233008948f61008318a477005400f8bb4a4730f840188338a46f1394266523587c23fa47a546638062198c7a550ab87c242aa919c11f081e0122918c209041e01ba917c2c9037d48b611f82cb01a148ae18a82cb059248a6057806aa44f0f840188feaa44b0b0411f4fd79fae0eda911c2fd0a59344e9058d12a44316542b0521f8662330a4f7cab113de037c4b4493d927a27dc06e8972a43b1374264493d81ca038449e521b85f6056290cc201015d32b66568cb70452340a90bc1410631485617e85a0a427170c35941b9837606e418c4cad845608c465652118b2a14b27a5c0bb1e9544ce1c8918e8bff061c2ff5099845644ca2ffc02f04b205ec2ff9098a37f0fc41df51538672454c1dd4423884646fa0d1c0570345483e1158cf89a2732c41e68d12a41b080c0ee520b878e0f2465b52098cc60ee2867c15f219d47560af91d4a033169480c463382be18ca7ffc1611ffd410e0af9042a36b05848da408580a602128b7c02f22dd45ce0189172a073056c81c501f887a407a81ec445207940a62229028a3f30b648fc51ef84de47ba8d1c1612345459e15691669f8301547e046c182be1b028ffc1fb23fd47de0f791f69617015c585516984ee45a28b2c2bd22c917062d385c0a36314148bb44d78766135a0ccc43f2361065e0cc8317032d46ee24691baa01313b4804517189da45c2903c03302f11a9618f86a48d0b10fc34251cd859e4732902c2ff0b3d480e17f8158a32f0bcc8cb52018622) (ReplayFast.packedGroup 6 0x328c647829f19154a5e43c887709ea21ba935c76306421d72933c7f500c2227a92dc05b00ba1fba924c463038212b4910c2090379481e0c287baa3cf0224260839ca3a3110c22cc3a308b142c626281dea06f01b495080709e2f11f478b4f2f835a3cba7fccd351aba093c6bd45d388ce467c3fa85d30806100420283f507e6200419e87eb0e26099c81b87e31ff246bc023820b032a0c3c1448159022e1f7c287877909f6031406e8d348ba7467c23387f9067e10341a8840f1002065c38987ab21da174c8ad852f0fc642c428c80e108e637222e9c33f081e1c4c206880104fe0d441a0919f0fea0a0487780d901ee0bdc132851323ce1b9401b81070bc21ac48e891a1100613cc2e951e7811202bc055831522a7418411e50ef88ce099c13182f90a5543b60cb87ab0e2620043fa84670fbe143c06984fb018a2d7485acd4d0316368a858c40f0e26103440087f908ce456c29787e30a3203847105037a33e1fd41cb83930802100c20283f507e61fac400871304ce1f8c7fc91af008e450c105808906f2138c3bc87ef0ffe0374190847f1c093fe60cb87ab090a00f47dfcbf7187a09446094b4780822c7c58ecb4703122c727dec27d090214ea7dac1fb01393a16145811e97cf054c07b4bb382560b141544b7f805e05f47fc80ec96f302dc30a865f21692d8e08580f696bb2d745eb8be7045a2eba5aecb5d183208c45d94b5d845608a45de4b5b98762f841158c1296b313b4246926a96a72d4c3bd868b10ed2d4e59e8719033a1a2c4004b3d8e2e1a2c4104b3b87fe0d8c03280d0966f0d1c93348819fe2481a43fc87f110211aa596c5a505ca4192595c06723952ca602a83890c7f00b431f91549417152c80749fd8b6e3ef24fcc0c1131927de83c814893eb13b429749438b4a18e2483ca0b120e00e44a149f38aee1432308c4e30961095e12b861093e30e1c7df4179830a05e24f6c4810d1527ae876821a93d306b411487de93cf279c57080df13f1279e07080dd13f9095e7dc825693cb13b47424905807a241249cc0b91f6924ce08783d901a124b620490b091ff100c479c409077d1e96202840b077d1dde27191e709c91d26187830d04791c26297859e8da3155c2cf46c98aae48122e8c44b0a96163c364857089b300ec24285d1013911661ab842f0c6e19dc210434d86620d321c7c331071d0c2610191f286071174184830308b212dc26c86d10b210106384804102ba056c3a387488e131e9438444cf82ba057c499893b02c223cc75d80ad210a24e4100892d096e133c59681ad16b51c260ae815f00821c1c384404180820bdc3bb88ff02a6098a47fc9e511fe2dac0af89e7062a0b148f9877e93cf01043bb89e511fe0bdc5b5815f02420c643bd8719040207fc022477793ca23fc3bb804116d60c5c141926502420114043815f0eff1dec38cc7190efe003a4f2c8ff0eee010417b82cf16da0c5c0de48ff80821e9617b87888c0f181c359477780820bdc3bb8789850a2cea3bbc15f02c21ddc05086d90dae003a3bbc04105ee1ddc053921716d601043bb80a70242018c17b815f0ef61e2400781dd0e311e26818877f8e26067438b47198e2a067438c477b8e461c94007477780820bdc5b5815f02c22cf402288f723ea23e40ce812111fd1b7e16781bc8083056c0af80410e1a1c2c007404182320102313c2ed04c50cee17a923c80831b7c85780410dbe056c0a282cf0ef50c1610381bc80830a148568b79008200fc36f8405050a2dac0ad8627058a0c144f989f713e206744f6919913ea0cec3bf46278dbe0512182c15b060a1e8c3d2800e860b0b140ad8b75058a0c34594845b060a0c0c0ce87770ae61af431382a10f12058c59b8b5916c608b42448b5d04ca13a428685250ac51e260ad89e713ca27ac8cc833b13d21dfe1988b2b035a2d4a3bbc15b053e2d2c0b187750eee003a36fcb79050a1b7c5bf814116d6056c053903706320bd48778789033a1dfa877c15b16d6003c5ba819d0ef92dfe0ad877a8dbf05840ad80630dbd2df6167820700c606f25bcc16102b61b7e36e86de8f2f1e5c3ca800e8f1b1e2c3c6800e965306bc0d88b288ef71de43bd800e96eb1e1c3c4800e96e3018c8424b3d808a0a0c5b647098e12003a59dc0ef04c52ce659c8b7116760f345bf4b39967a2ce41e58b74967b0f1c1e48b3c968b2de45a283e116f91d263a4800ea15b0b2c11e46df8dbe003a81ac2f725a12db61678319040a081c0224b6b96d611c45b6502185ce053a805c28120693bb60e781788d4305ac10d451d8d423edc7dd803307be094428e90ac93df0f7c924493d927a27ba76bd01b1b911a4625486909aaf355c7688ed7079635526abceed21de355a776c3cd07923bb27f0c3fd1e33100419e46cb89ee1b2a785c2ad04ea18ba75dc20f015913ae27583c09d170bd410183189d0f13a4206850a9d0b12349104e2f8a160b3411e4d699156470424d88a699ab42c4287435b80a20dac1ad4b498a86104407c80f70d1b0bdc13246458a1a142c29782cb0502033411e46058c0a38ba30ec2a905e204aa302c47d1d7517f609e812a8baf20b441a83311075174e166823e8b733c640ea8eba8917207c3ed849b10450ca61e38d6881d707340ea8f0a81cf0a7c7f0400381ce4a5c07380170042008c00e8003049e02ec07591331c92))) (q (q (ReplayFast.packedGroup 6 0xe3a368c2f30da131ae1d98fb4836f31ac64c8f21036e321a635ce8318d606c47244c99835e06b464c526384ee498a9eac35f06f14f4e06293cea7a3037c08353cf876209dc83146758cea107a67dc1d5039e33ea9e6c2c105de0c625fdc017003a2e222a8c551034a16240e2905a979f4d646d98dcd1bba08ac41d493d979e437c5fd893d17852f3e38f882726d22f3a9b9c291050e0a4c9b9871f081a4dd4146828726e6209c14985430522012c4968b5ca73705cc40353998e361cec393848316b54e269c493990dad4dce9b9854308ce0a44146828705261504201840d081224b407c804b077e4e8c9e59241273603fc811c25320454f2e9d2938c9df73bec1158ec6a1bf4f1486f8bd0a79307e40f887fea78f204c45a84b911794f169d2825918354f0e428817310254d569aa871ea737490438f87312736355a9e0c4c303bd44de18b830f2062077c03984b5226d4efe397803d11054ef638b80370dcd4eee779818b1c794ede42d911f0dd52fee5f68bfb04562f4a9b9d373051a0a443d98543050e0a4c201840d00964eda9dcc6e1008a1f1c38787b701ea1dd404880dd00ee2e5a9dbc70f01f24db45e7cbc1178e08ac5e753b584a24ece6f983df1bed4dce01a829105261c3c1438403081a03e49b687bf067e4dcc9d8c347069238129d7cdff1b9208ac71453ad8dc24eae01c87bea7531f0c3e986e108c601bc3d584b100be12745c953a784522f829d2c253049e2ff29d0d3a117994e8e9cf8fbf27432f040c38bc2a73f49049cd8db3273b062c6eb539b830a4e6a5f4cbe917a64914128884aa73706241288ea2a48349040c2818b1d894e6601d8726a72f34e40c48d46a72b0d9c23181a702c6017c250806f096631ca646c7ef191a22aa9c9c18717b92efe01c86e096f34e4c5bc8bbf04521edc0c38bb896f32ebc5ed8be917c22f7c12883df0a3a2de29c9c8270f663efc128818717d14e466068345181d2efe1148251177d4e3e0c38bef068a2fc25d8c187176149165ed924517b14e369bd8bd6a7171f1c3df83310f994e2601b803d0de14dfe9bf8f4126f54e1e15b8132a6fb0aa49be88270f6620ac416803d17d64dec9c2818704a230f29c2c605053e2ffa9bed37d0f6e1efc3dd821327073d046068c0f068a304a7a0cf4127030d241a58f32a6ff2f5c72d83491cc14df69be87e71092218c0b1803d17ae2fa41288bd2a6fb4df49ba803d04261fac0b19240a6fb2fac0b187e304264dee5f6818718252fae5ea8beb17ad4de63d781630fb54dde12782511a6d4dd63db803d10952eb65d6882ca6e74d9c9b6803d26e32f6c9b7c473184d4db63db80e10f992eb642587bf111222140709359018a2eb4989536ba6da0cc43e3936b0fe54db63e687f926d700f40b18bc0a6cb0ff49b4936726c94da69b4885501ba1e629b4c0df01c21e129b3ce011c1a0d2c5e5536587fa279c3df888926b236ec0c28bca975b06145d65363842634a29b0c7590ece0cc43af535f818a03043b1535d856217929adc08b20614d666e88ddf07be37529abced308e638ca9aac70f02e61c5a9a9c7e300c61d5a9a8c7db00c61d4252cc2b105760adc52c534f81ea0ff29a6ca45086a28fa9a5c29d08a64d2a998c28326614d2e14f9349829a170c2c753478b5607e43175345889a114c46f534389f609e429c5341819208f299fc2ed22053e861f08fa0a67b0bbc5d9533b849e202a906d20d09914ce62e19002a64f119c993533788ce0f5c1df5057816a08a482b533587ea0cfa6b6cc0b1caa3c3c6b682290c0a099c6f7824f01fe209c742871ea66747c43a481dea6630be4132532f9caa11cc796532d87fe4422995c8550662212a994c1ff03b94c9e2038401077d441607b910501f54c9623d8e28a6473724990c4731c413fd60d6801b1fea444298ec035006e4c722b9c3ad0876026c2b986bf0b914c7e1da8b73079d4c760cb87b2a637031c0628706a63323b446584fb108938be2338241051638ba98bcd3d1a7234fc69180031a894c5608c80d0a62734e469f8baf1a8e0d2c0c487bea6230d4c986931117b22f6c1a2930ea6234c340c48e3306964c3e449848111214c363e987d508fe1efa985c04708ce48bc0df80cf06260b440c98703112a143442287d700762d72984c8b70662224a983c2c70551398e1168e62a60b35240d88c4ca17b42f47378e99079a3512362c6c520cd4c0e26085a0a13308c46284f13892606dc1b691c086530ca478983cb1ac9322e0308c8a9e37426478d5301840a4bfe16181bca5fb0a3c038806d040a323e01f8192990b323c0d68c8523814bee25481c0a5f300d40cb52f7a5ee08a41188f56a5ef368c1158d74a4c703140844f5b862a369e18981949b330b442538209037d36166c292631b3135de6bb82291eb535de6bb822b1b4d4bd60fe81dea5e70b0c09652f188ce144406a8d5ca5df11f46aa52bf8fae126c3e9421b817a086a7a4c1cd09153a767f18e9c9e734afc7194f2f9c9e04b278bc4dd0999395e36281989c9f0b0430e4c859e720dac7a443699c9e06bc64283691911393e634836918d9328e78b8e4e991b219c456854b194632340db81b11cad328e6518f2f1d594b7e456878f102246cc0398075015a1bd295ac4751c8d4a860c386a88bdb0c2c2f6906690f321e42508866991b31e40d78c8c9947) (ReplayFast.packedGroup 6 0x25744d189a9134210d42d2844b08ba1b0a0d9c0d70b260ccc06390bd087225744b081b304da09dc4a34961948628b45138a3912b7084c1908d6e836705742d2844b08ba400c36686d5200218ec0d9813a8667256c51e8a49129e28cc21e80610b4a112c060833292b705740f8816312aa266c80c897c92ab03046a3846f1a99164e0ae80d70b2625544ad85e312bb42f497b81871aad256e4ab896112b625744ac85a508960b943bbc4350d870eac81d469f9e661b32340c3b50ab5178e53685811525164e4ff8a091402281c4cf894113be16062ac85e32809156e6a28d9d045635ca2acc2e50b25154e63a869f1921140618a85828947128c8f184f189ca0c542c044a3879e1ddc23583150946161222dcc89193606bc63643cf879e1514280842f88d6128c27284df062a123495a43cf862e0c4c1358293051a0a4414384e509c6124c25184a5094e12d42358501081a100c20485830ab6151c2a984f10ab21a041e7845b0d862ae450d8abf158a2b445598acb159e0abc16c81f1075610bc1908441076a2dcc31c46c392d61b0c5728aed15ee2bc44c1895f15e925ae5218a4f149228e4526895312bf0eac19080c5263d1b0e0f881630d862c0c57d8b09160e2bfc1da83211cdd1b0e10982d9169a459a22dc15f130625d44a9898902c6084c5a543cf8d86257c22d83cf12d6146c8e98b8092d7057c4a3897d1302058c1da8b54879f0ad422585a512d607c480c897f15b62b5456b897707560c8406283ce92ff169416f914d1e1525ae2d2845d0b221b4c36a863b03d225ac4bf842f086a291a4bfca41085a28f24b5c5a50d124f9c1d58a3b22ea283222ec2df05ca287222dc44b0b4a261c2c886d308b625ac50c8a13085e0eac344445b82be116c22e896912de25c41908a7492d707c422589870b221b542d2863b055e25ac01e897e930f0b7c1728aa892ff112c2d285910d9e1b542ee863b020e0abc0708aa892bf16944bf81f112be2b345618973156e111421783ab02be0b7c157863892ff16945128a3f269a254452582e50756057c82f495f856a07c40b1895f15b22bcc4bf82df088a057c9f6495f8b4a0b944af8b0515fa261c222842f0756057c31c495f84264b5472c46c38b4a1b0c5708abd1622263c57c8a3502be03140f8816304651b0e2d2844b0d862aac55a8a1112da0b9415781f102be16ea361c6c31452287c5198a8d146d1b0e15a81f102c626443618adf12be26324c8cae31322257e0af90188d87112c1da8e9b16aa146c56982df27d91a064da86c313ae26ac4d9895514b20574340895f140e00f409b46818b4a112c52e83ab14de1a044ae8a050bba296e01e8108936b29c45338a99152e2a2453b8a811526084c1da83211e691b0e36189b394d229ec52d8a7d14e62a3453f46c38b4a26cc4af8a8b140e2a1454a8a6102be00f421a83ab088a1b0c93149b38b4a112c52e83ab136a02fc4d98a6f87561694190843514ea255c537815f079d29d622585a505ca146c5bb903a936b051402c89b494bb2a0c5438a6b14ea2974546c3b50a36084c7aa49b5889616941d589af136729b44ae8a8d05ca146c0af842f207526be1d58b39135b0dcc21a9276935726ac4d789ad01ae26d44eb89b313620b941d58b390b4a112c28d903aa56b160c2c28501090d14161468505047d395e175858e8273395c09c4ca3994611dc95a4c05980a2f543028c07032e0d4c0c39415868a1efa974c4e909124ba27a5c0bb1e9517ae0f985eaa8270fc408980f8a823042c07a5057830a009482b464ba2b60cfa303c3df076d0c2624691bb0612134213cc48504f2181c325540f884a0f0aa06c13d019d09a614f8268a817008400b8471177150261148f5307923cea8b3c2ad0426459c31482a0a80f355c0c290bca80b09c407081048cdb15c433683d0a2d30bbc8bd41e38402131c17e81e2a0170b0480545e781820adc8b485e720cd500e2aa8a509c97102472552ab861a0c540ee51bf80a64aaa86bc4e90a87150c1ec90d6a2ab0f5c8df50cb825e04ac16281448c13432c1c6860922a948660459218a803073c88853ff85020994186823ea7fb4dcc12f852ea45b48b406953fb82563a0c09653f9862a0c5c11f518f87ea463a9fbc40501a1424e05d9092a7eb179c09d4b1788962c5a643c44b190d1a1e34382dd089a037c88a85d8a7e703bc0ac5157841a0a0c18c45e58562037c2f25075818610e48ab90668bd741d402d85eaa7e3165424684caa1ff169c16e90fe84bb09bc0b9825c871f0e941c745cd82be10e406185cca7df022490153ed8b4a0ab42a685baa53b114c04084bd253904e621f82bf02714fae061843902693ed601c8fb4a7d34ddc8118d24a35b0bf42cf511b858e0c625c2c05d01822e12837d1ad20de31aa4f3d11b00ae3f3a26bc4d70d3a178408281090072279a9f3c44f074a1a229f2c15d087e448434253e3841a138a9f0c321203909e613c853ca7bf15540964f33a002419a788cf331ede0a7c788505f888a417a9eec4a509c94f6e01a819aa7b30b740a753d785a20b343ef87e1001d2c5e28a858e92ab277c4aa80c314bd277e06380c112b9275e58b89df13aa10b44eb49df885e10d44ef4b17887210f42198b16a3b703747dac271020d3c861da844123b53a0e17881589933428c167806c990f146c2c7438f8892)) (q (ReplayFast.packedGroup 6 0x1c3c0f4815b200609d480b42359b324dcc23384110812100c2a2840d11fe2d24279826706ae45d436182350e6a1c6c38f87430e261c5c225851b056a07a412d901916be2dbc1148b4084b70cfc6cc84b509c6137c107820d094a096a11ac267067e36640af823510a61fd445f8837119e205c07082b50a3607a49ac9019039e37ba11ac15f04ce0cfc6cc88f711be1fe442a883b10360ad413880c503d2148c9f48621046923de0af82671b3223dc07087e31016209c43082b503d20ba413b80c50b4a112c18585930bc2213c93184a509ca08349ba48f782be099c9ac88f70fc6202c4138861056a07a41748277018a16948db48f791ea0314423851b264523d69bb8d288d87099c44c8885105a212c3938889018a038428d8d3686af099c23384630eee12942bb836108561b0c446887f110a212c441872711120d5c1da80e11c291b0e2318777094a0d8419f86c30e621cd439c872b0e5e0d5c19083311ecd1dde231919309bd1b0e133833f1b3215f42bb86c30622083c106804d26f91b0e133833f09c6065418c905b00960bec9b2936926d6175a35cc3a50b4a113c4d6469f8c4a49141a583471d0118de0f5803721f518965ec8e71031238ca311c163175e188c4e880c5125d188e06389f88bc72ee45d88bae8b772e245c881871715164e1d5843527c1148e2d282e920c9147e0b0815f11f623dc0b18b1d16ad140602f843507564f4c1b989530caa1694225863689e3281c4a88a170a3e244a277c5a50b7509761068291032908be1d5843527c208bc31c425b809a096c12e84ef0a4613c4280898c8a4729b456f8aaf02c64912280c4f116262c448f78aa489e349149c78bf702e6295c0b18aa084bb13c4280825d006e148c922938f17ee307c0b9832114aa058c54f4523806e148c54e8a53154e031415a85a505ca46d2291c1730a432fbc23e8bd284bb09ec0af85211232246c490892b12520ad417080e1165a189412e4521807a49149c78bf7183e05cc190891c8a03140448b891f1246058c01e92448a0300dc2808aab14d22a8c57280c5056a0ba42d291b48a0349149c78c1f06422ab40b18a6a89e313c44b1896912f623f44ab897913060ba413a84350756058415a894289e313c447b88fb11f22404481816302e60c8471944f184de0584278896d12ca264c4ac898b05c2169415a8435075a18e2278c03b248a4e3c5fb8c1f02e60c844b3425b809a13c412d894112a6251c4a2894b129223d415a85a505ca09b421a83ab02c218e212dc50104b628045108a0f143e147e02f93d28a03057c484890d122a242c062843507560c842d2901c84b709c40af85010762096c0708a4d140e4d3450b85a505ca0ad431c450184e2057c5018a11145e28e415a8435075a16948c4425b876200e47da92450bb2177c2ee86230b7e027c12d8a0900be290a12dc27102be16941728b2d2346096c1138a1289e328145228a231492253c5198911142a03840af82711f6a0ad42ee8b2c89df13bc482892689df00ec01b898c89db06140c38c0689cf128c9dd8bf8894706140c38c3888bb3a8473b442f99fe3d049208a30879f3e9c6d083cb1f350cce6118bbb079a3102194c47325ed06ce1948f1b1e49035e1e780d709da10ba06bc3cf0a2646c425184e709de148428f8523082213c424984a5094e140427184b50b060aac18982c705a6102420680d703660ccc2c9845d0bc6031c06289368bc716042f1821315f2195c57e45e395d6195c57045819ae635ec1e38d6e88bb2ce42f180c70b02117432bc3211ade36246c0822b16cd17965da8559869235fa22ec43908ba2a044c98ae500c24fd4a02445d8872112c22e8a6915a6018416f86b90275117621c85590d9a1b3c80085dd0276117403089588b03031c32b85e51316160456e4657932e2bb457f8277280a038416c821323ba17622f2c439018e1694225865714d625ec56a827705be40cc801903b0bca249436683a513f6400457380890276016475d46578872031c34f85588bc7195c2f189db1262271406285808caf274c4e189cb0d8624ba2f1c43507560c842f1893b1392273c06282131add178e2d2844b20760b7c17289c08b272ce416982c705564f5c2f187770b262b144ba8ab3157e018422e865706e5178e56189bd12e62af421a806101860dcc803813a8667035c25a85e306662b1a2f1c4b50bc6271c4ee89e3126a2734361c26d0ab20b9407082130d9e189412d45e3896a1b0c4ad80c112aa178a4adc15d131a266c4ca898507561694225843d05be40ea4aac4b50182255458d858115d125560608277087a01849ed90588d872a2c58a899916222bbc580843d00c209dc060821320b235d41a58d6e83670b4c06b81b30d862a2c5638a4513ba26640b189548d870b4c16386c312ba28fc51289a7145628d4063895a8d870b4c15593d71586285c55889bd12e61b0c55e41b385a6035c16382ab03664f5c1998b3912c21dde4df89b9136e169422589870eed25862c98ac5143625d45598abf0d870184137803d20e1164e21c85a50896261c80186cd0d9e40042ee85930186117409d80611559164e4b7896d00c226ba22ec0c328090cce4b88ac113762abc5658abb02be10f417285a508961b0a0d9c0d703660ccc4e389e3134a24d44e6855905ca16940af861f136207c478543339672) (ReplayFast.packedGroup 6 0x1cce82e81048e5b0d1c86247298aa608b41158c4c8e4b14948ca4721804e0d1c1c391068e33375c2388dce8e2b496486e8e32831f120c0c7470d80661c32388c1cd164600ac7fd4531827a01aa1fdc3fb13ea1684298470d9dda3ee4a00417b84a205ea379c57706f51bbe0c2818b1ab11b8e74c822d1cbd15d669685751a6d1b6636c8d351c0e0f2470d46d98bca34c41e68e028caf062c97b46239b8e36dc1168d228bcb0f2c1e38d2a8b87170c54882b51591170e15e82b914bd17061989366846f09dc15b80c1046e419a2bac3df1a61156606981448a03498c7d8857489e313fc06385c0899f112c3c844a7894e133c21b843913b1133e25389d5087e2c62253c435087610f44f0445782b6057c59c893e850f0a942b1425d88f634fa0cdc25d0a0a242420684110812100c0cd831d1206366418f804b08ae083c8e780b100e204940908be7050e20bc3f687c1110e1ca4445888f0f1a058c06f83b51b7d0a1e4848411081a012c204831d120614146cc831b099e066c22b820f0a0a24244968d990822103402584f10812100c18d8287094e1c643928501045217946c145019a7e18940628710850f0c7c2a282870a0242f431287ca8a03129c18d86ef25ee2d74114855889e30b1c29f85412166160a22bc411081a24240258505125a10240cd831d1206366403785c3215e115c31186570a0214fc278849321e9195e025831f0de6129c36c84f30f6a1f1485e82290cad1406143854509e61b643da86e30e221d3413b850089e310342048411125a01bc857862308ae170c0258403058e0c7c232853f0a82160c59c85570a660bb418c86d903ce1ed43e284f10f591bce36c87b50dc61ee4388874d04da140601c91ea89e31b8c28084f08db30c6c34f86d9271e307a36cc03b007a1b622e1c06f00920c6c06990af0c46133e26785c30d3d188e0698049105e1fb43e086f30c4600dc39445c3899e170c0b18839064220ca2e1c7f706421fc2267c7cb06421f12253c31b2705066e484850508061024208840d125a066c2e18721094e221c3948865018a1c34394888b01f21cb442644a78e42170c0cd8505121224b420684110812100c18f831d04ba012c38684cf0e8a139425284a70aee1c942158733163e058c38a87fb0fe2257c3fe4745899e03e410482030e4a1ccc0b187e50e2a1f743fd80e1018a05cc692473381f21f3c3de87110f720314396c0e126c5133e18d869f248a133c388472586361fdc47e87ca8e43170c0cd825d0e33242420885050e3a103441784030636012c3da803d248a1bbc386c4031692099a377c71d0f6a00f441e831b01f220a4070938f1799170e0cd8505121224b420684110812100c18f854521ea0a4414384a5009603e42e1882f107a20e438e883310521ed419080e1280e2f222e1c04b06362d742e18f41099e1c8410987248b870c7c443895d0f81133e18d8f41007a1ef410987b883371414484892d081a104420484030a7e150487a819b099e129416990af0b0648c42ca84e2899f066c87a84cf27be160a267c31f063a15ec215812c833743d4252831f063a066c2c1842b05a604b222bc04b0eca221c39988a110721f2c37d803d1709115611482311bf9066e18e84650a8e4614289831b0af63a2c0cd845707320e6c25a84dd00e62f9c18c82d705ee170c22a4457894e012c3778493063e416c271820f2462480404990af01b2133c22b870d03661d9439988a1107210f42f3470d855e1c640ce87b10ea6202440c827520e91bbe18f87f70fc21eb433ed40716b9133e2678b6a8b87056c0af870c88af1fa4432886910fa21b443886ef00be1ae20cdc5130a8e0c6c230831d041a138c18c84b50b2a402416b82f504c20bdc268819b0736010403984558b861154470844d0f51115622b84552072112c3cd45c38e5a1d1433e88c10f2e23442e187328e8b222c3c6889b0b861ca233ec43507560c843c888e10f521d1406f8b430cf91e462d2903a8e5b22943968791115e170e06f8e570b86052a484c9050a0b0b342824905925a035a481c4a506ed23de42388350f0208d440346d1a6f2058c3bc88050fe608d6173929c81af035c9b985231b3208d436884030822103438d87130e1e0cfc393804b11f91b469b985231b32100c204840d12021ecc3e488f7018a14fc5a486d104ce1eec9b693630f6d240607e840d00961024201833f04b622143fa883711fb058c34f425b81fa1034025840908060cfc23383bf26e6096c2a28b4904ce23ec01e8bac91f7099c2f1938d274203149d2882684b703f4206804b0812119c20183bf0a4a14fc07c895d11f2355c9d08827049e4e3211ac0d726e6148c233823504b603f42018409081a14fc1df833f009623dc47c8b5d106e20b485e938f183e498461948f9807a501c44248f788ce0efc6cc87ab0f661f243df90bd036603140d786571b0a12943e146218182030c41b435781fa4eb49dc425b8822035c9b985230e361c3c12d820f008a0d5c5ae840d2711096e06b82351b32119c31091850e86144c293825b08961cd2310c0d7046a23dc29382610c422f9c0ee48f788ce4612310c2351b324dcc233852704c20d5c18c82c708121dfc1df81b30e61148e106819486af14fc11a425ba6e6104413192010e361d0c38982d705ea0bdc27181950b4a0ad438b870b096a)))) (q (q (q (ReplayFast.packedGroup 6 0x6cca038d57039e0cca44bc86f1e1620da447ca510a7e08d443e8a5110da221c0bf8505081a0e648bf8411081224b407b804b0db24e84442803d0e61221e0cd93f090fb2944434c40d067d1ef64568899119e0c0e190823a84eb12ac03481c0846b29449b984670a66118c11a88690acd08d6528886d0a0a119c299851308c6151c2ae823505ae0c4417a84d1012a09d45ba87990f4e1e4c3c0877d089612f4181877503d625fc5b58b33039a2da2181d373032909d69b98195268a056c23184d10a0a09d443d88bd108e1f6441281eb01020c0c78585ef27b10c0e0b38b2e84eb056c2d28e570da6187c2fb82750da2020425e830319ba33a4680882b0f76089c0c082210c5d1b4640387af0da207e40f8881f1b321f6a181c08127b109d643588350f8e204c0f58f0a846b21b42ae8a510a0a4dcc23385330a26151c13180d910fa0c0c0ad9345110e09d42d282eb1cae1b4c30f85f702a201cc18481e10f7a23dc169831903ce1b4411a886b1e161f1a368c80d1e161eba13ac51310f622f442387730fb20b7415682d304ea223c6cc8e8b100a209404a86d101020674667488f917a056c8dd88eb268e17bc0a88073010207844124887860621b4528937308ce14cc2a3888f10f622f43b982d30632455c10281ff237620e44028825012a0204443488f88ce14cc9b9826301b2144c250430394a221b4282937308ce14cc289854716ea1e643d387470f261e0416f844b05a6163c18c861f06061dd48ab820503fe082c8dd8779012a20e43be86dd00f2221e0ce8cf68607079c2d282df1e1605845a383030dba083c3cf487d90da1574098812890e30fac33885f290db29449b984670a66118c2b1886985da20a2250d34505d64d2224ec49d094223a2432cd771a92398c754482f905e2042426c7d311221ffc47e884090734f1c89184bd097623aa419d20f19e120be3d788070fb61b9c9ca88229053098c40cc41101ed202621d843d0edd0c1e2aa8557025d0a362d585a911cd08ee34f823b03160614769423b8fda307a026d2810476013427485770a160a3416483068d7328c44878039129911ae23581bd0f861f1c3e487bf0fb2016435c47fd85fa0bbc2b147eda71e49123cbc3b107660ea458744db83f2136a3a0c173097633a2243c2ed04c901362bb8489095a13a42858411009a495424346ef97362e940c38b9889af11243cb404d8aee13a42858411091212b4026856506be121e940823b059213a42bb850b051a0de403480d1047901363f684e90aee142c940828d0dde3a1c20184110e8208ec164849305e619cc18c85a3040e12d4243804d047a02fc06882651692048426b93890fee4f2c9b4871e89af1edc37087d30e1e09c426b47f7a7124e823f6c577091212b43add2e90aee12242748563250208ec285828d08521d6a377c57709d214fc28545e38bc61bbc9cb47e58ed64d843ac87510ebe12ec2418f8c8fc301d468b47cb828e0f749b480e50e3d1ef63b98751046a1d7a3cdc20909c51dc60198fea8ecb16943b0c4530b251d0627485770a164a04146823b0592122418384ad0ec20c743a0831105e60bfc0de806902511d8618e84890aee13a42b1875b854e1d060dc8378860f12242bb84e9041242cc18c85630b32138a11dc4e90aee142c940828d0912124c2798547202a12bc11d831d08061e6c3de87cb23560bfc3f0856506f20164208840d0a7e2f9c09180f90b4601ac26e80af063200d402082ab0eb604e444b88cd117623743a09071087211241d280c3060e40fa3adc7650ee21da43ad87610b4e10dc2b68449074a44823f0c79b0f960bfc2448577095e13a42859281051a0b0418c84dd0a7e4b3a3e5c4890aee13a43e547bd8f3612242bb84e90f7a1f2e2b1812725d11ef63cd823b091215dc25784e90a164a0414691ab24061ef485984978406125a3dec79b09d215dc2859015091208ec201831d09e6151c2b2812306f201643de88dd02721da23dec4e90aee142c11d853f06361f2c3de479ba50213a42bb850b051a405424484af04761f8418d831d091215dc27487e50fda158c3fb879b07311fde04a809104024f323f6c31d06f246ac2af809100ca04a23f2d2e9238646ac16082f3012a48f404847e18aee13a42859281051a1fb427485770a1610343f287e08fdb12242bb8523095d1fa685985628fcb104402547e184760c7480a84890aee12bc274850b25020a348418379245614c411e47dd87c6096442a47ad88fa2f82336cdf108e237e211dc23b25d24a042bb848909d2158c160850b051a1f0211dc66d091215dc25784e90a164a041468411081a100c29f87ad08d613042cc84dd068209940ca83191692012c165823b0f961f3442a8735111222fc3b3937f2746030c81147cb8f960f841f18f8f1ed91f2e99183df21521f1623e8e008cdb1ef433647c1847a049420880d08f7b0f7427483bf0aee142c206853f067e2d243d487b507ca1ee67cf84711ee91ed673f84731f0d1eb696984e28f5336fc2398e168f3713748594797874a4f923c6c2c1047919b6244857709d2142c94084f30a8e1044201878d059611ac45f866d0e6a030c3b3478da50213a42bb850b0f1a0a3411e478d817e12242bb84e90a1613cc2a3840308d619b645f88db0ff20af421b866c8ea700f43a6c625183e061c5f74745a3da) (ReplayFast.packedGroup 6 0x922199c5150a322182124c8ef0a362172112c2671be608943e588610a2a104442e42358442038c09d93450196119c231910501f603dc142848704ca159c16b8415112e08d441285150822208211acebf1e0a036423181cf039a3d0c0a88cfd09a217cc1c083950ce23cfc087811307ce015c1ae8d71181e1a5432942259be6096475f422191be038c09d80cb08ce0884111c0f7021e1e942058113082238bc45f81971076143c33e87cc8443099c42a851711b2104439a80dd0cd9085687b8ce282970a2491240e38196038c765813b042a052c07d8dff01ca09249b48735268a151c46f8e570d9e16f42078411067e222446c8f471e7a0d1429d421581c6032c0a580fb1bfe04ec42a87cb21f23d541f088971e8d052e06580e30276151c13380f7050a099418682d7090e03649a284a1029a04a443d85f1268218a442382ad0541038e09d80cb046a052c07183d3052e119c1df93450a8e099c33c886110aa02e43e58e570da617dc8d9821507c2225c79186d11dc9085679386d11ddd038e09d93450a8e032c11a814b052e091407d932301ca237c72b86d30bee093c720860501c6119c1df833305c6056c8d9821500463b6210ac053017a16cc4fe8fd103a60724366821a8297032c2338235077e151c09d82150296091407d8129044221cc07293228443084c99180dd01ca1cd441d80c9082238ba10ac0b5017202f46cf84a11c3a04a443d80f7042a0324423414b88c6119c2b180cb0f3a052c74982211f2e15dc23d8f98844311dc749414b819608d423184670ace107c414841502764d1402b886d10fa04a40a586010c1e186c10c821d043e0ab416e822116c208946a7928704463ad4447850f033a3ecc4348e88844b2d8416e82ad043e118c2338563268a151c09e80d310e215dc75a8225111e06747d98e89112f103c19f488f80ae056c928888f034121c663b8057268a056c0e08eab036206844029401038e12844bf90b884434d1423184670ace105402b814b0c36087416e8219055a087c3078221045208ac23b8871027a33540ad8b83194a06b48889251111f071c864902090e336bc0268da8829719942db83bb005e00ac0198871029521f606582351c8211ec77f804d08ee3be2436c12910da21f46a7813d18ee007473c487d804239e2436c01b0046007c813482988ce0efc3dc481988fa3dd23cec46308ce10a42b3441f81964cba11ac13b0196107c40c823501f6218442a88490f3a4d2c6f74235819608d41334819819620641e9c3d301f5206620f813b0196151c13388550cf21e7620587ca8da3014c97546cd8442089c277467984ce1284430441f8276032c12282e301f619e446f80e51bbe091c20f9345029a17c42f986bf0b7a1b3427986d10a0614e447746d188ce118c2a3856111e204940cc87728d9b4c946e4441f88ce118c2b1887b0426107c42346798a8e1284127836f9c8211f476c413b8196151c3cc87a702761e541b782670f0a0b9428d8c870d9e177433c86cd0da21c2c9b48271280a041c6ef8dc9017e061411487750f020a243c646d18276102c3ca46cd8f32099c3c2851b0d9a37fa33cc7990f4e032c1b782670f0a146c09d879508ce118c2b186790d9b4da4205870a8cf32dd413387851bfe084c3c0841f8a120904066812886df04ec3ca8235881603da09dc7a70f32032c2338463078a0efc11a813b0ace1e741da836f04ce0f4e85f848686df1e6407d87850a363d54199ceef049e387211ac7a70f32032c23384630a8e158c3d1823526e6121c07d878505ca146c64386cd0d9e1afc2ee833309e613fc91287808667121c3c287a3078a119c19985110582066411e8747017e0324a02870a846b1e8c1e2879908ce142c3d084f50a2a08d4199933f01f50cce7b08eff04ce38a41278784846b03dc385826726d238a209dc467078a0efc3cc87a70b4a112c06585470aba2dd416f82350f42145458b86cd0d9e1b4c800866b0b7a17749a18781027603dc385826726d2468413f8e1d0796041209dc2cd078a38bc14580bf019208fc3a384f30aee057415884390d1204ec1e9805906de0dfc3c742358f4e1e6406583330a3608d43c243338a0a1e042ae8b7501960ccc07d8785042637fc9b484110e150cce06582359032099a065c4670a8e144c2998a5126e621b428280cb0f321e9c3c0844b046a0efc3ca83330aba2dd416f858f0d9e1774208853f125a03dc38590bd1aae48049318185032a1dd2199c7a70896119c23185470ace1e74176842d076a098c20f80d923b219e211ac40914a1032e528937308ce14cc06582f51051032e528937308ce14cc065830d1051032e9a2823510da29449b984670a66144c2a3888706661b442ae82ed04c60c6409580d901ee079c43e84a111ca20943ec82e722ae082c0a688eb011e1c142f885f5074201d41d986770b7e0d5404d842100b210b406588ce8da30ccc528886d046a221c9a2846708c61b442b347bd887210d43ae46d1881a0cfc282937308ce14cc2318411081214fc496839901ee066c1df858706be480424984b1032a06f43ec87bf0f921f0c02c85a5135d0cce11a8a5108ce14cc9b9888f01b2098c17682d710da221c528846308ce159c206833f02fe4d140ad85050a26151c1cc917f06be1044204853f125a012c3de85a51cae187c36881eb112e)) (q (ReplayFast.packedGroup 6 0x88446d853508ce068c41d456d84ce215443982131076088609481c988ce0b2c11e9053047d05463cc80e310e60b740658467061e0c5c189937311b2054439a81c910760a04144885526d214bc3e682b904420ac415787670ff206f4031804527450ae60f581f910364f0446b42218b524e7c31941c982a21cd49b988d90b520c5c187879901c621cc16e80cb055a072413382830a2616543e681df103607ac821848109c6235a0e4c21f02a21cd49b988d901c621cc065846710aa4da4109812f0aaa236c0d1c50d233505469b988d901c621cc0658467050a0a2c42a852f1076084c097855511b6143427b8dfd02773b2412c8f6081c7032c2ab88db01c604ec0d193690e6a07249b9828b02a1072607180cb0aae236c09d81a326d21cd42799225107613dc20888d882770884071879901960bcc2af88d3088e155c46d84310a8e072446c937304c621549b482e30e6a15b441d82b904da04ea2b6c2c1268204aa0e4c22101c61e6406582f30abe234c223855711b610c42a3856d10aa4da417182730e6a17e409d82ab05720afc41d93410ecd04ee2d3815b0ae21af436385ef0c76053c0f38073039204ea2fcc5a702b60a2c147883b0f9a0ae42b886bd0d8e17bc31d814f03d607c4039881b23f61fe22b6c55711b6169c179815b04ce480413182830a26165480581df04d60a143e6883b10361cd415c82e703d641048d0422181c6032c179855f11a6155c46d843108ce151c30282210ada23642c888552402098c141900b04d61f3441d850d05724a8472945918c0a119c122824f04b214bc787456da6e6098c1f3d36907a7104439a42218c0a038c065855711b6119c0d1885526d2093c12c87351e1e104429741a384ce4804292900b02a3236427b883a81c7038c6da84731bd1038e3cc80cb0abe234c2ab88db02a2038c42a84f305c6111c2188547029a17c435f907b0ad9038e065879902a221540718db708f637f20a8c55f11a6155c46d843105e6056c233854704ce480413185250b2a402c0ef826b11b220ec286881b09ee0ae417382211bb9038e17182450abe234c2ab88db08620bcc0ad854701c61c641238151034620ec9d782b90b2a13f4110c5a70ae2388c36381cf0c76206c0f381de8347119c912824126e60a2c14480bf0a5e236439a87cd1b92061c3a24151888e236c218829709e605442fc814d043617c430b86bf0cee182c2b88421057a068a0a8c4f311b6169c0ad8467043e0ae4286857126e61af436385ef0c7605440f381c700e604ee18c92ab1035038e233855f0786155c46d829704a236cc6ea80bd01c637741158fd31076186c912866526e63f0c27a88d881c7119c2af83c31baa36cc2ab829701c6087c28884090a19038e10d861b0cca3f0c23b83c5009a3762065c0cb01c608841e9813b04ce215412982510e3104ee1f3813b07a6237c17593450196119c231854701b2441407d80f710360a14243856310e606740a687f90bee366436988d7097216421f3c13b07a6237c17580e304424d14065846708c6151c302825110aa099c06c80f7050a121c2b1887307ce19c441d43e7850a0994186848710e6099c06c93ff268208f42848767017e22fc21c935c87a7038c09d80cb0a8e0f4c1f3826701ee0a14243826505ae0c3420880f701b24d143348129268219f4338c2ad0ce119d64128515104119c60a690c7054519a643d851510ed15d6970862e87cf038c1e9813b01f60ccc12488690a0e43e41f3450787be0f8c6f243e79bce10443e543d38442038c09d934501960f4c1338333049215d4338851b0a0e087c1f384f30d9a1574281885910a60ed421686750cd20f4406284110e3d19d62a386748d9b099c19982490ce2146c283821f07ce119c33cc4090a21141e28d833304924dcc2338463104e4894282850705821f042b0467184ce0ccc124937308ce218412882530ce2211c9128507077e21a49ac46719b66087c114892d27d115d607180cb07a6099c19982490442119c23185630a0a15d4430887b0426211a2bac0e301960f4c13383330492118c23388690ac6141409d851b07ce140c1df885304ce209c208892d0f961c7c062857487cf099c23384110f9624b420483bf0db2214a1e9c0e30196119c231910501f603dc142848704ca158c186831107ce15dc0df841107a6107c28a887b033a209220fc877033a20821f3c0cb01f603dc142826506220b5c243910501b2038c09d934502b610449ff867d07ce064c33885a50a2a21dc410841f0fa919c60ad887b104a23bc3ec85a9083f07ac88a8f0a87cf038c06580f7082203ec9ff867d112e08845b1841f044a0f7c11ac235045208ac6c84235a5263502112c55b0dc608a42ad422181c604ec9a2815b0196151c110822507be08d488280fb01ee0a142438265062210441f393ff0ce243e472f8f530cf22d8c6b982310cfb211c28a88428cf33b0c72f8193182219e40c287d88cf3145443b88210faa210c0e781c712fd19c60718221044a08d41ef841f1e0d12863ec85150fa9107e23387a501ed0f9e06580e30442089411a80f701f60a142438265061a0c44208846308ce158c1ef8577037e0f4c1f38e4508ee3c221f3c3e721f23d421f3c1af21f2397a1e9c8050a2a200211ac3df07ca43e46fb42258442038c09d80cb046a099c112833310d2) (ReplayFast.packedGroup 6 0x22ee2428ef683f708140ca418f83f605cc137803b031d22be12691d6914b120477b8ea3030a41ba450c8d90f9a235c37e82dd090200d4837489b819643e417f82650a8e0c5415582a5032a060442a887311b21f3413982d90b520ae444b825904a60a845b290c2912f0dbc29dc24f1cd2061c7ac418181b21b34362932f2036223c127885d10921edc2d4827d053a061c0c0853b168a4102447cf4707c23d52362c0d90fba0f943638e7f1f0e061c3db4199833210fc362487d83fe077a438ccbf197a073c66346dd90e21df403c86dc90e3020403b86e690db37446dd81871c1921a63df85c10f8d0d5e1ab870e90534dcc29147e5866201e45d147cb9a363cb40e6880a8f831e143be93cb02e61af6720818b1ded0d2e01d85ba83a31f943a540e384020772065c0e30196119c0e880fb06961af419f84110f4a14bc3668719078e1f741f287b4878f119c3d286cd0d8e212c2058411078e382c70183451c2d0f1e429846707be0ed47008859078e15542858e0e8e33119c208852f0f4a0cfc366871926451e761a387be8e33102c23387a5005e1c647448f891eda3c8c7a380bb0006008c1278f851096214c02b8321076a003494c471988ce1e941f087b88da3143c08c8e2e8d9b4d643668ee507c23bba366c3e307ca3b7a363c25104b24eca35ec40f0695185e9ac93b5264517e627a86a88bb337f41288e288a6f077c0f0820101210d2e07181d1048e03ec233834b26e614dc29f8e4b081a0efc91692cd0db2065c16e87c88a6f4dcc12380fb08ce103447f833f26b24b340cb82dd0a6e1efc7a08bc68a6f065c16e87b70e1e1efc86f825126ca0d1c704434b81c6074412380fb08ce14bc1a58537032e1edc3ba87d50e1e0b8c28c82731bfe37242fc85d90d4e041429c80bf045213cc12087b28bf3113488a453783a2038c12380fb0e32119c0e8852f01f6038c12385f91c420d2c23985368bf300d41a5846703a214bc071824701f6032c30b932706a24ecc12887850e3e21743db844d04fe4f4402190790bf1185e0e8834b0a6e038c12380fb0196119c19f804b008e082c0ca82890c2e37cc6fc83df1bee436c2aa850d08de37f230bc2510f0a1c7c42e884b104e08a4115868b08fe216c27184c30982202c04a88510102487a29bc03508ce14bc071824701f6032c6e48db71b8209443c2871f10ba1edc226827f27a214dc2ec8dc70bde17e41058043032a0cfc14490a90a1a36fc2aa90da8bf31e1437591a510160bf488581ff012207721a5c46703a214bc071824701f6032c0bf82dd008a012c1a585f91b9236dc6da8dc104a22174240885b041e138c26084c3101602540e68cba8bf305fc07d824705ba012c233852f030e38841a893271c1a0f7c70b434b83a203ec0718351264e4d6216ed3a10bf20d2a123c7cb26d21c2a0e8c0e301960be4123831704d64dcc1418281050a03dc13385130b2a077c30b93270096138c0e882dc8c2f119c27182dd03a2012c20380d30a1e0f4c2b886170ce3355c0d981cf079e061c85e46178f2a037c39843d388ce143c36c883711922314311848125ed07461e984e703a24e842fcc1852739074658f828d0ae207ac2fc860503a2185c06f87a10f021e7c2408ec5044e410a30bc28d0e361cf439d84811f7a3b1435982270c7517e60e784ec8ae31df406f871687a70d2c2b680df0f421df41e9879e8adb1cf439d871707a712047268e9f039e38e21a5d3a11b6606246e042dd8eea1c3c3d780df05ba36d46e281cf1b650b7638787b30faa119c16e930d080e034c28787c908aa13ec69a42dd9bf208a43a2424781960be4233826304ca03dc292810f081e1e942058113067e38bc111c1970a1e08843ea87b30f921efc5ae90bd09f64bdca04834b1b110886233850f044242f434f88848443178c233850f044220b432b8b5c8443119c287937f047608a441b8843079a0f242428f9c842f06cc44288370f921a7c927937e81c7119c11180e2834718140cb87cd02a313b45ea81891c9904ee09d81890316333209dccdb030a339a075c0eb0276085c671413b839a074c76340eb81d61812071c7990196119c0a8813b0b2e098c42a852f0346038a075c0eb19e1085e0e78d0081c70544065813b0b2e098c42a85950f32038c43982dd042e378c6db8dcd1bf6073c40d81df25ea07fc10082030ff21f3437e88d7035e06ac13781871ffd085e233813b02a2032c2cb82630a5e038c4398855042620ec28288db0f32151c10b82470c09085e071887308ce04ec0a880cb0b2e098c2978855042620ec28288db08c6159443482170b2a1e642a38221048f091c094815b059608f411f8319019a13cc0f388bf086e43fa110c4151ba2376c87c84291baa374c1dd8057070e434a09dc15101c621cc3cc815b0196151c133885502762364097855511b608841e98213107614d409482cb268208f411f8735027a03342798271117e013499184370382094487f87f9035236ca29ac60504a237ba1e9c0e302762364065812f0aaa088443988db056621a43cc83d31be50f9e0ca87cc87a7105416e8547054210a43158df50bee19fc0a4422184ce0f9a0d1c0dd07a504ee0a880e30196068c09d8555025d04ee29a826710aa21cc23388db044220ec286821309ee04ea110c5350441068e29a815101c6032c09785550ada))) (q (q (ReplayFast.packedGroup 6 0x45442b985e3006a011404493ef015a036402c849b0202176c80093870eda1dac3b784f713d9126e39d871309361cfa2b6c3130b0e033c18b81bf0096139436589210ada4e245ae49218112473a365d37304d61f543d9874b0fae4c348a886ca92130d2c140937308ce24822fcc4390bf11aa69b9826b0ec6232c464843f09ee1aa22b9d31b26be1cc22b6c06b0fbe1d543d98841108a1ba402d849b0ebd14561a58281019e154c1898317037e4dcc18780cb08ce151c87c92550a2a29442ca825f1212480c40481df09c2143414685730ada20ec3ef88350eaa21044228449074e126c9f2456d90ca188c24e91510ada229c050804b06f6101c85e889e914f2d7407f85e28ae7119c286857306f6028446e92f716ba229c0c587aa91bb20d440387b3108212ec27348a790ca058c95f457388ce143446e886525ee127445488a709021f0a28ac0cb06960c5c187846304ce054c0ee8515246e168a28ac0cb26e60d2c140855306260c5c2338463228e13442c384e10a1e20e4203895f0096139c28a434b8aa60c4c18b81bf0ae649541a58965080e012c058837700e1259607c830f019605641a580870ae6154c9b9829508ce14bc18b846301a2090428586c9049213442708949907225221a5c0cb061e15cc1a080f902b2119c9b9852f0aa60c5c022809303be0d4c1898317037e4954035837b0db60d040658463121a13948c986c9069515ce07c830f01960564039855306260c5c0df8547011201ac022896521ae03442c3840706fe13942b949658aa603e418780cb02b202240228313062e06fc035807326e60a54233852f0a8e09044b291470a16168c20384c106fe15ce46686db069615cc3e149658aa64dcc07c830f01960564044804506260c5c0df806b011a119c29786c904920dfc36d8c8318ca31645ca80ff26a9154e0658289019e154c4b2828301f20c3c0ac80a1032d25b622a8d2892cf188c4b38e310fba397a4b3c623044a259c3ee8d3892d720ec41389698d8e1b324b3c6e30c4608b43ee8e3e92cb119c9b982830a5e0a2418b830f08c602c40568043010e022427284cd0b46258e23184cd067e119c29782491072251a2a9c289019e0a0c23393730a5e0c4c18b81bf019601ac1bf86db0aa60924650847718ed154e23385470d92237428687290aa642646334961a71216ea474c8e90e5d257e8668ea68313139c2518e3d03123a7a4adc31503bd25662338463095645124abc46708c645ec102856305a20c62372c30d25051b6e36d86e50fdd255623192dc92a7119c23181230242159a4a8c8b7090222d24a7c08d03c1253644c88910972203a4a5c8050ffe12e43ed49499d6211f47bf433385ee440a124c333049223624a3cf5f1d623e446d689458452175a28ac4670a561f643ea87cd261a14547d4494189ce25024a1c0f908ce14ac3ea870f261a0ccc9b68e2092834c4474f493f861e24ee188819486670ccc46f851710a921f617d887c926f24dc4738483112524de2408485112124d6233852b0fb21f5437087cd0e1e4c343df8515007230f23a2c27f0e8924c69c484a3125e0e1c5f88c27030e2f6a497cc2d27262fca251cbe509462fe2488c03d122123a639a872711d21c4a495c8b70e5e22d43e3827d09021d1248bc6e10f86245c3e84929832e00d402089250e5e1ce48e8872a924b1b0445b89251151249e06c8b5316d6249c454868b0e55249e493872f23a21ce2493c68b116e24968e888e28e071d3c3ef80c10e25116e231836109621c0c24e86e508b61d7c37046e58db61b943a7449988c60d84381845b0931248e37087bf0f661c3c01c8b5c92431434404c5551011247e23e869e9013155c09646db8db6016c40446db8db6017c3ae491da60a06b40d78c54922f05848e848d18dee058446846f58fa61edc3dd87b30b5647e2181c6f50de20c0c37c42339146222418188be845f1ebc37087d30f9a1edc3dd87bf0f661f0c3e487d105c205842d58441046609b411748ff868e061477048f188ce118c47f48ab9f160d1c61b48098dca1bd21a5c17f00921d7c24e8a7906961bd224ec49d11e11d7e6408c73030a2e4a372d25b00c21b9237fc1c1122e22e22b9c74b0fae1eac92d82bf0ae5116e23184ad03821bfc3a7875f036e127402f845a8dff118c25681c124b61bfc40188b9036e127422d46ff88c612b40e086ff00e607848b287f300f21f6a381c463095a01b40e086f5114e2274455875d2382126c92d81b708b7116c1c38c9e8dff070492d8809057e24742b9c1f3093a15ca24cc1c10dfe1b9c38186ed0db61b940ce8499191524763ff874f24b6450248dc20b191d24663a79361036d245e46d880311d2225248ac46727f9244e23384630fd621fc3ac916511292446242869f121f30dc0d78c06921b1f343d587c711d21efa485c7c90fae1d2c27887b292130bfc18b825f03be024c901410d821a03e414080d28077222401d87cc91ff048c090856491fb0a3c47bc047032d23c63ff8499100523ae37e86e50dee1bc4474c331036d2396070861691c344f429e48a581f21b143ea87b70e1e146407093228d8b1b3416e86c50a762174452885a919b03e437e86eb0dc21b5c07082dc90cf213c4538867119a20c2364c6c927bd237642288310fbe45943aa48d190a222d44358835119b16ac460c2d922cd) (ReplayFast.packedGroup 6 0x774341897910861ecc4208807106e12040d98d5712f707346898d0692f325dc3e488c9102e231424092f71c724a547264977a17a06cc6ab92f7195a061c446c1cd0f5d1a0e065815301b20c4c18b81bd00b200ec20381010926366425488f1094e090c01a86830fcb1c6c398870709e21cfa341d37304d6041c2ed86bf20021a0c3aa93eb106d1a0e2f3876d0d061dba1a5c70f0f66179c3a5403ba1f204049b98313062e00ec07c8281082617041a581bd281a0f6a1a5d373020200ec07c82810b82032c18b862d02a6473c18781dd122a0364025833f0696138c4bb905b0a3e1c3c3e687bf0f8e1ebc37080390fc9147e2e080cb0a3e4e244bc888d11e2033c5ae8843090a20b2446c33f08ce118c2a384a50aaa1fb4444889310fe22344418459889216a422c4979867e309c5ad85d692ef032c1cd84c1092212948a3434b862e473c18781dd26e6012c249826b0d924e249e49399020e177c34c8977096a21341a584d492ef0e7c2d18839094500ee9b9862d00960cfc87c8101062e25dc209803b0502099c2ca84e30b820f6ca0680b10d924e241a588a597c211ec61d46c980961c3c3d987bf261a1b8401c8b5a8b83119c4f9403b819625dc90193730c5a012c87c810109260c5c23385470a5e0a542e0824109e615dc47886c900760ae40588059114a1d2c09c87d6914b4dcc13585e305ba4f2c92080ff04a61cf4383900f0e7d1b26080862d26e60a542e082410aee032c4bb9203061e119c29785a3096a01cc02590f909260c4c18b846311491706065897724060c3c23393730a5e168c25a862d052a104c039804b21f204042498313062e118c2a38239019a1b242e088a5a7de130446684af037a01648ff88d70bf21f4a2e0c4670a5e012c19f82b909ae1c3c3e687bf0f8e4db42e044d785ba4f2c9208253049e3bdc2378efe8573217442588550eae214442f85a909ad00ee187846726e614bc2d184b500e6012c19f8317012623348d388a50f2e1f3415c834d11ae00ec89b49778c5a040418780cb228e254c2bb815926e6119c2958267052a0904124804b067e25dc044897912864e241a58c3c92ef4dcc233852b04ce0a541208249062e0c3c4bb808703be44344bccd99094a14c436d8c65193a31dc6498ca51faa320a4bbd37300960cfc18b905b09c6250c41c89408c5b43e4080937301960a0c144862d228e254c1248577019e0f6c4bac0f908ce14bc4b989750e7a1c6c398871f09f615cc7fc497592ea2174413885309f603146d7497581c2377c47a93af0c421d524b9c0f911b2215445f883b09f64c6c7fc462d850603e423393730a5e0a2487c8101061e032c2d19203214a18b4203804d01a619744b888d910aa22fc41d84fb018a3fe24b8c8e510ba209c42984fb018a364469a83e51b5d25961ca92548cbb03e4233852f0e6a1cf438d87310e3e1b3427d85191f263e8c1f085d88c5b032c187846726e60a0c29785a301f2480c8528073096a0a241358313032e23f48a18089010e0c1432e87350e7a1c9c389871b0e5e1c7c38b85a90a320cc41c782b505c207a45bd862c8cbb0c4c9b980cb061e119c141852f0b4623f407c9203032e450c18280870112429403984b5051243e4135854702be2594366897110ba212c3f1880b104e21442d48331071e0ad40f4865d0c76072c99785071e3d25c6065830f0b46480c85286cd126a1b1c07090d712df38449d785d692cb057c01a828905064dcc13588d910aa20ec3fc881b0b520ad417081e9061623042f0887302120484060876682030c5c272810092bf217442c884f0b524744428493586821b3436380e11c2237246ff894511e92486490873526aa1b32490c34102be248446c88d311662424451492182be1b349e188e510ba216442789098b52474213cc0f9121104060808313019609e42c388f084f30404065827912a6119c9b982890a1e0a0c07c83130196480c86b8407028a1dae8a1819684f313cc0808313062e06fc9b9830f0196119c13c82810a5e03e487c89530242168c90190a50ed6242638787b70f9a4db430b476b861e119c9b9852f0b460a3413593c90bf2236439a885510e61fe41a6853d02be0abc16c90408bf303e49018073214a12d4233852f0ada4fbc02286c5119915b603990a5096a119c2978463099a021c02288a511990d3646c848111ad09e69b984f306260c5c0df84670a1e15b4203804b0bf224dc9e4937304d61dac13c853d11ae224445a873b0d5e00f41d2864906991dae1a088d911261cf4984803d184d09e63b58883106a1fcc9df816304f11dae135853d0d5e1a643248317061e0e9c8fb88e1096a077c407881b0e2e00f41a645f9a6e609ac3e387ab0faa1f4c98683a703ea238418b830f096a12ec0ef87ae8adb119c9b9850f02020c4c18b81bf0196435c8cf8407028a012c4908059109a154c38787ab0f664c343df86e103ea00e49e792450452304a2a9c04b27120d2c28ac7ad183d0d2e988938f261d04061898317037e4dcc06584670aa60d2c14085150202451c2c3850f080e012c49084e500d624d49c4837f0db62e242398b90820314541a582810aa60c5c06585471212040426084e0820315b420383130b0e033c18b81bf26e609ac08087df10861d543d98845106e210415d84810bf104069b983130b0e0c5c0df826b10ca)) (q (ReplayFast.packedGroup 6 0xd0487c845b05722364421885d10ee1b3410986c7111e4eba22dc0ef0196055c233803b02a6098c29785a3061208944788463099a021c22d840b01aa0654919445b81de032c0ab84670076054c131852f0b46118c266808706120c6425a8073068243e40ca889b0ada22821d3c4670a5e0e9a15cc0cb007603bc0ab846702a6098c29785a306120ae427243a7874e197215cc0cb007603bc0ab846702a6098c29785a3044a23c418490b306320b548d38093068243e42a384930372148c44d915d179e0ae406793550096101c1d3c97112e50ae61a084670a5e2f3c207840b02320ae436c85d9106e13dc465430988c6076424f422588c6202416983190b0e076478b40ef868243e401d80cb08ce151c18482ff24060894208840f0816044c08780ef032e38bc490850f024223c411082d30f6e1f543d987c90f760c642d48b3903ce2302112c0cb0612480c17f803b01f209942ca8225074e116c27184df23e212661ec804c88b74fe427141d583aa074c30243a7844a0c2401d80cb05fe480c07c82650b2a078492a834108c6151c1d393f9047e4894120901105960b3491684af080e0ddc81b8499085f4b3405843a781960c2490180f900760bfc1328525051a08942ca81e10a2649541a084670a8e13cc1d38413009a142c40494030aae0b4c11e80bf20961bcc0e08929124e0d4c01a8041124a1cf438784810e750e9e17f82650a4a101c28483d9039247c48e292cd032a02bc914837908b50896184803b01960bfc90180f904ca16540f0852501b249541a08467044a13cc28785c107b214342bc840706ee2024857831924624b340cb83a70a3e10bc11488dc885f065c67f842f26f61f1a28fc19726224abc73843a7832e178c38787d5261a1a2a112c3090076032c17f920301f209942ca81e10a4a144c06c9255068243e428f840701a624ac1d382251162205c4628cff097625fc115822d1a9508960f08225116e1cbc40984fb018a25fc6b581d3196d089667f8225046a26244bf83cb0456352a4c4c38d070e32b466b43a7851a20ec421871b106e20d4420827f02be11241d385cd0eaa048c41f8963885a3c824a3c40703c225e4338492ba7c60d4c0228657841e138a28fc0cb0612480c07c803b05fe099429285950a26036492a83410a8e195c05f940d019e0de409188f1027e0c642c3892b1d7636648ab80450a3e1f543e385a9122d24ae23184b1259a081c10286c9126224aa3c8c7b322a2219232bd0f901960c2490180f900760bfc132852507b6104a184c34121f200ec065846908ce254c32b853314a214fc1848411081a102496680d1032e090410b879101ae451a3c8c19701a207841a0883903a218842f18d5b111a32d2310c5730c421c6a32bc6570196254c87c803b08ce118c346892102b23a0c16b830d06220bec2b18791128e258c284823e92c7101c204846309a2032c4a990f9019e258c27085c107b5251e23380d1047a251c20689878a1e25d24a3c0d108c613441a08947130b138c41c4791881e102c38c8889117e1d9c46f88b31036057421c83a5089e12f43c849218682119c07c915b0822102c089810f032e38bc28782210f9a1ecc3df87c70e961f2419880c7046a160232bc0cb12a643e401d846708c6144c32b81270ac61a3419985130682118c07c824902b21414204892d06220bec4b584d10ae6138c41c8d5b1a661f746cd43338a26104419982488caf144c09693fb090e03e42088248807700ec20790f90076195c08e9373067e0a2c205811b0441195e01d828f0f9a0a143db93730faa146408a87188c5b4e2437093ab0e1d03062f184590e4e20b4060875888b300f434f86570e350f4e7a092410f7d05ae38787b30f9214043eb41018c0a355c43787f5033a205a01dc101007605ac203804c82d700ec203816b050203e423393730a5e090401d862d21f20c3c065854701a2254c091813d0b46480c4b290a504f3119c297827901f2480c1a98379008a021c9f7892082d700ec31690f926e60c5c18780cb052a101c06983d302d61f7c41b897d03660484415819d100e077c0ee917102a6099a0b5c101130a4a14316803b01964dcc1e9840701a643e42318547130e254c091816b00de12c48f384590e62232444f88b1118625760af890888b32ce44ae87d50f9a1f443e184590f8d05ae20380d300ca01145ae90ed0df205ac85e46f98e621f2401b86f8930f2614080862d0076032c1e990f900d601c44c3924b01120d041a94987880e15cc069849326e609ac18b830f03ba02bc4bc8035094a25dc2e188cb0fca1d8c21f8136930b0404316803b01964dcc14a83d3080e034c87c8313062e119c231814512fa15cc4c0837909662024295826702a602b436d89838e5231424c0d0f9080e15cc2ad842913021f343e483b50fa12606203857312ba1cc43fa87631186058c219931701b2179a4bec0d310861c6c3d987df106e1d54a0382bb0d351a0e31085e287a70c4c18b81bd0076032c9b9862d052a101c06990f904d60c3c2a3868304ce144c528859503be19c44be87310f9223241e988f111961d8c27b900e87a7034c4048d9900c6011445383d292ff36ac7ae82291d5d25f60d98d5712ba1c3c3ea87af018a13ec0e78daa8ce3101c3d988070ce220da341c03b01964dcc316840701a643e418b830f02a6) (q (ReplayFast.packedGroup 6 0x1f349d184850a763bda0dbc03b08ce29442cb82630a5d068e2058467082238bc287803b01961a340c086cd0e3208b41e383328303119c28788d910aa1d9c45f883b018e04e627d8ff881af03bc87c803b0196119c2318953024223c40cc82ff0632079c06b8411081e102c9a0833f0a1e161c249818104c605649f7852f00e602342d1845b096a259426081390962065c1bc811900b204040d1822d0e32215444488bf11ae2ce423f81b6845b25ac4b382590fba156c118940910a5068e233841101960bfc01d82630a5e103c205833f0db222fc1e387188303054c087839b250a051206bc0cb12a60bfc01d81990632079c090812301de43e42a380d7081a101c2b692030302036407c832f06a2174c13281970a2616544a7839d06aa15d41f582a1055e067416d822d0546068c471862b0882196a150c87310de0a8443a422d855e0b6c11643eb9036207440b82a1888210b41f584210cee19ba116c27f0b52057c0f3830b0c6218ec2f086290d6604141508539017e13cc11691f10ce115d639e87170e461c3c3bf85a905b60abc13e8b6b0ae915b606b8407081a032c4a982ff0076066418c81e70242048c07790f908ce151c0a98089011a098c29785a3214a130422d828d03a216442b687348b2309fc2c888e50ff221cc40d82af05b206742ba459190aa1f8c424880b10b621643758853055e0b6c220842d0766433a2b6c4670a5e1c7c3bf85910c2d0e8e39a871f05ab1a2c36641d182c2074206bc0cb12a60bfc01d8199063223c4090812301de0cfc0c081530112098c02382b90826141406b42b985fe119c72585a309820ae206bc4690826034c0a2914301ae032c17f803b06320ae60cb813883a3057c36b41b78b56135488f86990dd247e437641818076032c1cf920316b21a3407c41398112023410840ef8076032c2a3834124aa03bc039815702a6098c0c08411081a102415c81390632079c18482250b4614fc966922d0482065c0db812111e205140cd80590146213446888cd20da24c40b085bf0de906de0c084110076102406580ef02ae0ae409c83190612168c29f922d04821034966822524aa118c40490d9036e0de425941398572060420684090822032c07781570076054c13192550682118c18a81991012034409c91c505aa0ddc0e084a700da450c0438193074613340e886210bc61c3c9b6834a87470c5401d80ef030204e492a80cb02ae0ae40cc880909ca0b56206841108c606e41bc84ad1052012c05893c1012504e60c084090822032c0cc80d105722024152813905aa0134120419985a623c209cd255030210342048377054a0aac15c84110682151c40480d100e20b5437f88e91232090427981390332030c93342b98302032c07781570076054c131846712a614cc8a382b90af2151215cc03b06320ae42bb8544857308942828409081a104496681b6844b081c0fe8092836f065c068834121b2243447486831231060606580ef02ae00ec0a9826324aa43e42a38181044a0e8c4a9849f063243648a385770de606dc46c876711be22cc3fc82b91145127e23384630af20a1a1d1c467019603bc0ab803b02a6098c29785a3061206540c08467019603bc0ab803b02a6098c29785a306120c642bc850b080e102c1a0804b11360b7443487cc844b060423380cb01de055c01d815304c614bc11285a306120c6416882c90a19089623380cb01de055c01d815304c614bc2318249092e132497a89488303119c06580ef02ae00ec0a982630a5e0d0487c8463044a09240c0895720220e8c24b84c925ea20e47c88fa11c49125e23384631b3208243f443a388ce14bc12488550f9a20ec44b93ae8303032c07781570076054c13182250492254c2a3818111b221543b388df11661fe42d4827302ba0b9422782bb0b1e1b5431d81e703ea0e8c3bb88d68303089406580ef02ae00ec23181810746127c24b84b0893f08940c080ef0076032c0ab83a312a6495486c83788747119c23190b3063215ec2b14181819608944a9846701de055c01d815304c614bc92a834121f2151c0db837b21b2492c03590b30632064c04382ab0302127a0dbc34108ce14bc366824900e215b432e86db010e06dc400876d00c222a20dbc07106821b3432e85a904e606dc3f9874f0fb61fbc402844f02ba0b8425e83a3087a40ea0dbc341036e22749b0840f11ca1c1a44ec15d0576018444e8811115a113c17084bd03d213ba2b6c85d10a221843ab87e3109e0ae62d4844f0746407a112c467019603bc0ab803b02a6098c2979255068243e423185470b460894478830906320ae4164856d099a12bc043806b06f6141e36d85d90d9a141c345c6c70cbb31941278c928bb31d9c46d87f922ca228a2b6c2b9048202fc06580ef02ae00ec233815304c614bc2d1830906320b2415590b3044a23c41a090f9234e116c2d4856d10aa1d9c46d887310361fe4139815d087e0b640f485ec8adb43e41a080cb01de054c0ab803b04c6119c29785a3061242cc15c83190592469c44d849e8a3f093c44745078eae217c3f1916506ee213a24fc4670a5e0d0424f884910161f8c0ce8def0a0e379a24fc34108ce14bc366845b0a32176423d8dc888b7119c29788d910ba208443b88010d9a067436385911bdd0ae601d80ef0196055c233815304c614bc2d183092166) (ReplayFast.packedGroup 6 0x33c36485e307fe0cca1d3c40100750e8e069819902890dee28480d086070704389870f0e560c0c36b434b91e20342199c5730c421d52181c05f06d21d7a15cc9170f8d0a8617d81de84f300ec200803b01e6099c294895305ee098c1428281019e0a0c8d7852704eb119c1ff83f307de143c12dc22101ae1eca11ac2351e8a41cc72d423384821cd439e871b0e4e1cfc39784f7066208d47a241b791c6232421688d908820ed40db422f84fe1ccc8d041b787d20f44335866e83474e9c9c64181a59a065a077c035007a00e43d986e90416064a06bc19704822d741e9823501ae221422c87c881af42f4a0392f706921efa065ce6908fa3cf2063c851101612f4430403b819603bc06380d712a623c413a82ff092206040a9803b0732168c19f840d036d00ee06580d712a60bfc01d818102a6098c03980c7059e0c6410281fd040e079c4788d9904ea048487c8547214a40240d18411081a10242828b6d03a2034c43388cd028a0eb402c809b0b7e1bd411993890d9a4e345bc93548347032c06b895305fe00ec0c0815304c640248528073018e0b3c18c8205040e079c478827509223664090812321f2119c2a381a30aee070402c813d238a48cc2878b6d03a223342038867075a026c2df86f50bf20b749c48855069a4f145fb41a39b320bfc1678319040a12d413181fd040e079c13a90110b0e06e40a280bf0346012412d840b045a25ac13c87c90faa13ec1174279809208cc362830284b7012436485f909ae21520d1c40f04f1060606580d711e2031c13a849112a60bfc077803b24060e6c1ce864b0b2a099206bc0c70076032c23380d70302103420380d1238a143c0d1825b22e21a3407c89752406092212dc1a30302101c233840d0076031c06b80d1238a143c07790f9073e0e741a88491032e1a444a341a38302101c233840d0076031c06b80d1238a143c065815702a6098c0db82b912ea42942d182488303035c06380ef0076032c19f81810812068c0db83330d1a055c0448047208a096c2d184970aa6250a12dc0cb01de0cfc06b81810812068c199808d011200ec0db868d018e43e4233825b10121304150850d07b24712150c047208a404406786c90bf20b7439a88a71075096e23184970995068e077803b019605540a980f9073e45c41324181867e035c06380ef0076032c2338413030205540a980f923f60e7c1cd8265092210a42ca853f27e212a487541818076031c06b80d1238a104c19f80ef0196119c19981570112098c0239045030214cc29f81a30e3620dc12d87b2834703442b9834b0bc64db438741818076035c2098545018e00ec06b80ef01960cfc1998089008e41140ab826300e603448e28467009a144446681c110120b4402c86c306320ec40f3809b0b92172c80085dd030215cc2f193870e95060638d88370eaa1ecc98e908c81af031c01d84670822103c20580d720224714026850b021e4c543728809036e098c124822c81af103c19f840b0822031c87c80cb01aa035c0db81a281af102c23384110a1e103c0aa8153022647ec0cb82210f9225dc3d940c781de43e4065846701ae06040a982a1073610a41bd8411081e102c089810f032e38bc28782210f921f343a587b30fa2031c340437b81ae032c0c0815301de0a841cd8429025a0a941cf815501b200ec23480f904ca144c8b889e5110e1034204853f0a0a24148fa833b008e21340e885ab069620ec4168837107e1ba41d88962869703442b98b5d0bc61be43a5843906950a86065818102a6055406b80ef21f200ec233833f233e192c1a8840f081a03440cb8265054645c4287897d13020e720c0c0d721f200ec23382a1067e467c1a8840f081a03440cb90ef0546143c0c0897d12ea15cc2ad85e307c61b643e442a388ce0dea150c0d70076119c150840f081a101c15182b906f7090411e85790a150ae601d80cb0666055c13190f908ce143c1d342a18076032c06b833302ae098c077808900d6119c15082a3008e0ae480481b70a66392c1cc853f1012065c248824106fe124c3f2890112150ae615082a301ae03bc0658333011201ac87c803b0d1a0ae420483c7025a0a9411e837b0db60dfc026854486f7011c03583a306f60fac4b5857327d231421e3c0ef0196035c19980890572102401d868d0542011c151806b070243e420a842906f21b6c1d1837b078e40b41f5c7570fc6212c42986eb0762030c21c80390bd50f1e6318c6118be317405e83df0ee10cce077839b08524fea15cc0cb057200ec34682490542104c1e282a301ae03bc1c090f900d6011c6b68333047a0dec0278421078e37246ff89e91a6d0f1e1e383ea88431c1c389805b0dad0fae61a8bfd1856306c05e802f07c23fa21e3c01101fe367c6be86631b250dee1d18c65172a03fc62c4333893e0f6a15cc2a10826032c01d868d01ae03bc87c84630a8e0bfc404920327de168c035804712ca130415c8193095e0c64466837b1136244c36d8b8700720e8a151c0d701de43e401d80cb08ce118c2a380cf01a210241ec81b7047e4894346830d059a04b40ac85630852168c04484c100d612bc9ea85068543035c07790f90076032c23385470822102c0db868d0346035498a822d06660bfc404920327de168c285806b12ca08fc1bc889b078e1762116c411032e1c6446c88551112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159c17880e3007641fc1d183eb815a02ac10591ae8747254c052803b08c6119c2b382f120fe0ffc0688e8307ea0fdc201836504f2151c268834b048601c42c891af1b3219cc41c83331af236b41288d5a8697118c268803b07fe03441ee836712060ddc3ad883904820ccc65a8d951f82363a052c05d07d602941a583a300ca2022284c89f1162230c48488c88a03093c36c8837042621ba1d1c05d01120fac1a585550076101420080a52286100c2a3819707461f543e3870f0f8625743e843a38076101420080a52286065c13c805d0112021c1f580a30696155c2aa904b265a0cf420183ff0442178c12082cd238606fc272821102a60b7407f83e884234d54108434b807610141ff834b00760ffc23384030a16101420080a522864cb402e8089067a09040cb825a814b00ec202805d014a472c18282071b4e46ba052c03b07fe119c20180a50a164cb420282790a8e23c406885070746140438987e310061fd4400874f0fbe09c427b8d5704a2403a280c03b07fe4cb42338403014a142c20288f101a2141c1d1833308b201740448463123a12cc92a837888b334ec0d9924f106d0fee28087de8747119c28580d10a0e1162052c03b07d60bfc996805d0112100419e840507fe118c2aa83650a120e8c2bd85970b560c6410580a506120f4c6008c0f182e0fec9c6870d171916ae16982cd0af2034422cc33308b1165e16883048af70de43028ec11d7a31ec7188f1306d606b464287ef0af60c121d1c50900ba00ec200808908c60fac2aa836506f2155c17f932d080a100c1ff808704f2151c1d182a3059a02fc916831902a613cc8e1820b014a0c241078fe10a2616442cb824f0b5624dc82645aba61a1f4c3e387af09763bca2cbc2dd0a89164638f815f12bd0e8e1f5803b080a0ffc1d1450980ba00ec1f5840507fe0c5c05891af05120e8e1d1880887d70174044803b08020cf4202840307fe021c13c83dd08ce118c268852d07d646bc050850910724b341898289022e05141998da11b5a35e46ad8d4b1b1e361c2bac2511fc9142602e83eb014a0224231808709a2138a280c713100614043fa445988b216043fa43eb80ba0224231808709a200ec200840304f2195c15cc4670a5a118c268833d1072065c4a087b70faa4c343ec85171f5108463bf8604833324dc455823a80f30c6485981990259017601d840500ba084415c817500f10ae606682410a1223c203cc05d12a60e9c02381970c5a119c03c85750a16155415c8c1508ee2f5a15cc3a7008e074413c84630a8e065c1e883eb09be1654260833d06ca2fa41bb82b912bd0fae49b81970e1e1edc3ea930d04fe0fac5fb457580ba084487288f080f30e9c02e82110596011c13c8493009a4fe411f8289024623c403c8421271215ce49b88a480f3011c0e88547094a138c2ca84c109860cf44af80930ae615d42c89389120e1ae403c86e08b230cf40238be91f7e0ae615c847117dd0ae61288187164a0ae22bac3d3181a11e460c4573808e15cc2ba83d3173d15d612892e719c915ce685847d19c10dee6cc84a500dd084602e83a7008e09e401d846706f60b4c4a982ff0aa6034c1d191090806143c2c38493250a15cc2ca8197052a0c640dc84dd04221084885833d044115ce96782ff008e09d41fb83f310fa05641cc80928adb4e6c41345458e1e08bc3ea437b91e201761d3803b08ce0174036806b06f615142a985110ada082425484e48adb0ccc06784d28aa70ffc01d454586f60174035806d00b20e9c13c803b1b320b4425581bf03ce08141ff80cf008e0ccc2f1870f0f6e1f4c3df86e104e20ebc831437b80ba01ac03683a70a8a15a428284ab261641ac1bd91f08a8b00ec0ba83ff0a0f119c068850b0481135e0d68be089a7100c24b44a3832e0a5224fd2ef1a71125e023845b832e178c364418380760ffc026405d80ba05d6201803a80bb0e9c02382790a8e060c0ba819700b911666288d3d035a358a220c24f04a21d1221dc60517a606b45c543fb97ae30040d68b8c87d7093c128927280bb011c0e887d50f6e1efc38786e10e9616a413f803907620fac3d5805d03810fae15d81f300b6027c5c588af171901762498d9909521f5c3e1843b057e1a1402e91e482eb060c1d3804708ce118c9c485bb02ea0fac24287590de2017402d887f25f61faa1f5c7010eda017402d88a925f62002181c85d090a212a0bac3a7008e4e242dd818309a609e46038be1035a05d437587570fc6017497d884e82eb0e9c023938917ee4e3413c803b07ba119c7df824f02ea05cc29685950fee0bfc25183fb02a6309c33d8ba483070e9c02382790076051c1ee830307d6124c2109389126e4e342dd8bf7180e2f840c181ad08b6116484484410d2e1cf438f85bd04a247f222ccbf704f2212c3f58fbf02e625642ca8459101d110684484410d3a1bac2f0824f020d116e5fb827910b61ffc7df817312b2165440f845985fe4bd2220d0890d3a173c2f08c6b0212041c0e680b5049e2dfa210c047032e1edc3df870f0dc24c343e98039209e2fdc609869d049e17847da43eb808e065c0e083eb0f7e1c3c3d586e1261a1d2c01c805b17210fae023938907d324dc1e8cc3708ee2f82181c047032e12441e381c106061b6c4b087bf177e4ea21e3c047032e00ec23184ad12aa12c42bd81bd27f2) (ReplayFast.packedGroup 6 0xdcc0ae804b259a0a0c07a80a5040e0c4c0df828904d60d14031806702ea00d40d3803b07ba119c23180d10a1e0ccc15b8ff9087a14b4234859509c612b2234c46702ba0dcc02592cd05060d14052806300ce05d401d83dd00ba03d406882890666069c01a826b056e143c7fc843d00f214b221ed3e91afa35d469e8d290bfe354a15bc05926a6213c38f8827087a0adc82c4373880a00ea0ddccff01d6204a0aec197068a02941b9806300ba057497a82ef025105761a280a506e6019c031803b0aca1d2c3df87c302ba0ffc201840501a21f242bd870f01860c846c1415d868a029403183730aca1d2c0ae921900ce081c01d846908ce118c27284c3092606ec1ff846a8acb029490c856503b60d140318207007615cc6cc84e503724dcc1ff840501a2141c19985e28ae70d14052806300ce00ec1ff840501a2178c199824112aa40da2b2c57303c10dce052820706e602ba254c1d503121f1c040877486e70d14052806300ce017401d809507fe100c20280d106e6065c25485e30666141c12090371b322552254c0d10e961f2438787bf0f86030c1908d83176a11041a483971afd11066aa8d87039e35921b9c06301a2019c0d393511022203c40b88210e2e0c840618d3f1aaa2ed46b7803d0f5e11cc82284410506202a104c1cf19e5029602e803b0806101420080470aca08240e2808f032e1e6c052857b03aa0dca104c05d0aca0714047803b08021014023840307fe119c0cb862d095215842bd8d990412142c03a846f1751158660381cd174912a601d84050802011c0cb862d080601742b281c5011e2fdc5cd80750af608261a2846708c6366410484e5098212a42b08563024a01b22b2c03b0802101402384030aca065c023862d0a2a15bc0fe84e30af724dc9864565807610042028047080601740cb857b0b2e15942b78937098a02442b94597807610142008047032e164631685148af700ec2008403080a011c0cb805d070202442b987af0dba15bc121457388ce118c8fd87fd0b323664264456f901e208424287ae8acb1f1c3d784c52619142623d8f8289cf333c0e78ccc897733e40e78cea894f00cc44043a7a29e16343d085170f090dce67392b71a2d0d161b98345038212ac1d384a900760ffc2018405009a0f1c28393f90dbd0f1e01d8405008e100c1e34373840e0c1436f82c906e509e613c80a488b70fcc1cf42798092023c13c83fb0f5e1f4c25d87c687f724dc12143eb88ce118c8a48560878f17040cb86c90c5a15ca1b9c1c1068a12a401d83ff08061014200804d01aa0ccc1b991cb08b50dce966804706260c121a2c34504124bfc36f834b80ba04a203ac6dd0f261bdc03a8812868b070423184ad05a206f418b859712aa00ec1ff8403080a10041e38307a45a051213cc6dd03aa204a121c13b1749029602480a5126e139c74f40a5811e1dd437087af261a1f8203cc30700bb00ec02e80a500f20e8a0f1c12300e101e602c81e300f2029402e82790076119c23183ff08061014200833d084e048c06883eb01b205541fb80e3069601c41218207006a46bc3398333068a20242d184cd026a124c2724135894e0ccc3f281030bb6400432a81350eb21d741b98762868b05fc02e80a501c601e421381e308c6451c2688d991072356c6d68da11b0e363c6bc8d9b068a27ba1a5c467007609e405281e3080601e421383eb00b20174033834a87d73f84901852c869701e4091803b080a0ffc06881e324aa0ddc02682410666124c2138403014a01742a380d90696420c48180350fca040c099c5db0d7e4004099434b80ba02940aa80e300760fdc20081e324aa0ddc03c8123067a101423184cd095e4b3c1a541e38076017405283a300f2118c2148123073a0e6c1fa93ef228e486c2658d99120601c203cc0a500ba00ec233840107fe100c20283c1074601e49fd80d103c60fd405782431656082c8f8850f01ae25f203cc03b00ba029403c83a308c6254c03293ef06c60fd41cd41e38076017405280790746029c0f18405235e100c1ff846727f604b41fa82c721660e6c14491e10a1e161a0f1c03b00ba029403c83a307fe41a423383c1080a100c20084630a8e451c2b288f10a160bfc9f781e32166141c1fb83f50666168c1cd84c106c6478403383eb0366355c6c2848b039a32c49058cae87d7221446285c3106e232423f86a8874710141f540f1893a227a03cc05d014a01e48a382ff01c600ec47893fb01e2036423384630aca151c1ff840308020fdc1f885070b460ccc26690831d76083c01a8059216609ac27284930fca057c08385db0d7e400432a813300ce129c28481350eb20dcc3ae41338a0e1f9419984670a1603441fd83a30b8604cc3b143a3a17a06cc9f581ab0eaa1dbc3b684fb0add01e6231836500ba0e8c404807900ca0de203cc0a50746480c06c805d05fe038c01d907f0aae09e423385470af6420c75d820f1b320ffc01a91af0086504c02c904b00f2100c1fb817f051209ac2c884e50a1e124c08085ab0e2e1cf439187130e361cc40f485a9167223022d5c4670a1e057c08385db0bc2195435885ab0a1242f42e4822b105a0dcc41845c98b020f2c1e68f348b5716ac12885bba5b63cea2d5cd211e62468420f87108af70e8c052920300ba0bfc071803b08c613341fb92ce87470174052846308ce)) (q (ReplayFast.packedGroup 6 0x28c07a803b054e442418080a9898a3f82051c03b014610142a980d2814700ec1ff803b080a012c0518403048a0f7405487b30faa1c3c3e48b5d018a13ec9898d5d1b22180c6c440a98076028c884822081470fcc1fa8266807f019c01d803f00c24674051831705060a1405483eb235e033c1ff84010666178c27186ca8153028c18b830f007e0a14141831300760184201806708c6161c05481430c21082641a84bd100d050e0ef805d0076050c04a8401239d050e200804b07fe02c4069837504ea0e6499a82668153028c1898587007e00ec03080a9094a10041e340a981460c5c03384630c21028e01d803f233a028c188920107ee0992051c03b01460ffc202922c8147028c2318467007e0c6417685630b0e159c17a803b0806019c02e8129028a10a43088401094a01940478195073a09e2051c05d01460b1c16981288147119c231828680c300ec233846327f20a049ff900b047e14a41668562807f00fc054806109220e72030c03b00ce02a40308405080601c4200914301460c3416582d30286065c1f582750b45028e030803b0802019c054806f080a450c051807104120c64218813d048110c601d84050806128a213c231281104e66ab90bd0b02156c09c937704561e144258fd9167e111c2c9438b81ea1e0441388370e360c1e06e86d88413018401d803f0802019c054806f080a450c051820900ba03d420183ff08c60c3c11f922d032e09d4859910909c60c0410884b100f21e4416e88f911f6229c41b420981160782030c06104124fe41c542098076019c01f80a9041201841838405019d0c1e8cc8241060e0ffc2028332860f1b6c2134061841200ec20080a900ce017418383ff0806101498a80f504820ccc2138431088210f49338139064201843f54139848220c44278139115110f6935875888631f6c3a880611021109e62b847b18990c1e104803b080201740cb809b880a03d404d420984120c1c0cb43fb83fe064c18781de868b39440e68e3c860f082401d840107fe1014023820b032a0c4c14481170289082601d8209056f10148d7420980760adc1838345071602a401f805d092208221c5c0a9007e019c233846322ea077c258830d0b0e1ff21a2c03b007e0adc18380a900ce01742318315092208248ba84b10b0e0fac88583f307310c1e05883ff080a0c5418342b7815200fc02e830f062e077c24880b10413023c1ce40a9807600fc200805d07fe100c20280a906f20d7c865922d01a60c5c14484e3235e15ec05885908153082402e803b007e101407a840307fe10040328047015248b415181970c5a09d45ae8781104e1ecc38d826d81ba4e8a054c05d061e0c5c8de80a88413017401d803f080a03d4200809b02560d7c1ce876b06f102a601d8467073a116c1af83750b4643aa04dc3ff080a0344120833308060f748d782750bc61edc02dc43d1ff100fe02e803b08ce118c01f853705de0bf42b3842702e900fe033805d012a00fc05482b70fb61df4409880b0dce056c1718451075207cc0a785f50bde16fc04d805b0ea20d141048807056a09b43178b35166208ac597434590161df407a871708d203740d68cbe856f00fc02e8095056d08261659094815300fc92a805d012a00ec054812908020cf40dd8209056f0d141c542098802202c4068213100e09049fc82cb047e0a240649373235e1ebc27183fa83af082468440a980ba025401f82a5015209ac9b982b703ae425407a846908620d1623d83448863017404a80f508d2019c3ed877d1026202c21888210e2e11442d480dd23aa06ac65f4469999a33441c5933b19750ade054937300ba025401f82b719be0e2c27c8820856f02a49b9803f00ba025403382b70fb61df4409880b086220849bc82b508a216a414791d50e2d0ade075822b0689075e02e809500ce201c41a8781104e1f7c421838b02b60b8c22881e90b5240842fa85ef0c2618bc15e81ab108a075c2ab84bd108d02a601f805d012a019c91290b30416083c05482b7068a0e2c1158841106a209c3a087b28717139c66e43458976347215bc7db0efa204c40588070f5e207c0ad82e308a209b415a93470bde053a054ccd101d64de4403403fa4aa017404a803b007e3c640dd403f80ba029403a8095007e0a5c109812902ba09049fc82cb212a08fc09e828924ca02a201fc05d014a019c01f877d1026203417182a5071610c41a282b704d609b4912815c868b1f6c15a834502960572218c0670fb6079c0fa84e3103d0e2e409925500760e341c58401067a142473e43458fb601d404a82bb056a1d440ae824127f24254057813d24c90ade02e877d08a2056c01d854709de20942ab855f0802208c40e880f0b4e10c41d28638807f0174052925500ce00ec0ea82e1056e00fc3c9877903d20d143ba81731dd20e2478c8ee2868b019c02e877900ea151c10590b304d64dcc14782890f421c2c0ae85a902be0ad431790650c3e16f41d387a72536155c28991630f4500fe0ea805d014a01d403380810fe6195c45a834521664dcc234819726e622dc021803f110603d4397847f01ba387a234c7c702e62544779434583aa01d410593f90f8e05740b981631c790ade3c3808110d505d620184050a5a03d47f0415d900e20d4040878080cf00ec2008066814b1e1442880811015019e01d83ff00ba) (ReplayFast.packedGroup 6 0x1acc470863b224a0abc13640798076100c01f80670306137c20291af08ce0ffc2858941029601e44a5414b83d600ec20184010af610148d7803f0306056c0cc823b0d3e052c0d78c0482b700ec201828d00ba101409c803f08ce0ffc285840109e61e2c44888930e4e0b9c25c827f0a7a226435985570c760abc431414b847623fc34f413b807e00ec201806703061004202805d08c60cf409d814b00e6056c0fa91af2106090c26684a884871f6c4108717101e24443d741f580760174033803f0306100c23383ff0a1e04ec14492ca82b700ec02e8067007e060c201846707fe143c28585790276052c03983a3206208f409e843c829700ec02e8067007e060c201846707fe143c09d8401080a052c8d782892599052e19e8197029602548c8857b20f64ab47bb414b832e420c08b857b19ea34540d78cda8277100419e84050122011c0cb862d027601d408b8ba7173a06bc5cc413b8802100c099c197232215ec1e841178f561fac121813b0fd9028e6028c0280c307541a2405b803e0084936403f80b602fc120803b07fe101402e8133006a00fc051859500c21664968811722120e2a0a1c7df0e2603143fa413982b6057c3854133832e018208bc05d0076101401f80a30b2a01842cc92d101ea016c05f83ff0802019c5ae80472212082c05f82410666118c7f083fd09820e5c056819500ca0c4c258858710ca126c24e80c5113d028e02d80bf048200ec1ff84050666100c01f84b500ce017423384630a8e0e740a2910908ae028c08b80f502ea0e2c1fe8397026609ac81883eb0996161c1bd9083006a174c15a813902860ba4175877c828716941d386cf0daa177431d81e90efa202c8ed871682731d0c06288ce822f028c03092d1062210c2051c03b08060184051803e80b7018401f803b00b6100c051d247050e01c6900843080b701c4051839d0076100420280a300c200fc23181390b0e065c02d910d259a011c9ad84ca80b7018401d81390b0e065c2498401080a0ffc20180a300e201741ee820d094a06541448117028a442402c843101ea016c3c2885d10962184429884f08a616a44d7413981460fac03840a380c200fc033805d00760f7423185952662100c0518133051e0a2407a83ff01a601e488483c707163f841fe84c1098e0e5c257810103ea3d244324133807601842028401030103c60a1931909ea210a051c03f00e2155c030814b024a0a5c2ca93310076019c02e83dd08ce118c051828f01ea10041ff83c101a6115c1c58fe107fa130489984af06ee219409c80f0814700ec03090b3041610040cb8405008d01c602e834b00e2157c09540718696018401f803b080601c417780a3050604cc96840a380e200ec02e806106960dcc22c82ef01c6022c233914b02e901c601d805d007e0184201837308ce118c2688071072e028c14180f50a5a452c1fe40a38076018422083730802100c05181948267491c131407180ce018401d803f069610041b984410806028c0a58459015a01c402c84630996420c1ff8195006a019c02e854704d613948a58493094a1f94099810888b3100447b444785de4ca2220c03b087b0ffc9fb4431850606521e3c24108b2358a0faccb3197232ac65b8ca70bfe32a2054c3c11fc1028e120820b041a125a030c05d0146018411f9225059604a204dc5a70b5223b2030c0a3048202fc030803f00ce017401d826b26e60a2c14380f5235e026c20080a903ea1f8c3db83030e3e4dd40b28be083eb056c03382e303e21eac3ea870f0b52037408285e103ea0c2c15e82af0fae09b62ab87ba83eb07d40f487d309861eba0f8c2dd27960374920873d0e4e094c12788ba81530a2c07a87750f0a0a2c385878b05ba00f49e5409b814600ec14591af00ba018407a803f26e60a1c1358241017e12d42a3809b01521dd43d087a70f0a1c2c28b82e50b1a1b3c20085dd14b61e2a054c28b08a61f64430826d0e85026e051803b051646bc02e806101ea00fc9b9828704d60c3c12080bf27f212d403384630a8e02a41e381f100e6077426584d12106100431684e507fe026c1f5837b094a124496f839b0ba610ec9aa90df0f6e212c42983210ea507c62a3803f096a028c0308241017e09ac14584310151033606e82dc8153028c01d828b235e017403080f5007e4dcc143826b048202fc25a806708ce151c3bc87750f421e9c3c2870b03e2145c172815f09de400c15e82af05761b3c3d187870e8e16f42ee855d019a3ef408283c10f3e02a43e04431878e053c8d982e310c10f1e2f985f70bba1b4c8a788610e86037408240a380761004051414389fe4c62051c05d0076028c0a183170862083c02483ff080a0f1c916862d16ba0e2a218c143062e028c02e803b07fe10141e3922d0716100c0258317245a2d7402e80f5007600fc143857b07fa3f841cb92f712f242f410086f8878f4cb401d4143807610140a1428788ce48420a1c0a300760a1c0a183ff2459050e05182870096017401f803b0286154c18c8403013609d41ce83c7067a0fb41cb910b098225e41c543c7814600ec02e80f50806012c13a855322120ff21cec2d307d50a1e9b982948287028c01f803b0b320a1c1ff8142850f012c23384630992100c2bd84cb243214b4269862d0d92068c7df8826828700fc2cc80a308ce461401f859900ba))) (q (q (ReplayFast.packedGroup 6 0x7fc0ca42a386e200ec20285e105460e4c1f685d10856176440787171016437c01e80390f5e1b9c10581930bd70c3c18982a88bb300ec046933c854710141b885c905462034424808b0bb10a8e23383ff0bc20ff41e0840508060dc4092843d032e17ac04582ef054517ae407871710164d9c12c84f88bc3101420183710076119c1f9852d2522203c40585e126cd0dc601d826707e60dc417682a90bd30c4c13145c9852e17442f58371886248041338527080a00ec8b083ff07de0dc42f885c905ea0a8e31682a30bd117c61338513101e208438b808f0dce09fc0ab83b10072098c82882830add0dc6039803b01160224058880f104a1df440b812f0252016403291b3085620442aa85f106aa0eac21a865506e110c690084050862012a2f5c405052e17442ed84030bc2202c425871f0116011c3759175032e00e42f4c57b184d17862ec808b01121c5c06e877c8bb700ec6f98de5053e384a2ecc0470bb2065c31645d9981e093c5e545d180760e4c1f683f308561014133812f011a022427f880f0e2e202c373803921bd1726233852b0a5a0fdc35645c3859a0b2c28342098412211a2e0c40b021e38ba2dcce411d62073c72a42278b5208ac113929e8b6b4304133458d8b1a1dea1d7c3af08fe44fa2d5d373081214fc437922d0db1169e2338e4b0a5e4dcc206853f259a48b412085a381ae0e2a2ccd369048e1cd22cbc0331fe23f722c9c3330ac9163643980df16e9161e9559031047900fe23181e1007e48322c0c46303c24aac8188e8b099115e601d8e27053e37aa2b8c571103515ce90091f28acf00ec6868d1f1a22331c67b8ce9053e46e22b2c5e317722edca0a8bb48ac718b45cb455fa65621420a1c143038a06743bf855d90de0314415455b808e065c2bd862d1825155e28b8dfe8aab204440b8321101d154e43588bd0a9622e229dc235105506ee23184d10375017601983491fda01720d2c057034914a68478693214d14265fa8c33030e2f7a27fc089008d13e661580ff1b2513be8b0920501e913ae05e909a89b3480c8c2418b8e9a189426c818b1da5139e14f80b92275137e11886e28023137c00d801117b1137e6348015171d13660c2862489a730045cf81cd17d906c60d881af18d1131e0508c988977012c05844b9835a20ca25bc47f11c112a613f8106894711f46c4418da0ce04dc2f4818d24e1125e76d841b1da112461c0846a891f082c023446b838a423a22dc3dd2121116605d918088af00b41c6868f237d095e128829f04ad1146177911a86731ec43d7800e829f11440a740ed851643c203fc375091d01f6029893880f7014c0e68fcb0b5900a6014807b16fe03b48b985d500fe16ca03dc07b0c8e0ce4040807d0b6a3eca03dcff3238e01ec7d94453a40a4472220c4751b85108e73c84751d550fae1f58423151e13fc54d442389f613dc54843eb94ca298c27a8a5e87d310148a14133849e04ca1e8c05724e9075e1e881d719c90f462dc81cd03a63b521e3c4b720090ea60278ff485670acc2e843a787b233521cec3db078d06ee1d081ba86ff096429d4373a7024e421afc3b109b10d2e05d926e81e30f140784345875218da175c0530c110b9e05c927c80b702fc02d42b585ee4fca151c20321610a1e0118bfa84e30b9464341f580ae06820d5c0bd1fad060e05c913482770704102860c8087010c96c413384a63b62033c22919b901760129278807f0bec17a80f48077119c01d83dd007e0ffc20184050802143c09d838100ba0714033933323e21d2415184c7098a0774144935b050214b42bd8397235e18b461e8bf7182644a4613406780ba04ec01f803b0806060c200840521ae4b3490c81970c5a04ca02ec13b007e119c01d840307fe142c2bc850f00ce060c200840508c601743ed88210e2e203c13f81ab10220ddc1bf835f00b207d411e80bf16761b9c1d881f320c507d64078717051246bc3d7856f007a09b20d5c03b0802017440784050e2e0ffc40b840308ce00fc287832103560a8c14491af0ea61eba0d5c03b07fe017440b84350802203c19084050e2e100c410827f007e13cc05f91e9006a00f40cb87ae80bb00fc233803b08060ffc202850f08020174144818082b704e438587270e6226743a187610e55052e032837e80f309c413f885c80bb017401d840502721004201803f09e6019c8d7807907e60fd42e9826703d2052c146857b03ea056c3ba87d50e1e1edc173827f0a7a03743598de91b8206ac31d415b807e060c13681e900761004202840300ba06240f8803d02b509b64878be083e3099c38581f10e3d07d60a5803b07e60fd41338405235e100c233803f07fe142c0338183080213cc02e8463096a132c2ab821103ea08ee2bd87bf0faa1f4c13f83af11c107d613383e9007a4dd40ccc1f10f15052e01d83f307ea099c03384030802174c20291af007e060c26f84e52266083c1bb862d00de10ec1e890df06061eda03cc03b080604ec01f8183080a017403c814b09ca083c047839b08460664143934e83330c5c188803b080648049238264829700ec2018467007e0ffc287850b080a017423184cb27e216642aa84eb07fa03d4140826480f300ec201840100ba101409c803f08ce0ffc2858067030613cc26f828d0af601e43ba87ab0f7e1f5438787d305ce07a413f853d075e) (ReplayFast.packedGroup 6 0x1edc3f6884a833318b402587f7178a2f0c4468b9680fb066402580cd0c5a010419f846704ce0e7c260852b26e6102429f815b245a09045ae83af0f6601f40c543ed88ce14cc9018598875f18b402587f7179650545e4419980960334316815b0346010419f803b08ce118c1cf840909960efc90187250b4e0e5c0f840cd80820cfc01d8463243202bc8418311062a4804154839b073e0564265812f0b3e10942d340718076119c231839f0e12132a020c03b08ce118c0208071080610141ff804b075e48641d180af210641841888315040e48048f8857b02b20aa4108850f02b604bc2c1835f019a12b40cc8790875f010403884050096100c31681a322ea056c1c9c56f072611cc5ea43938a420734183cb9908fa2e820adc03b174a2fdc0ad8c12834718b4025803b0ab615ec5d28bf702b730fc60384e7179901f69c6940b0bc611c45d28bf7180e068c03e4071880a01c20a1c463096212746b4407180820ffc0389061074623da038c071030104160a1877f102e031440340cda0560fb488c4071819a01c4020803b061e05642cf8197062600ec1ff840308ce0a2428785830bc204a40a29031062e118c0238b7100ca12cc27284cb073e0fb42e9838b10ca122c24e887901d6084c42740cd87fe100c038817f00820f741c0803b08ce118c1f783f30a5a0e7c26c92910982065c96680470626178414483a30252143c069806300ca160c080838b096208d44328597093a126c3c78307113d010601d810504ce48048b0852704de144c20280cd0506064c1318035008213fc8a1830d025e04a41ff83ef2232051405f922d09e6056c36088ef0f42224c46487651151033608282670a4e480420280cd038a0ffc170828104c60c340ab823d011e418425d42e187fe012c0698274852b1dfc360841f100104161c9810484db093c9db4105880604120f8c84b0f6e120c42d41c780762fdc6098c3f180e2f341738c38820b10140828513019a071401d84670a5a065c0f882550af62fdc6098c3f180e2f340e39355049e0b9c425885d075e216a12ac03b0982138c188930283e3065c2028105019a0714316835f01120fcc0a481990f7e1dd406e93b126cd066601e82dd01ba1e2a0a4c7270e7a4d5438784851da60d1c770410584aa03340398403080a0ffc1c98197052a09b4181835f05c204140f8870e820b065c1af807903321f243ba80dd029217cc2ee8105017e03143c687b2833300f40cc435fa6ea1c7a181c3970f6e0c0c3d6818a852b09542018393032e10140668073011218b414a832f072e1edc0f5835e872f437c1fd8bec86bf212c42e87b706be1baa14ac403032e0ffc202846707fa0f04091843d0aca0ccc11e82cd0a0d09b61c983ff080a100c12a80cd038a00ec231808f025e04a414a83ed084a0e64136859f0996083c90b915c84db04a40cb803b08ce118c1868311060202c4260906100c601942bd823d21da0844258850f086215fc136879101fe0b721c9c40504aa4b32171c4c10b390a5601d83fd072610aa12ac3130bc2095420283ff09fe012c8a181290512156212ac255032e0b8a12ad373080a095439e871f0bc21c8c18780cd038a00ec233859f0e86145c1ff8731052a0a2438d850f042613ec7b04295a6aa1c3c35e8bfc84ab10142f0937306260c5c06681c50076119c2318197052a0b8c12a83ff086210f48308239097606f4047862d02460f041fe839709c6174c2bd917904d910c62f187bb0f6e0adc14d4255832e0b8c202825485c74dcc20285e1061e0f741c0803b08ce14b42d09303072a15ec1f7842b025e02243168c2d187e301c5e68c3300ae116212ac2550bc20c3c01d859f05c60fec42487b717d611f40c543fba1be4e945e142e3a6e61784316937501fe022416e85350eea1eec3ea87d90a2e4d2a12ac0bf26e60c3c233825506e214b41fd924126ea0b8c3ea43fba1be4e343db4371a6e60c3c01d85a126060e5c2bd83d318250b8e05f82550076167c86f87d901fe155a15bd377251623d2151c03b0aba0a8c4138847108a093c128854b1c590a8e10980c510a50a6e12a860500764e1414f8de101fe358212acdcd17da03fc6a940cd86e2033412a84050e2e065c201880f067215bc01e8bf684df1784313425586e201cc01a840509fe1c5c3be81f70862202a0fbc2e301ba27dc8ed40cd85460f741c084a702fe0adc1ee83810546129c5868371101e101438b81f7011203343be41f7807a057c13780730076023c3738157076207dc04e85cb0b9e1774083824f04aa30746008b2106160aac14d82a910190dc615183dd0702022c1b88b0d094e05fc024840527124e3412782dc86e3125c20a808b05460f741c0803b0c0a174420281970c5a2fb49c28bc31fee00c405c8bf3084a3fac5fa42a386e217441518371092e17241ca8393011610145f883fb0c59172620a8605070200ec21583ed1d7e3b9c9528edc892f02342ec812e86e30a8c01d880f0b920dc440584050e2e17ac1cb83f3233e100c2ce84971042209483085171abe377c07f8bfc8bd737445f880dd00721df404486e68b9310141518605007613fc8a187170efa125c75f8dd11dce38d463f80b901ba06b4887449787fe00ec1c983ed06f210ac2aa881d092e3b3a151c2a30b9217444068405259a178601d85ea8ba3022c0238049051e)) (q (ReplayFast.packedGroup 6 0x44e2072c03b127e167a03ec05f0082100401d80e5240a01f49919327081e0384387813b06a2065a09dc51f0d99039602f8041080200ec206840f048e4c8c12485190b3e24fc3ea405f8082100401d846710aa017c46f9291081a206c207852f0e121cd41719205061e0c449b483e702e60d346eb405f808210042c4805f00fb1034124405f8082100407287cd00be119c2c4853300fa234c01d812d1c9e187441d82c3058e1fe446d81630a923ae2072c05f008210042c4806f081a092403ec40f00e3234c23385890a66215401d807110e615347b28f03049e38b2038c8d3088a119c2c4853310aa0b9401d81210b324cf43cc8def1bbe053440d81cf267101be01d812d0c3a178418a819480bf119c02084010b1214cc42a840d0492103c2038735117e017c0688767018635f49bb8d5e80bf119c2c48533024a048c43985990f3237bc9a58dfe80830104038807d03020a3c48d818f027601bc98081eb01ca222437e88df11461fe41d685a500be049c09287990ece4d1480f405f851e246c37e88a300be16941d6816108c60d8c4698369088a26b40e340e5a602119c299828f12360cfc0f88861115a226438288050756017c07283c305a9039609381250f4e1dcc22680e5164e407a0f8d301051e246c0f8844b0b4a118c42586eb109e1f8c1d5816100be407c3ab81f9024a26b41b1836880df01bc0f5c18f00e20604147891b00fa010401d846708221e9420581970232092488c8e2f0e32222437e88df11b222fc41d88d3076205842d29343085a1114898406f827601c40c0828f1236010419f846325fa01bc090812522d2023c1b1839a827701c40c0828f123607ac09d81fb00dd07ae0c7807103020a3c48d807d008200ec23384110f4a102c0cb811904924464717871911a6143c44486fd11be21cc45f8b39076240f209dc07d08ce01040c7853300e20604147891b067e04ec0f983c5077e1b34121843504aa07ac37886eb07560c8428d82e516ee092a12ac6cd10c2226436383211e7a093c70441eb88ce14cc19f83c5077e1b340f5884910c60b9412a41eb82c20eb421a85a508961a2436984670a660cfc1e283bf0d9a0b7c12a884b0a3609c40f5829f049e37ba12ac3ad02c210d4233853306421044124824b9e7a169422586890da6133c2c78e0905ce3c72121c07d0082063c038884f03e222b20f9c07100fa07cc20588ce83e7063c03881f303f3102c42941f3827601040c7807103e3146c38c41eb8a36032a09dc07d08ce01040c7853300e20604147891b10aa237c439813b038f102c45f413b8dfa22241d888a3086a0c840e387f9040a04ec80981bd0dbe0b44249883b0ece13c446d41c78b4a058401d805f03e60abc64a8c7d192e162c125418f80e2060414792010329060603e80710082056e23384110f4a102c2958267049208b438c81190f9a236444488bf1c5e1214287883b1d46109c6d2407d80e2010403e809d061a0c3c18882f905fe0bcc09493410822102c01d812f08ce1e9421591192522118c29782e30b3a15ec28783950b0612b40df815b023247240578143105e3ca477881cd1a29056e233850f12f21e442b68100813b00ec2338411231a1c2203ec071008200ec233828f082224ec131870880e301f403892cb11ee01f201cc047104e20b438d86e900720e5a038c07100824dcc2f0807d050600ec18784670a5e167c1248317013a065c271815b02b203ba0adc03b09fe0e5488e407180824dcc03e828300760c3c233852f0b3e092419f819711fa4d6c03884ff01df1664991409d81de119c020807d02b60a0c2978289013a0f0c21283bf067e0e6c99b83d503020e5c1d741818bc20c4c8a184ff2255056e0c0807c81df0104066409da5f201f6020833f0076119c231804b00fa0274133920104de144c07783c3077e10940ad862d0116022405880cd073204e409491c902820f54295859b00c601942c1824107a6095413184b1109a09ac121879103f20b742f1858d01fe0b6c393873d0e36089c34f415b81de0104066804108ce03bc1df809d04de099c03e804b007649ec295859b04aa4cdc1ea82630af60dc41208b5d187e301c14f882a81df0274137920104ce01f40258041067e0e0423380ef02b604bc0ab826326e614ac12a84130af60f146138bcd246a30ca0adc04100fa0274133920104de03bc025833f0076119c215839524f64dcc204853f038e48b41208b5d0f661fb441640ef80960cfc01d84670c5a0224058812f025247242158141072a49ec9b984090a7e08f406b882d01de1c6a04ec07d00e6012c020833f08ce0274044859905ba1c3c3db877503ee056c29780cd0b4d056e02087cd0f7e0cfc0ad85190faa03344b4415b9c420d2470841098f9a1cd401e8888819b119c479409d8c5a01f4039804b008200ec23388cd019a023c0ab809d0a5e14cc9b993030b4212d4725853f245a09045ae88270f6620b4403818f1081027631681d1009600ec1cb92050f6e202c42588610e3e4e340f5827b07621694174809d0b96173c2ee830b02120aac05f82a910922fac14c84ed0535033603e804b008200ec2339291011a45d42998599072e07c45e6407d8096010401d8467019a18b403e81e1252215cc2628533072e07c40ad43af96ba209a03ec07d009603343168041067e056c0cc83ed072e) (q (ReplayFast.packedGroup 6 0x41840cb818d0b86494a045c043011610140238197013d06ae41b882b100e1f7c0ce81b2813f010404583f700760fc402482e30086101402383f507fe03643169175031a170c04f818b08e21eb204fc62d008e1efc3ea870f0dc21ebc3ec86ab248a12a41d881ed05d2177c31985bf013e01640da92210f550636233850f01a6096a045c04900860104233833f00de011c5f380f701f2104c1cd839f02aa06341e284c10a5640d4316940f010b119c295833f00760e4c5fb8c3f1826309c61e8c0718660a7c0d5406f8086010423381130f4a102c08785c104450126021804108ce02142bd808b0092078c19f806f0f4a102c08785c10a1e08843e487b325ee42f2037c1e30116010c020838117ce03dc0a3806e83c7010c042808b009215ec20285908117010401d808b03c610141fb84ee83c7022c020803b03c6465490280fa83c7010c19f803b01164a44042804108ce14bc93d826103d60e6c0f8804b239e03dc0558315040e0aa40f1902b00ca04b20f1c46303c60d8a0f8c46702261e94205810f0b82143c11089790f6507ae020803b08ce02245f383950f4a10ac0e3cbb3025d022e020846701160fdc295408b808602142bd804108c6071c8b5808b266a07ac02581ef224a062c48f894c83df062461c8f790f3a3e320f5c57b08ce044c3d2840b021e1704110850f0f9244941e741c78086010423181c7080a044c19f921909960e7a0e3c0410086021408a8463259a473c90c8311099609941cf83f501f1045618b8115239d021602180410076118c0cb8113231e011c966935b050603d407c815307ee0e7c90284ca80df00ec023855b032e15ec3168bf7187e301c5d28561053e00ac042405f86220c5415440438802010406c803b08ce103c203932722b62f9c07b8155031a017c14192d10086144c29581d1260606dc037873d1192071c88c8127024601b43de81f10eda404c2f3884280df0104200840f17ce017c0f5839b01b2101c07b915b0506010c0aa92d10a2600ec233852b260606dc0c6932703de01bc88c812700da065410291f103e21b6c28788370666260a0f7c28d080e103c231812102460d8c8e681f1118a21bc40b87310fea07bc16d82af25f218ca0f8d327080e103c01d8467032e00d40ca831523e2143c2c181b301e2041414a41eba31e065a0dbc28d03a202fc068922d024613cc0e3822f0e6a1cec39c8731036e1b5a0e3c28d11b2232447388e30e0206de1d9896280bf0104200840f01ee05548ad840701b200ec233805f05020994289852b24f64c0c25a85c3063208f411f81e7017e03442798645024615148408493036e09f429c822f0d5e1cec34c848109a906be01d82c10551017e200804122b6103c5f380f702aa063499384070076119c069850f00be178409082a9090e0b0c295930312f225f20c6c03b08ce4a44818852b04c9017e20384670a1e0104200840f01ee05548ad8be70076017c981852b0d1a0c4c2c1807d031e06340a8808d09421f320c7c0f1263213dc464415188ce14ac28780d30302063404681510cea206a0c6c4670a56143c06988730cd21c8c2ae8dae830335ac78682291ca505460a88ec9039a340a0a8c03b053e059c75b408d80763d847d7829f1e6101f641d882b106e201c33e8847108a03c416d84370565017e20384670a1e103c069804108022f9c99380d9051a017c4bc8807106e42f46ab81b3030e25ea02fc7bb0f921f4c38787af0f6607bc0af827705b60ab406291b6808300ec23380410802017c133826f0a261034295927b081e101c94882f90982098c146826b05060a0403e87bb0faa1f243e9870f0f5e1ecc0f7815f05b60ab4820934280fb017c133846700821004137840d0a560be413183130076101c140850f0b06103c069927b09820a0c948920108c601f41998145011a04c408281bf00d212b2098c1510c090236203840f0666119c28780d3264e011403180a1020a25e40d9883680fb01f402f826708ce0104200826f081a14ac17c8263062600ec20382810a1e160c20780d305064a4499385130bc600d4022839d27de04a42b8858d028a067403183eb052901f602f826708ce0104200826f081a14ac17c8263062600ec20382810a1e160c20780d3050609ac993807d05ba011436c93ef10de1e5441b87310c46115434388be80fb119c28780d30f921c3c3d980f1018a34d202fc0410802119c02f840d0a5d017e02f8041080200ec231807d02fe02342079327081a09242cf82e30b3a481418882f30b3204a4097845305ba04c488c8391072a0114366886d24ca2dc436383df26a612c46df8de7035e3862046c041081a01f402f8041011a4c9c072813b06a20dfc35e839681cb377c6e481871c410236046807d02fe0104207932706a20114991805f0d9a01f40208401048e406c044818724361f2a046c07d10ba09f42d4805f0082100401d808d0e3e057c203932710a6036c123920510c2039442482df02c2216488c81230f7a1d5c06182b1031a17b20b0c54d076a3e92072c03b08ce049c0908e4f01a2261a06dcddf1b9206145e8408d881e010203ec041080201f43db840d01ca0924991886100be21742079327127e1c7c123815f00f2036c0ac807301120234375880b03da0ba40cb803506a21b3480d888f044e209c10c82890c2a148c7db885b224e) (ReplayFast.packedGroup 6 0x21ca08ace111dca093c7a340fb80820d04413855f1b263d1c1148e8881bb01dc01b8039008200ec23380a506260a0c14280810b060f141ff852b04ce054c01f840707aa012c08a80858c5a0212052c46704ca098c079852a810300ec23383130502143c2c14077806e06d401c803b08ce04a4169858301f60ffc2878077050209941fb826280ef00ec0da812905a6160c23380fb080a10041ee84f321020104231817501ea1a940f580770272037404088b70a2e22f2040c04108c60294039808101b6077490e81e081bb1e8428b87a6814b0b6406e814f2426029209cc8770a2e21ea06ec8930a2e2262052c041067a029439e81f7006a00f40cb87d4814b145c139853d0e8603740fb83490bb501de09c803b036a04a4169858309e6420402088510e3e217442488610f0a214c425844f00f216a41d2807727b217cc2f785bd0c6a14f421a847f03e101de3c2804110a201cc03b80a501c61baa0f5c0f508ce14b401d81b502520b4c2c1850f0272010419e84f32102066c20a81ed03d6214438f885d10922184429884b089e16a48d082df074a1a9c35886890c3e10d41e381f1909e129442d41ed8076119c3028ddf1d9639047818eeb1dca3b6405c829f00ae00c4011854e83d7010419e814d1bfe3d1c79e8f4f0cfe3414048809504020c641bf8f59051250520a6c24f264503ee27980410076119c29585b501f609240f185991c5a37bc6ff8ddf053e21dc391887310922dd443591a108920934909814c83c7103c045822c836b00ec983419b807604ac09782d3055104de06d821504a621c2072c041018e1f8c62381ad19ed019e0208095104e031c052806681b7209441085171015035612980898452209a01bc037011200ec18685830b0a0c4418780390082119c06a919f080e0ffc1ec907d07aa03dc06d9113085604bc22882ed05e602540dd8e4b0b3209246e48e11128a34da06dc089006e03541ff80f700760c342c183d906220c3c01c804108ce0514094845105da0bcc04a8e4b0b32092405680751991035601b808900760c342c184f30b0a0c4418780390082119c287823d017e418406a841301b602b402381930c5a039417e916100ea1bbc1ab40e5861e0c4402381930c5a010407282f520b6138c13c40e588ce03d4296830281b70224186830f007200ec2c184670a1e08f4830803706220104217809081ab01042339327080224fc07b80d5012a0bd417e85330b320924072854481ab03dc0208341062200ec23380ad24ca035417e82f905e601d42cc852f025e332c6618cbd199232fc6628cc1082a0a7c0f240d581ee119c29582670b32092406d8544806f022401d830d0b060c44187803908ce055c01b80d5080e24fc287915324c9035601b8089061e4b3201bc03b061a161402082ff05f6416c17b8467007214b40aa82f102ae02242c18311061e064c05780370802031201bc19308ce14b42798041068209240628407264e143c11e80bf01a2418436f821126464db406a93bd006e16e437e81850d99035614a8c0a818b18b4181408980760c342c1803901120bfc0aa8405081e022c0cb815a811300ec186858300720224045c46708161b42044c311061e119c0c984050816103c28785c11c5e03240ad82f3025100e62068411007101be01d82f308a5019e0338cb48087010419e83970abe2f2a01cc0d50a0a010c28180d300de022c0a2803b0b0a4dcc9668403032e066c5a48089019a099c01c862d072e214c062871e81ab14fc02140cd88c6019403184b08117010c29f85050086140c199808981a64dcc020846708062d241df92cd032e178c13387cd0e1e24d43db406f8086140c282937305a60b1c06a8129081a100c208853f06662d2434692cd032e178c218870e808714149b980410076119c2c1857f062a0b4c163812d081a100c2088409125a0efc199842b2226010419e92cd032e02c40da40418076118c020804326e60224037808b0806033419f8be701ee03e42c1839f25561a34292819b099503360218041080614fc5a4408b81160224037804326e6010406681370806102419f8be701ee03440aa91c503720ccc84292cd032e06d63168564826f0224037804326e6010423186e508060cfc5f380f701f20e7c8fd868d0a4a497c26540cd81160224037804326e601042018409067e03dc07c80cd01a21a3429f92cd032e035c120882d0e361f7c4228755106e1ecc199827b007a0af421b8136826b2e4c610836b185d022e04584030085022e044806f00864dcc020803b08ce0cfc07b80f90242048c34685250786144c0458355081214fc09a92cd245a035c11f8583032e20ec416882b108a20fc41b87b3108e085c9bf829d076a107209ac0890086010403780f7024610249b980f90d1a14fc23383c302422f9c19f8315028204fc16782cb255602b402380d70355022e044806f00822f9c19f839a81131034021406f8822010a024c46309961efc4a681888087010c0248405067e01ba024c0490116083c021804101b200ec2338089006a012c8c781b506260a0c14480f501f213940a983ff0746124c1cd850f00b20dd48f08583024604d20dac0890086012c024808b041e0652078c0f1031e20da0d9cb3d196e07346ae409f88ce45f429590348113022c02480430082420c8ae8089266a2f9c07a83ff07e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3405581970c5a156c2bd8565184e25145f0416180760104231803700ee06d403180390b3e168406381290192020420383ff122a054c0a48315255615f491b4149808200ec231858307b60c5416892ab0d4a133496681951206420c91486db0c5a11f45c44081807200dc03b803b0b3e06d40318129019204b42d0804108ce118c04083f907ee24540a9842b06c2033428785830afe4aac25284cc819b170c11e4081807200dc03b803b0b3e06d40318129019204b406385a10082119c23181590612033418980810b0a160c38480dd0a1e100421581ed06c201fc8d784a5016215ec31687ac819b00ec2cf84670632098c16687090802058a064c467080a1e242974063807200ec23382d30b06018c205808b0a1e17040648e8480c700e401b80770076167c169858301ba13cc84080c70b4212d40da85690082119c0a483c51c960ffc8cf840707b242bc889806306324b3426e8197019a15ec316855b187e301c6168c330aca0a7c7fe4063807610ac097851304d624541418159009601cca05814d00c60b720a6c0410f8e1f543df87cd0a720e3c32c86ae80c7012c2f18131029a18b407f808700c61dfa0a6c131271a142449780570cc64dc20a4c039006e01dc01d859f05a6160c06e9081018e16840da804108ce143c0a483f722c210041f9814d063204e41449087235e444c215812f02b201cc0b0808700c60194108819b03160b720cdc7c90f7e0c843e1418b8bc603fc28487ad07921fb4442416180b2124c1bd862d0ab610842bd87f704da2fda0a6c03b006e01dc2d0803900820c5c8f8830909ba4b3483081970156068a0a4c5130082119c231852f0502098c11e831901b22f9c07b84dd03161332063c03b00ee00dc2cf85130b4206d401c804108c6031c0a4812d05a642042c184f3029a41f40b09341047a0c6418484dd02b2133406c83f70317038c0db41618076167c289804108ce09ac144828b05021c2420091af03161f1c3ea870f0f921efc3e883a50b5214e40af842d088644c20a6c03b006e06d40a4812d05a6160c840803900ee167c2d080c70082119c28783a7080e42bc0a683ff233e102c8a1819703164e2c78887ba829b0104233846302b20fdc2978915056a0c6426e84cd019a47d40a6414982c200ec0a4842a82c300e401b80770076167c2d080c708ce4c9c1f787a5266e0374297858322ee0c541898263032a4b340a991cf0316248a0a4c039006e01dc01d859f0b42031c2338149062a0c4c166816102a6098c3848401080a058e0ca82e082c3052418a803b0082118c1b0803700ee16840ee93dd0999052601d803700ee1684899804108c60d8401c859f018e048c23385850b061294266814902b20774071903107ee24cc8f881ff0a5e143c15a8407029b4b340a64149808200ec01b80770b42118c26685850926160c01c859f018e119c0a98309010e0c640a4850f1c96101c20586ad008e0536316857b183d0526144828b050201141a9818b084104e62338542818f06d4020803b08ce066c09482d32102160c06e842b2226031c0a28309074e08e418c40dd88ce4c9c1f787a507aa104a063c03b05a6160c2799081096a0104233846306c2444c89984a5028a13341d381dd01c603240f381ff008a0d4c0c5823b0e1d01de01b81b50072010401d846708c601dc06e852d03d605841ee8401080a0cf40a480d902a600fc26880c702723cf46858f1d1eda3e047bf829f08ad04e6233803901ba14b4020846302c201dc202803703d610040a48153007e13440da80d9018e4aec233803901ba14b40b0807703d601042008037080a05240a9803f036a0364063836f107204e42aa81cf265d04e602084a50eed031e020846309a200ec06d80eb03ae031c09c82510c0a0a7c77e81d519dd031e020803b10a21c7c42e886110a6212c06383a500f216a422785cd06421d5c42782d3210212ac25285830fc6216c27981e9096d0526020833d08ce14b40da84631fc2056435283c1082a048c068814d0292058c0f6804b06060d7c12883d282c70344020833d08ce14b401d850f0666160c15b82ab05a2214438f885d10c2214c42588270eae1f8c1d280790b52113c27d82350872173411b869b02c6070c6c4414981a205240f68333093d07b62e1828904790526020833d08ce14b4025830306be18b409c8087053605220a6c0d100820cf401d814d03da357c8bb8332829b07cc01d8e691caa3ae40a6829f109107ce068932303e611f46c541f381a20ccc2e1823d0512012c18180ff030a1c3a0b0c1f301ba00e412481eb08ce0efc02083410a5a01dc01b81b5007607dc0fc850f03f6048c991807102762124430885302c22162038c07111bd07ee01d85c30b0a0104231812d01a210ac1b084a5221a4ccc4a441f98076160c8bb82d301a625d20fbc24908ce14b401d81e3081e160c7ad815a83e707ac23383bf01ba00e4020803b01f21704490850f05a6160a0f5c0dd07fe07ac20580f883d7037401c83ff0492119c296932301ba00e41ff824900820d0401d907d08ce14b401b81b503d6101c205858305a6033c07d81150bae07cc7658e4104563bfa0f9c2b7049e3d841188e6883e301041a0803b0c0a1b347658f03053e21ca0f5c0410682119c1d3840707aa102c07c80fb022a175c065804106824fa410982291dae) (ReplayFast.packedGroup 6 0x904020803b235a023404a8081013602946fe8f451a0602cc12c8028814b026c1208251053e0604413409b818e1812028c0f508ce142c12080f10136010401d84630a5a05d4352805100c6031405280cf8c0a3c04063c29f1d9103162ae8722814b02342dd825105461c7a040c03b1ec638ac06a8eb680c7119c296850b048200ec03182b710ba217c4248861104e13dc2a58db080c7119c285803b0c0a35746a98d61053e4a5a028c241082a0a5c092833300a2016403182b727d2354a031c04110a2217c430884b0eae0afc21f844f074a40fa028c063014a014400c8d3b1a7234f4027818280a3006c04086051ace358c0288182814b09046278c510e520adc41340818036013c23e8d6f03063552031cd2f1a46349c6258b0b1a5500e600180370082119c1a080f70072029404085990a5e031412480631c2234dc6328def1bbe37fc6e482970036013c01980b5045227aa062c4670a5e00ec8cb81290e120c340a2408188ce0202052c037000600e407b8041068200ec23380a504de099c90081290a5619140a082f9080e090411983190506012c05482dd0bc6163445380ff17d6175c9b740a9848201041a087b3271608d2052c037000600e407b80410682119c2cc852f014a04a42f091970492384469b8dff1b92101c114878d0bad0296233852f0b3200dc001803901ee01041a0803b024a050403184070e120c3c11e850d013e176c29d409f8082157c2eb862312da11549f4406980820d044b7406388ce14bc2cc80f700820d0401b803b049238446f78e2d1bfe101c14f855310c60cc4439403981ee119c28583bf0482018c03485990a5e00e404f82491c3a4ebc71485e5106d027e0928241008200ec2318453235a0d8404a8065071601d4656862280d3119c2858241077e010401d846304de099c90081290a56050417c842b06320d840348065012240c403a81ab031e32b466f406381ee119c031808184de099c094852b028a0be42f4406381ee00ec23385990a5e00e40a28125061a0b3c052403988ce14bc120812912ea465c1244003806e00ec2338003027e04f401c80630246020404f850b01a648b49fc8281061e06f407a84010b3214bc052c0770b3e092204fc4070103000c0318123027a00dc02084670102012c04280910c5a0c1c03a90310392034c28683ff01ee15cc297893c810b01040559101012902060018063024600e409e813f006e010423388f704160c14056809501020ffc28580d3051248b2040c03b08ce03dc35685990a5e01dc8d6824880c700e4001813f006e00ec233812f00c6481417f808102b20fdc3228915063248b42038085091e065a042c041007204bc01d8063240a0bfc040815922b20fdc23380370006191448a922d080e04f409f846306ca0de492484b30dfe23a40e480d90a2602fc02580ab11d618b405181030bbe1a640429191105e0a5404f856b175607345ff409f97c63082042c041275215ec42681430f2e136a040c03b00c600e409782ff0b424814231804106ca000c09e813f006e119c1848319037a02042978e4b0802034c1bc8289096646bc25d862d09ca15ec0a18c368103000c09e813f008200ec0318039025e0bfc2d08309037a0c6403984b508c60d9401b916105060a041a080d3080e0de402584bb0c5a12cc27288eb0af641bc4264063807204bc2338063010a0204295852d014a0a0c140840105c1021601c812f00c6000c09e804108ce428401f91550152029404f917d062e043493280ad078a101c04240a98082118c01f84d1000604f401b846701f2456c1ff83a30a16034c02393f909c60ae2040c039025e018c001813d027e00dc020826702b201fc1a09337049201c4040822500ee079c18b813b03921c7c42e884910c22164413815f205102061338319037a04e403b901b0276212423d808c80ff010423383ff015101de01d8e2d1bde37fc6e48c65053e06b43f34063800604f401b8467061e0c440ab82f702aa0724056852d01a6101c0238197018900e6001813d027e010401d846708c6048409282a9267a0c4417982ed012a13440de852d01ea02b403a846901ca04dc6828ced049e3322001c0d1078a033c05f80410076119c21e919f080e0f641eb803927fe2484031830f0bc21c240968249085607c4001932280c74ffc10f803b08ce08fc912830d025a1c2420a842b049207c403180031c5a37fc0738e1c800701040018f3d1eda04cc2af4003800611e47b040038082093c001855f1f11018e6f78f0f1e4e000c78e4039a7f2101c8cf80370136010401d846708c614ac72582f920160a042d08129025a098c11f9011085603640a982ab25561334272804108c6133488992cd032a3aec0e8862d0a2a15bc051803921c62f4a01cc5150ade1dfc08185dd007210ec20f81a9039609fc83240398fd611f43a987aa806f00ec01c8037036a01dc2cf80630252032403f80cf20fa034203fc039006e01dc01d859f036a018c09480c9025a168425a85130082119c231808120fa392c1ff8407018e0564900826300e60c4c13582830b0a160c02584f301ba053421585e302620d8403f915f094a02c44b087030af618b426b40c7806e01dc0408407233e0ffc01d859f20fa00e40da80630252032409680c70b420104231891502a6052406e842b06c205842c29113094a)) (q (ReplayFast.packedGroup 6 0xd04231803905ea078426480031052119c2998599081a473c025862d008500e6188830d025200540019373006e0104233846309a200e403a8b71015a04f4032823d0966057427088390cf225fa01cc04108c613441888039130a340201cc04108c613441888415000600e4212840301ee26142b340398602010423184d106220b5c20a8003006e00ec01c8cf719d2347c6868d0f053e154c1c28b7510f6053c2fb86d32006144c0f282671a2203dc1de80288073010423184d113090056001840900064dcc279922d002a11e412e401589e6000c01b80bf0482102400a88cb09fa20da00ac00309e602fc204802904820f341e584df00060054014c46708060efa00ac00300821034201833d0bae3da2001c0370082119c00180290072091417b801504de099c131851306260a0c140850d008a018c07883ff080e467c02580a90466178c16e80ff114e210c416848500a1018e233850d0a260104033806307fe101c8cf804b015208cc16e80ff114e175c6144067807635ec6b58d5d1b62353414f88770e461eec0c286c080c7119c19980c5024605141e0924d00c2100413a406180c2019c01d807120ae018c622407180820d046fe8f451ea630641f080ff0e69018e030806720ae0a7c60440618076399c75b829f1ca501161338467007f45f4901852a802b00e41228029000600dc020846708c6054c0798341007e097c030850b077e104c066834301e2011400a8333024604841b280c500ce018c00f90d480cf00ec0674063802a0104031806700e208a482b8835175230a41c48c3080e300ec66f8eb7251e394a031cf451e9a3d4c68180b71651005601d8d7b177a35ac6ae8d4d00ce0054038404580c200dc0018039007e097c06680f1005203cc233850b00760bdc29585a102a60104231803524ae018c03c84cd0a46011475d820f063213940a0849306664bc40b581871a9901e607191f5008901c66d8928f196d019e05e80b51b39018e01d8fab1eae3bd468c8f2b1b4602d49474061807600a401c82f708ce03cc01f852b0b42097c020834102a6000c01b8463080e01848f885870392471426692cd201600ec0cb9083245218b41838515014615bc26981cd08764e143f34061807200fc12f851300520104079834102a60bdc001803708ce143411980612556038c74591f5008e18b42bd8b5d00a101860208039005203cc1a08003006e119c286823300760bdc01f852b0b42054c06c8463099a018402580a9210609ec9c4810716ba177c41a88070dd216fc1a24061807200fc12f852280a301042eb8835108620b413f83a520a100fe014803901e6054c0018037008200ec2338463240a40d4346803f062e178414084d10a1a0144203804b0152138c41c818880a3119c286804108c6134403e80f102a225fc3e387d9097a0ce201cc029000600dc020803b08ce118c01c80d902a603e41ee83ff07ee0fd42859205048200fc07884d100a2048c090836503760184062808d01b602947808cfb1f59018601d8d6b1aba36c465b82571b5d0146233850b048203c419992f11b2235ac6a68d7b1b1236bc2ba81b2807300a400180370076119c01c84150246014428680610a5e392c1f783dd01e20ccc6b58db11ff235ec8238d9c80c3014401480390246049c00180370076481403083ff0666018a030c4670a1a01041a0824912ea101c119806901f6038443988d911b620ec27b808c80a300a401c8123024e000c01b803b08ce090428384f307aa0ffc8cf8e4b240a0924028932303e200ec09d824f10e6236c46f854b1ec9014638f885d10be2184424875700f2282a01cc029000600dc01d84670072090428583d507fe101c8cf8e4b240a09249918f2f049201c40e4813b05122174425804b06be1edc2428c3c807300a4028803708ce0104001803b2436021c033920500fe01841a083c30492048403880392646101c09d888f20360224031406788ce14bc20088f705c1014601b84670a1a118c02083650052000c02880610a5e392c20080f106660b8492b92f11ad635ec6cb8d3502fe015c8b7406188ce1434020803b240a01fc1a083c3049225d42038233007201e446c88db11be1d9c41d88d309ee445a028c029024200dc233850d0006010402885130a5a14bc72583f307de480c1ee80f101262df404d81011b2235ac7fc8d4d1b12180c14a40518242010401d8467240a01fc1a083c3049201c401c9323080e223c80d807d0452018a01cc0410682119c2868233126a03ea014c003006e00ec2338029025604bc99e85e1058a0724154850d05e60bb429680f5007201fc07740398082118c268809501b603ac033813704a2057403081d51df500a60018037008200ec233846300720ffc200850b067a0904078802900a20ccc092808107ee0fc42158361239a026c17a92d10096063204dc241035604140c040818006119c01b803907fe142c120840101e200a40288333008200ec231826724020b841f786ad032e10ac04a804706c201940564051848a010419e83dd1b2235746a68d891fca368a014c03907fe00dc00184670a160904078802909463532014c037000600e41ff840100a203d4233850b048203c492b8041067a0f7401d846306660494062802905c20fbc215838b06c206048e6810503fe485417e84c303ba12bc0a580908053) (ReplayFast.packedGroup 6 0x171c205940c813b470c8739014807716b47db8251007605ea04dc16d02d21c4204bd009048a3ecc0e2839b09a1025623e8f70812711cc7bd40919a820084735408d9d2a022e2388e6e811302f405d8db6810f4b242368e72810b39d42388e9e81034b1473c407fa566334a03ed2bd1c8d01ee6a48079878a013485e40779ce211bc73b406188fa018203ac097225901ae239806a80e311cc702406f804648ea035c47d1e6d01a62398f7c80cf11f42398f1480cb11f4031c47308ee3dda030c4731a0d017e3078eed02ca3f6a015c02b24a2059403d405d88e611f47b9405188fa11cc7b5404988fa3db2023c41b212d01161958b288007000c879404380064092020c415254500ee0b390ba80733f3c1ad400f8006003a01bc00306b100a61c381cf00b9005683b8fee8007000c01c8113008600e4020802906820054001803b08ce118c02284110a5e011c02492030b3e1e94205840f011600dc18682f300de38bc4b5812906c208d40a291cd00ca157c080807521c1012601480430006104412480378052119c0218003008a104429780370816103c0f18e2f01e201a407d8eff049e3d82023c02908ce010c0018045082214bc00a80370076161c20587a50a1a103c07891ad02b6092422381f101f614047b040458072046400140438052000c2338043008a099c208852a808b000c08980388087000c142803905f2044c13140398052000c233804300721044295852f05f2463201cc02908ce01141df80410682000c01b8411081e00e2022c40b0005010e001840b008200a41a08015000600dc01d8467077e011413384110a16010c207811f045a065c124809d240a46b4186831105e6472411f80af037a03c44b58075022e312425c8cde8087119c01b8003008a1044285826700520c3c2f0828b051e010c078824918863ad404692071dfd0116001840f0052119c1df80410682000c01b84110073170408781970a1600e2014c4050005005600184050006103c0018411002a000c0208467005214bc295828505f2098c0a9908f214e04a419d814102260212014c041008a00a40ab80948053011417a82fd00510116001804300520a1434685b48053092401440438076167a014c037212200a400a800308ce010c43988d90816142c45f84f50119010e8488719000500a602083411172236c44a885f008a23b200ac015008600a2022c3310a32045200ac0150bc2000c020803b012a024c178891b008a032490240458bc2119c29584872122056a014c02900820bbc15085368087005401485e1000600dc020803b08ce118c021826f0a5e0114268824905de4f34154850d058a0b0c0238127010e0d94035840b06f203c436d8ca4808f01042338015008609bc29780450bc2000c048891b02b50116020803b240a465c99e80948087005401485e100820d04001803708ce4244853900b123614343d2840b021e044c01cc22101510056208800380064dcc01c8015032a00a601d805e802b00e400a800326e600dc0208045067a012c20184090052011c02480f7012a09bc021853f244a48b42d14049808e012c01d82ef267a06bc0928066808f012c01d8121024e393c03340438006100c01c9373090e03e42048029008a012c020833d1d061664021862d02120d7c05580af0d9a4184100935523e224d2022c40d000500e6001803926e610349664039832e00e4097812d08c601041b2801500064dcc01b803b08ce10342018409067a0f0c0238045245a418409f853f06f24814133924909661ddc4748c8d028604d408483d306be1b34070825100ed01169b990ad081a1024020833d080600ec23385110152011490282670d86012411a8b5d0abe027c1a381331e7501261338041067a20dc38d896b0bae13e436c40458082103419e84090806011406b85e30e3620ac41d80e100c1011e233840307860104206833d081204bc9b9803b08c6428407c87250d1a160429f84d1245a090405480d70412062201cc01500064dcc01b8041080600e4091840d081200a4068804712421a3429f8241259a065c03340478072048c001840901a210342018015006e018c024921b010e4ccc43e80470c5a0142024c003081a4dcc96680370006005420180390246018c020846300761024014842b06c24dcc02488290326411410584af2511012620480d1081a01041a093730076019c12091f1238a14fc271920504ce20e4024821103de06241b9936d0af21eea033c0d108ce14441998051216a02a2031c40901a2103402083410076118c03184d1099a4814414853f0096090405480c10b25018e20480d1081a4dcc02082fb2436021c1318309008e064c3168051048214fc1cb85650e3e214c061875680a30344233851106662ef201cc0510006100c07b93730072098c2cc8015008200ec231840d081200a421580450b3e134426488290406139496682dd222602c41ab40518006100c07b93730072098c2cc8129008200ec2318537012a1034204802908560d849668197033201940554039825201041888039012a076c020809116fa000c01b803b08c61024014842b06c2462c0a540398622000c20180f7002a010401d846300720be417e8599081a102401480450b3a133441491cf009601d42b14045807614fc2d58e2b1bda0a7c6fe40398622000c20180f70082))) (q (q (ReplayFast.packedGroup 6 0x1ee00f831f063a01ec13182ed05ee447203dc01f08ca136403d81c701030c7c18e842a80f70c7c23284d9003e0c7488e82f3230901d618f808700ea007c18f831b063a020403d4087810e01ee0f0807b03ba47ec05381ff018901ee23282f50b36460c03d4087863e0c6c18e80910103026c043809d0102055c88e40818142077c0dc853101010276177895b0551026e18f831d03b2076c215831901330504979924a8123119400f8091000e16540ed82632309024605081c506360c7472d8e491cfa36ec02b824f005e186414b80910c02183c0bb81a102fe069c298807681230c6c18f8e7f0cca16dc04880a90a61025e14282832499024e17a82f7011d022e00f80048053489c735801f1edd00060668057017a00a4193832b000102269468ecc810f028401b8087011642dc04980888117025c040808a812f0e647e6409383fa022e0ef830d037e02261bb90a2810f0ddc0604081862e07fc03b402b813600aa03fc0110216006203dc2f5244501ae02b826880ab3eec02a80e50e59018e05081db02ae023a023c5b70c1e003435d829f0836032402340218b2a0ffc010405580663eec7db8093066900c609e861d209500b629f850e801701ec06c400580fe00140218062800b000c0468f3900d600c4002800b019a0e2401680bd00aa01341e28fe907be020202ac3890846477c0e68ca2801700c4002800700d61654005841525d2021a005c595091a01541c48355065e0d7433f864d07ba3edc04b4005819a02f41c480d7000a391c0e692a6800b01541c4800a8003001400080db2485021683090950b8d020e2db90fd0c361a8203dc0230036325a028c05100c501e620d86b71f9101de050923e80df08a4061404f896a01160218041800e018a010c4090a55002e022900c8013044c1fb8be6800f000c042808d00fa001c018805700120e1c6dc8f4b246a39ec1e28077009a0192004c19f25c9001e046807d001200c4027838706aa0cbc0038e31039e002c03c83a103c20102005c033016a43a40054007801200c4027838706aa0cbc003802107420784238806f1c710086085805708ea02f41c3815300f22f9ca088e3b07ba46748c0847909d6390c0578e3e800f0024018804f070e0d5419780070742038c0f0802100df073c020c815001d008605e871500a5001e00383dd017a0104960400780ae11d405e83872302008403d80071f8500867218d5100660084005404f86aa38cc0e7806f009e01e6085815317ce02cca08406f870e396471981cf254e39ec24a8e730066039c1aa80791fd20f74020804f99a602ac0074041839e015c1c39091048a037430c8601052e194402090a0800f197c3308fbb0c9e001a018c017006e4ac2014c00d0c8e0f7c9218027864a434200bc0371cd900260048e511cea3a5c0378be5068e005c02b802706963712013cbe5004e0d1c7328057017a16c4883860b0c9e11d41c0838908f23a9c66e8eaf08d60f440d281f5013a3aca00bc009006e3a42004c07d002e0024014805700ea022c5ef819f178100a60188057070e39bc6dc83e1212648e47e285af00260044320841506ce182c89784bf2095002e1c380528013005c014804f25da038402b8387011602d4004800b19b202f4668404f82a6013c976405380ae441c19189e6809f015c1c3802701160d1c19a80b513e219041b5864f25461054095813d18de02f46334029802e2f6471980291ce1005e01b8e6d1d1a2f740138017068e014c66b80891b7a02ec1f08b3721560d2c1e283c90c86013c6a185d518da04f406880fd01d2051c0414053871a014c05b863e811300dc7368bdd068e3a340448099016f02f472e409982a62f741a38017004e020a044c3dd07be42447498e37048a09840e786a3070214a2041c337205e190c0278fdf18da0edc1dd83c9082a17f46a140758112397c05c8dbe8017074c1a3833505d619040d385c500ea14c2004c00b0012026405e8bd718ce020c668409997be31bc66c8083868e02641c681d3010502d605a8e5f016e34f2073d08b1cdd0396122845a81c700b40198ccc81c300b40138b98816b02d405e8d4481bb073c7d94031804e00c45e040db9fce181a031c0631d01005620d8015212d024e248817c8073007401c407b879201ea02fc05f003e3a5203bc09300ed01a696380691cf1036673d801d18f1035e9618e7a80e311f403840d5a56239b2037ce75002e2f92009c06f0025006600c805b014a314a032d07b00ca3a72066d2d7019a3cda067c09300d71174237806a812711ec23e8092819b11cc72c40c987021542063d2c126ad01161928044814b008c9344011850e0042051c48925c5022e00b872080d711e4738406388e239aa01dc1c50075017e045801f8006007a01dc2970145007e02e803b08e6007c0118d8308f6018c24c8f7a807711cc052806b017a11f478a805700863dac01991c70076017c333847b00c63df47bc8f7b009a15dc1e2909d13c90316298923e80bf16b42db8fb700bd02760d382970139030e0b8819d043502ce1ee82450165030609e927e81670e1c0e78b0c8163042c5f340af882a4ba2056c5b7217617ec1d4817302e102ae19784b5071a07841d088148153412c8e480a9082a0bec1dc80ed078a4182054c5c7213e412a052c037012b11cc04a40a3891a16547e38b58813f) (ReplayFast.packedGroup 5 0x194c2d8803108ea00b4756801500a100c600980571cf639cc14f8078805f0004032402d819a02f401285ad000a067c02a8440805700dc01540298066008602180508027019c03e400b8016008c6c640118026008c008401f804a05e2003c1c10003010c0018547000200a40444001818e007c00380cd00be000473880cf009a13a41e2802d004201a2016c0bd0c0e147432f400188e2007c0038033006e39847478e4d017a015c0008ea30b2a00b463880230012351c0098be107921a540298347241218f4196402d807202bc0674023813e008c016904b058200c2011c003004600b4897842b06ea0192016c023225e00b4214802f06ed00b6021809f007a412c152802d000a00fc042804d209100fe82582a5007e0f6411f403f80460c5c0048190805b00f482582a7054a04f409580230006016405f90d902a6003c18c90692016119421e840704d6046c1448e4b0d9a23543fd87690f9e1cdc4458433057600b201ec13d0046022c86c906907b2033a015c09501a9008e0158037013e008c017c499019d00b601e90588047008c917402b8006027c1648031006e10aa011c377027a01b4103912e8013003c063802d00560024011402d8056008c08980a1249a450c20080f9005a024c132402d82220a0c07c402b800a0c7c02e80cd00ce018405e802a8047008c016802f000a01c4011802d0a820c5c1878465007e14bc08e8e4b235e46a4067403f804600b42a0802f000a119414082850506012c01f84070802143c0698329008100fe232803e808320f43c180df0e3900be232802f012e14bc20083e8805f0a44149924c805b0c7c18d83fd04ce00b4027802d063e099c3d4831f06360ff4039402da6460c7c133831b07fa00b403a8f471d12093c0248856805b0c7c3dc4023863e0c6c01683fd04ce010403193230f7200bc18d831d017601d47a38e891f2a3db47c2824f00464aa4791407587c2215c12780ca80c70c7c016826706360ff4027806300e701cc3e28dba80e70f7c42b82510cd9018e18f87a8809f0c7c18d825910ae0f941f187b480930c7c990881906360f8402440418116028400f831b009e055c04781db0081013e045801f009e06e4031831d06ee131a031c08b003e013c18c820500ee0464926404f814201cc18f831b063a0164851924b0a62050403b804100c6013c18c820d06ee497424980a3217a1bec8ff88c6805b119418d831d00ea01ec00280a11f9a023c0ab8263230a00b42ca8398805b0204016407b80ea119400f807b01423f34047815704c602048c2802d81324c0c040846508c20c7418c803100ee08f410290a324ba0ddc257802d0b05)) (q (ReplayFast.packedGroup 4 0xa406680130002002c02b80bd000a0a7c035816d01050016000802f08fa001464b400b80020334009802f000a015c003847d00160a7c64b400b819a004c00080bd02de020a003c029018d001600980c700ae00140148013019a0004063801b017a020c109816722d9001600980c700ae00a400980cd018e000400d81ad017a02b2000cf39000602340028001002d001601b92b10003004c0008057000a001c01080cd017a00cc013902e800f033405e804325720142002c001008a00141ee90a500a20f84003801d0022002405280b118b5001e009804500020f740668005214a014401980bd00ae00bc2388065008e3a92000c013002a011402b80cd017a001402180510066001c00685b30b5a194c7e88fb700020f741f083df1b7239e48488245255208740be803b1cf500060098057001a199c5a88b4f1fde1ad48179187082e10641c18e7b08be00043248fe3069d001e0098355002a2f640218051001231a4066805b001e00940058db9049e001a005c013000a002400c800f00b631a41aa815328220914003d055001600040038e7306fa0db40d887f0804b00141ee83e11b7201fc5f340158026009401a804500ae033405e8005002216b40178015008e010c73d8051033e01546e54015802600bc02b8025019a02f401a8011001a) (q (ReplayFast.packedGroup 1 0x11cc23e8f730056001c009800108fa001402b8009005e031c0668001002602f40118011010616dc14f85fb0c02186c6128d8d030a01bc00f4005818e) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32758 : (runProg 6 (evenMask 217) (s32758,get4 s32758 0) p32758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h85 h89 h98 h108 h110 h111 h115 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s32758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1235 96),Z5315,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R Z6818 u85 85) u89 89),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3505,(R Z7353 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z320,Z4556,Z320,Z320⟩,⟨(R u96 Z1440 96),Z5472,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2646,(R Z6966 u83 83),Z2646,Z2646⟩,⟨Z3758,(R (R Z7533 u82 82) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z586,Z4741,Z586,Z586⟩,⟨Z1624,Z5732,Z1624,Z1624⟩,⟨Z2973,(R Z7124 u89 89),Z2973,Z2973⟩,⟨Z4038,(R Z7631 u83 83),Z4038,Z4038⟩⟩,⟨⟨Z990,Z4997,Z990,Z990⟩,⟨Z1977,Z6701,Z1977,Z1977⟩,⟨(R Z3206 u128 128),(R Z7250 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩,⟨Z4202,(R Z7768 u98 98),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4410,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,Z5354,Z1309,Z1309⟩,⟨(R Z2319 u13 13),(R Z6843 u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3566,(R Z7386 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z380,Z4596,Z380,Z380⟩,⟨(R Z1489 u13 13),Z5514,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2754,Z7029,Z2754,Z2754⟩,⟨Z3852,(R (R Z7554 u82 82) u116 116),Z3852,Z3852⟩⟩,⟨⟨(R u77 Z647 77),Z4828,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1723,(R Z5987 u89 89),Z1723,Z1723⟩,⟨Z3028,Z7170,Z3028,Z3028⟩,⟨Z4076,(R Z7655 u85 85),Z4076,Z4076⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5078,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z2029 u111 111),(R Z6738 u98 98),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7279 u116 116),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,⟨Z4242,Z7828,Z4242,Z4242⟩⟩⟩,⟨⟨⟨Z185,Z4454,Z185,Z185⟩,⟨(R (R Z1357 u82 82) u89 89),Z5385,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2402 48),Z6878,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3645,(R (R Z7499 u82 82) u83 83),Z3645,Z3645⟩⟩,⟨⟨Z471,Z4652,Z471,Z471⟩,⟨(R u96 Z1546 96),Z5618,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2821,(R Z7057 u89 89),Z2821,Z2821⟩,⟨Z3875,(R (R Z7580 u83 83) u89 89),Z3875,Z3875⟩⟩,⟨⟨(R u77 Z705 77),Z4937,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6225,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u108 Z3088 108),(R Z7206 u82 82),(R u108 Z3088 108),(R u108 Z3088 108)⟩,⟨Z4116,(R (R Z7699 u89 89) u116 116),Z4116,Z4116⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5127,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2134 u73 73),(R Z6765 u82 82),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3337,(R (R Z7314 u82 82) u116 116),Z3337,Z3337⟩,Z4276⟩⟩,⟨⟨⟨Z267,Z4510,Z267,Z267⟩,⟨Z1405,Z5437,Z1405,Z1405⟩,⟨(R u113 Z2516 113),Z6923,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3701,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3701,Z3701⟩⟩,⟨⟨Z522,Z4692,Z522,Z522⟩,⟨(R u32 Z1577 32),Z5666,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7093 u82 82),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,⟨Z3986,(R (R Z7599 u83 83) u116 116),Z3986,Z3986⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4965,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1920 u69 69),(R Z6395 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3152,(R Z7226 u83 83),Z3152,Z3152⟩,⟨Z4160,(R Z7730 u89 89),Z4160,Z4160⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5176,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2204,(R (R Z6800 u82 82) u116 116),Z2204,Z2204⟩,⟨Z3437,(R Z7331 u83 83),Z3437,Z3437⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4372,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1242 96),Z5326,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6826 u85 85),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3519,(R Z7360 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z335,Z4566,Z335,Z335⟩,⟨(R u96 Z1450 96),Z5480,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2712 113),(R Z6974 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3762,(R Z7537 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R Z591 u44 44),Z4786,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1639 32),Z5746,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2991,(R Z7133 u98 98),Z2991,Z2991⟩,⟨Z4052,(R (R Z7638 u85 85) u89 89),Z4052,Z4052⟩⟩,⟨⟨Z999,Z5011,Z999,Z999⟩,⟨Z1990,(R Z6717 u82 82),Z1990,Z1990⟩,⟨Z3211,(R Z7254 u98 98),Z3211,Z3211⟩,⟨Z4212,Z7780,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4424,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1315,Z5363,Z1315,Z1315⟩,⟨(R u77 Z2341 77),Z6853,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3591,Z7395,Z3591,Z3591⟩⟩,⟨⟨(R Z400 u80 80),Z4610,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5587,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2776,(R Z7039 u82 82),Z2776,Z2776⟩,⟨Z3859,(R Z7558 u82 82),Z3859,Z3859⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4862,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u50 Z1731 50),(R Z6045 u82 82),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z3044,(R Z7177 u89 89),Z3044,Z3044⟩,⟨Z4084,(R (R Z7673 u85 85) u116 116),Z4084,Z4084⟩⟩,⟨⟨Z1096,Z5087,Z1096,Z1096⟩,⟨(R u48 Z2039 48),Z6745,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7285,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨Z4252,(R Z7838 u116 116),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4470,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1368,Z5402,Z1368,Z1368⟩,⟨(R u48 Z2406 48),Z6898,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3656,(R (R Z7503 u82 82) u85 85),Z3656,Z3656⟩⟩,⟨⟨Z497,Z4662,Z497,Z497⟩,⟨(R u96 Z1556 96),Z5636,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2834 u115 115),Z7066,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3880,(R (R Z7585 u83 83) u89 89),Z3880,Z3880⟩⟩,⟨⟨(R Z745 u13 13),Z4942,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1828,(R (R Z6355 u82 82) u85 85),Z1828,Z1828⟩,⟨Z3108,(R Z7210 u82 82),Z3108,Z3108⟩,⟨Z4124,(R Z7707 u89 89),Z4124,Z4124⟩⟩,⟨⟨Z1151,Z5137,Z1151,Z1151⟩,⟨Z2145,(R Z6769 u98 98),Z2145,Z2145⟩,⟨Z3393,(R Z7318 u82 82),Z3393,Z3393⟩,Z4286⟩⟩,⟨⟨⟨Z293,Z4520,Z293,Z293⟩,⟨(R (R Z1412 u83 83) u89 89),Z5444,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u113 Z2520 113),(R (R Z6949 u82 82) u98 98),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3707,(R (R Z7520 u82 82) u89 89),Z3707,Z3707⟩⟩,⟨⟨Z534,Z4714,Z534,Z534⟩,⟨(R u32 Z1581 32),Z5673,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2924 113),(R Z7103 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3998,(R Z7608 u83 83),Z3998,Z3998⟩⟩,⟨⟨(R u50 Z899 50),Z4979,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1930,(R Z6433 u83 83),Z1930,Z1930⟩,⟨Z3158,(R Z7231 u85 85),Z3158,Z3158⟩,⟨Z4168,(R Z7734 u98 98),Z4168,Z4168⟩⟩,⟨⟨(R u32 Z1203 32),Z5200,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2212 u44 44),(R Z6804 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3454,(R (R Z7337 u85 85) u116 116),Z3454,Z3454⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4386,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1250,Z5342,Z1250,Z1250⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6832 u89 89),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3525,Z7368,Z3525,Z3525⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4574,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5492,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2724 113),(R Z6989 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3823,(R Z7542 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z599,Z4792,Z599,Z599⟩,⟨(R u96 Z1645 96),Z5768,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2997 u114 114),Z7154,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4060,(R (R Z7643 u85 85) u98 98),Z4060,Z4060⟩⟩,⟨⟨Z1015,Z5016,Z1015,Z1015⟩,⟨Z2015,(R Z6725 u116 116),Z2015,Z2015⟩,⟨Z3235,Z7262,Z3235,Z3235⟩,⟨Z4220,Z7792,Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5374,Z1327,Z1327⟩,⟨(R u48 Z2351 48),Z6860,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3615,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4622,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1522 32),Z5592,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2783 u114 114),Z7046,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3863,(R Z7562 u82 82),Z3863,Z3863⟩⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨Z1770,(R Z6127 u89 89),Z1770,Z1770⟩,⟨(R Z3050 u115 115),Z7181,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4094,(R Z7685 u85 85),Z4094,Z4094⟩⟩,⟨⟨Z1105,Z5095,Z1105,Z1105⟩,⟨(R u48 Z2048 48),(R Z6751 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3321,Z7291,Z3321,Z3321⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4482,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1375,Z5416,Z1375,Z1375⟩,⟨(R u48 Z2410 48),(R Z6906 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3668,(R (R Z7508 u82 82) u85 85),Z3668,Z3668⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4672,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),Z5646,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2839 u115 115),(R (R Z7084 u82 82) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3884,(R (R Z7590 u83 83) u98 98),Z3884,Z3884⟩⟩,⟨⟨Z749,Z4946,Z749,Z749⟩,⟨(R u108 Z1853 108),(R (R Z6363 u82 82) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7214 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4134,(R Z7713 u89 89),Z4134,Z4134⟩⟩,⟨⟨Z1163,Z5150,Z1163,Z1163⟩,⟨(R Z2159 u44 44),Z6777,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3399,(R Z7323 u83 83),Z3399,Z3399⟩,Z4294⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4528,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5453,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R (R Z6953 u82 82) u116 116),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,⟨Z3719,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z545,Z4730,Z545,Z545⟩,⟨(R u96 Z1601 96),Z5692,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2936 113),(R (R Z7107 u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4010,(R (R Z7618 u83 83) u116 116),Z4010,Z4010⟩⟩,⟨⟨(R Z904 u17 17),Z4984,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1946,(R Z6541 u98 98),Z1946,Z1946⟩,⟨Z3181,(R Z7239 u89 89),Z3181,Z3181⟩,⟨Z4184,(R (R Z7742 u98 98) u116 116),Z4184,Z4184⟩⟩,⟨⟨(R u32 Z1212 32),Z5236,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u108 Z2219 108),(R Z6809 u83 83),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3462,(R (R Z7343 u89 89) u98 98),Z3462,Z3462⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4396,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5347,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2306,(R Z6836 u89 89),Z2306,Z2306⟩,⟨Z3559,Z7378,Z3559,Z3559⟩⟩,⟨⟨Z354,Z4586,Z354,Z354⟩,⟨Z1471,Z5502,Z1471,Z1471⟩,⟨Z2748,Z7004,Z2748,Z2748⟩,⟨Z3829,(R Z7549 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u108 Z606 108),Z4803,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5800,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3009,(R Z7160 u116 116),Z3009,Z3009⟩,⟨Z4068,(R (R Z7648 u85 85) u98 98),Z4068,Z4068⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5036,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6734 u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3252,Z7273,Z3252,Z3252⟩,⟨Z4230,Z7815,Z4230,Z4230⟩⟩⟩,⟨⟨⟨Z159,Z4444,Z159,Z159⟩,⟨Z1349,Z5381,Z1349,Z1349⟩,⟨(R u48 Z2361 48),(R Z6870 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3619,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z420 1),Z4642,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1532 32),Z5607,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2796,Z7051,Z2796,Z2796⟩,⟨Z3870,(R Z7566 u82 82),Z3870,Z3870⟩⟩,⟨⟨(R Z695 u13 13),Z4917,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6193 u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R Z3075 u44 44),(R (R Z7202 u82 82) u83 83),(R Z3075 u44 44),(R Z3075 u44 44)⟩,⟨Z4102,(R (R Z7692 u89 89) u98 98),Z4102,Z4102⟩⟩,⟨⟨Z1137,Z5118,Z1137,Z1137⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6758 u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3327,(R (R Z7310 u82 82) u98 98),Z3327,Z3327⟩,Z4268⟩⟩,⟨⟨⟨Z247,Z4494,Z247,Z247⟩,⟨Z1380,Z5432,Z1380,Z1380⟩,⟨(R u48 Z2460 48),Z6915,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3684,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3684,Z3684⟩⟩,⟨⟨Z512,Z4682,Z512,Z512⟩,⟨(R u32 Z1573 32),Z5657,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2865,(R Z7088 u82 82),Z2865,Z2865⟩,⟨Z3976,(R (R Z7595 u83 83) u98 98),Z3976,Z3976⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4956,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6381 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3137,(R (R Z7221 u83 83) u116 116),Z3137,Z3137⟩,⟨Z4150,(R (R Z7721 u89 89) u116 116),Z4150,Z4150⟩⟩,⟨⟨Z1184,Z5163,Z1184,Z1184⟩,⟨(R u108 Z2178 108),(R (R Z6796 u82 82) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3432,(R Z7327 u83 83),Z3432,Z3432⟩,Z4310⟩⟩,⟨⟨⟨Z310,Z4546,Z310,Z310⟩,⟨(R u32 Z1426 32),Z5464,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6958 u82 82),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3737,(R (R Z7529 u82 82) u98 98),Z3737,Z3737⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4737,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z5711,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u50 Z2961 50),(R Z7115 u85 85),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z4022,(R Z7625 u83 83),Z4022,Z4022⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4992,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R Z6577 u116 116),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3191,(R Z7244 u89 89),Z3191,Z3191⟩,⟨Z4194,(R (R Z7755 u98 98) u116 116),Z4194,Z4194⟩⟩,⟨⟨(R u32 Z1219 32),Z5248,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2231,(R Z6814 u83 83),Z2231,Z2231⟩,⟨Z3467,(R (R Z7347 u89 89) u116 116),Z3467,Z3467⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4362,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1236 96),Z5317,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z6819 u85 85) u98 98),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3506,(R Z7355 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z323,Z4558,Z323,Z323⟩,⟨(R u96 Z1444 96),Z5474,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2647,(R Z6969 u83 83),Z2647,Z2647⟩,⟨Z3759,(R Z7534 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R Z587 u44 44),Z4742,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1630 32),Z5737,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2984,(R Z7125 u89 89),Z2984,Z2984⟩,⟨Z4042,(R Z7632 u83 83),Z4042,Z4042⟩⟩,⟨⟨Z991,Z5001,Z991,Z991⟩,⟨Z1978,Z6703,Z1978,Z1978⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7251 u98 98) u116 116),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,⟨Z4204,Z7773,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4414,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,Z5356,Z1310,Z1310⟩,⟨Z2338,(R Z6844 u98 98),Z2338,Z2338⟩,⟨Z3572,Z7392,Z3572,Z3572⟩⟩,⟨⟨Z382,Z4598,Z382,Z382⟩,⟨(R Z1490 u13 13),Z5522,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2762,Z7030,Z2762,Z2762⟩,⟨Z3854,(R (R Z7555 u82 82) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u77 Z648 77),Z4839,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u50 Z1724 50),(R Z6005 u116 116),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z3029,(R Z7174 u82 82),Z3029,Z3029⟩,⟨Z4078,(R Z7658 u85 85),Z4078,Z4078⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5079,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u48 Z2032 48),Z6739,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7280 u116 116),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,⟨Z4246,Z7830,Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z186,Z4458,Z186,Z186⟩,⟨(R (R Z1358 u82 82) u89 89),Z5389,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2403 48),Z6881,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3647,(R (R Z7500 u82 82) u83 83),Z3647,Z3647⟩⟩,⟨⟨Z472,Z4654,Z472,Z472⟩,⟨(R u96 Z1547 96),Z5619,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2822,Z7059,Z2822,Z2822⟩,⟨Z3876,(R (R Z7581 u83 83) u89 89),Z3876,Z3876⟩⟩,⟨⟨Z714,Z4938,Z714,Z714⟩,⟨Z1818,(R Z6255 u98 98),Z1818,Z1818⟩,⟨(R u108 Z3094 108),(R Z7207 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩,⟨Z4118,(R Z7701 u89 89),Z4118,Z4118⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5128,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2135 u73 73),(R Z6766 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3339,(R Z7315 u82 82),Z3339,Z3339⟩,Z4278⟩⟩,⟨⟨⟨Z287,Z4514,Z287,Z287⟩,⟨(R (R Z1407 u83 83) u89 89),Z5440,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 Z2517 113),Z6925,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3703,(R (R Z7517 u82 82) u89 89),Z3703,Z3703⟩⟩,⟨⟨Z529,Z4698,Z529,Z529⟩,⟨(R u32 Z1578 32),Z5667,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R Z7096 u83 83) u89 89),(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩,⟨Z3988,(R Z7601 u83 83),Z3988,Z3988⟩⟩,⟨⟨Z894,Z4967,Z894,Z894⟩,⟨(R Z1922 u69 69),(R Z6397 u82 82),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3153,(R (R Z7227 u85 85) u89 89),Z3153,Z3153⟩,⟨Z4162,(R Z7731 u89 89),Z4162,Z4162⟩⟩,⟨⟨(R Z1199 u83 83),Z5177,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2205,(R Z6801 u82 82),Z2205,Z2205⟩,⟨Z3439,(R (R Z7332 u85 85) u89 89),Z3439,Z3439⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4374,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1244 96),Z5330,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z6827 u85 85),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3521,Z7363,Z3521,Z3521⟩⟩,⟨⟨Z336,Z4568,Z336,Z336⟩,⟨(R u96 Z1451 96),Z5488,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2713 113),(R Z6977 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3763,(R Z7538 u82 82),Z3763,Z3763⟩⟩,⟨⟨Z593,Z4789,Z593,Z593⟩,⟨(R u32 Z1642 32),Z5757,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2993 u114 114),(R Z7135 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4054,(R (R Z7639 u85 85) u89 89),Z4054,Z4054⟩⟩,⟨⟨Z1005,Z5012,Z1005,Z1005⟩,⟨Z1993,(R Z6718 u83 83),Z1993,Z1993⟩,⟨Z3223,(R Z7255 u98 98),Z3223,Z3223⟩,⟨Z4214,(R Z7782 u116 116),Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4426,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,Z5367,Z1316,Z1316⟩,⟨(R (R Z2342 u110 110) u111 111),Z6854,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3595,Z7396,Z3595,Z3595⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4614,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1519,Z5588,Z1519,Z1519⟩,⟨Z2780,(R Z7040 u83 83),Z2780,Z2780⟩,⟨Z3860,(R Z7559 u82 82),Z3860,Z3860⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4867,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u50 Z1732 50),Z6065,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z3046 u115 115),(R Z7178 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4086,(R (R Z7675 u85 85) u116 116),Z4086,Z4086⟩⟩,⟨⟨Z1100,Z5090,Z1100,Z1100⟩,⟨(R u48 Z2041 48),Z6747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7287,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨Z4254,(R Z7841 u116 116),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4474,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1369,Z5403,Z1369,Z1369⟩,⟨(R u48 Z2407 48),Z6901,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3660,(R (R Z7504 u82 82) u85 85),Z3660,Z3660⟩⟩,⟨⟨Z498,Z4666,Z498,Z498⟩,⟨(R u96 Z1557 96),Z5637,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2835 u115 115),Z7067,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3881,(R (R Z7586 u83 83) u89 89),Z3881,Z3881⟩⟩,⟨⟨(R Z746 u13 13),Z4943,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1834,(R (R Z6357 u82 82) u89 89),Z1834,Z1834⟩,⟨Z3109,(R Z7211 u82 82),Z3109,Z3109⟩,⟨Z4126,(R Z7708 u89 89),Z4126,Z4126⟩⟩,⟨⟨Z1159,Z5138,Z1159,Z1159⟩,⟨Z2146,Z6770,Z2146,Z2146⟩,⟨Z3394,(R Z7319 u82 82),Z3394,Z3394⟩,Z4288⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4522,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1413,Z5445,Z1413,Z1413⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6950 u82 82),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3708,(R (R Z7522 u82 82) u98 98),Z3708,Z3708⟩⟩,⟨⟨Z536,Z4718,Z536,Z536⟩,⟨(R u32 Z1582 32),Z5674,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2927 113),(R Z7104 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4002,(R Z7610 u83 83),Z4002,Z4002⟩⟩,⟨⟨(R u50 Z901 50),Z4980,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1931,(R (R Z6453 u85 85) u98 98),Z1931,Z1931⟩,⟨Z3163,(R Z7235 u85 85),Z3163,Z3163⟩,⟨Z4174,(R (R Z7735 u98 98) u116 116),Z4174,Z4174⟩⟩,⟨⟨(R u32 Z1206 32),Z5202,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2214 u44 44),(R Z6805 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3455,(R Z7339 u85 85),Z3455,Z3455⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1255,Z5343,Z1255,Z1255⟩,⟨(R u108 Z2292 108),(R (R Z6833 u89 89) u116 116),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3540,Z7369,Z3540,Z3540⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4578,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5493,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2734,(R Z6990 u89 89),Z2734,Z2734⟩,⟨Z3824,(R Z7544 u82 82),Z3824,Z3824⟩⟩,⟨⟨(R u108 Z600 108),Z4793,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1648 96),Z5773,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2999,Z7155,Z2999,Z2999⟩,⟨Z4062,(R (R Z7645 u85 85) u98 98),Z4062,Z4062⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5020,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2016,Z6726,Z2016,Z2016⟩,⟨Z3236,Z7263,Z3236,Z3236⟩,⟨Z4222,Z7794,Z4222,Z4222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,Z5375,Z1328,Z1328⟩,⟨(R u48 Z2352 48),(R Z6863 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3616,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z408 1),Z4626,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1523 32),Z5597,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2785 u114 114),(R Z7047 u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3864,(R Z7563 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R Z692 u13 13),Z4913,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6153,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z3051 u115 115),Z7184,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4096,(R (R Z7688 u89 89) u98 98),Z4096,Z4096⟩⟩,⟨⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R u48 Z2050 48),(R Z6753 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3323,(R (R Z7307 u82 82) u83 83),Z3323,Z3323⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4486,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨(R u48 Z2411 48),(R Z6907 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3670,(R (R Z7509 u82 82) u85 85),Z3670,Z3670⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4674,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1561 96),Z5653,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2840,(R (R Z7085 u82 82) u98 98),Z2840,Z2840⟩,⟨Z3885,(R (R (R Z7591 u83 83) u98 98) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u77 Z761 77),Z4951,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6365 u82 82),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z3132,(R (R Z7216 u83 83) u89 89),Z3132,Z3132⟩,⟨Z4136,(R Z7715 u89 89),Z4136,Z4136⟩⟩,⟨⟨Z1164,Z5156,Z1164,Z1164⟩,⟨(R Z2162 u44 44),(R (R Z6793 u82 82) u83 83),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3424,(R Z7324 u83 83),Z3424,Z3424⟩,Z4298⟩⟩,⟨⟨⟨Z300,Z4530,Z300,Z300⟩,⟨(R u32 Z1420 32),Z5454,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6954 u82 82),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3722,(R (R Z7526 u82 82) u98 98),Z3722,Z3722⟩⟩,⟨⟨Z557,Z4733,Z557,Z557⟩,⟨(R u96 Z1602 96),Z5693,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2946,(R (R Z7108 u85 85) u98 98),Z2946,Z2946⟩,⟨Z4012,(R (R Z7619 u83 83) u116 116),Z4012,Z4012⟩⟩,⟨⟨Z941,Z4985,Z941,Z941⟩,⟨Z1950,(R Z6543 u98 98),Z1950,Z1950⟩,⟨Z3182,(R Z7241 u89 89),Z3182,Z3182⟩,⟨Z4186,(R (R Z7748 u98 98) u116 116),Z4186,Z4186⟩⟩,⟨⟨(R u32 Z1215 32),Z5237,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u108 Z2223 108),(R Z6810 u83 83),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3463,(R Z7344 u89 89),Z3463,Z3463⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4398,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5351,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2312,(R Z6837 u89 89),Z2312,Z2312⟩,⟨Z3560,Z7380,Z3560,Z3560⟩⟩,⟨⟨Z377,Z4588,Z377,Z377⟩,⟨Z1475,Z5506,Z1475,Z1475⟩,⟨Z2749,Z7011,Z2749,Z2749⟩,⟨Z3830,(R Z7550 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u108 Z607 108),Z4816,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5801,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3018,(R Z7161 u116 116),Z3018,Z3018⟩,⟨Z4070,(R (R Z7649 u85 85) u98 98),Z4070,Z4070⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5041,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6735 u83 83),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3255,Z7274,Z3255,Z3255⟩,⟨Z4232,(R Z7819 u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z160,Z4446,Z160,Z160⟩,⟨Z1352,Z5382,Z1352,Z1352⟩,⟨(R u48 Z2362 48),(R Z6871 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3620,(R (R Z7496 u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z421 1),Z4644,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1533 32),Z5610,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2797,(R Z7054 u82 82),Z2797,Z2797⟩,⟨Z3872,(R (R (R Z7568 u83 83) u85 85) u98 98),Z3872,Z3872⟩⟩,⟨⟨Z697,Z4920,Z697,Z697⟩,⟨(R Z1812 u115 115),Z6205,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z3077 u44 44),(R (R Z7203 u82 82) u85 85),(R Z3077 u44 44),(R Z3077 u44 44)⟩,⟨Z4106,(R (R Z7694 u89 89) u98 98),Z4106,Z4106⟩⟩,⟨⟨Z1141,Z5120,Z1141,Z1141⟩,⟨(R (R Z2109 u33 33) u57 57),Z6760,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3328,(R Z7311 u82 82),Z3328,Z3328⟩,Z4270⟩⟩,⟨⟨⟨Z261,Z4498,Z261,Z261⟩,⟨Z1383,Z5433,Z1383,Z1383⟩,⟨(R u48 Z2464 48),(R Z6918 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3686,(R (R Z7513 u82 82) u89 89),Z3686,Z3686⟩⟩,⟨⟨Z516,Z4686,Z516,Z516⟩,⟨(R u32 Z1574 32),Z5658,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2866,(R (R Z7089 u82 82) u116 116),Z2866,Z2866⟩,⟨Z3978,(R (R Z7596 u83 83) u98 98),Z3978,Z3978⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4957,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6385 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3138,(R Z7223 u83 83),Z3138,Z3138⟩,⟨Z4152,(R Z7724 u89 89),Z4152,Z4152⟩⟩,⟨⟨Z1194,Z5164,Z1194,Z1194⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6797 u82 82),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3433,(R Z7328 u83 83),Z3433,Z3433⟩,Z4314⟩⟩,⟨⟨⟨Z314,Z4550,Z314,Z314⟩,⟨(R u32 Z1430 32),Z5466,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6960 u83 83) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3739,(R (R Z7530 u82 82) u98 98),Z3739,Z3739⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4738,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z5716,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2962,(R Z7117 u85 85),Z2962,Z2962⟩,⟨Z4024,(R Z7627 u83 83),Z4024,Z4024⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4993,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6593,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3193,(R Z7245 u89 89),Z3193,Z3193⟩,⟨Z4196,(R (R Z7756 u98 98) u116 116),Z4196,Z4196⟩⟩,⟨⟨(R u32 Z1221 32),Z5249,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2235,(R Z6815 u83 83),Z2235,Z2235⟩,⟨Z3495,(R Z7349 u89 89),Z3495,Z3495⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1238 96),Z5320,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z6820 u85 85),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3512,(R (R Z7356 u98 98) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z326,Z4562,Z326,Z326⟩,⟨(R u96 Z1445 96),Z5475,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2648,(R (R Z6972 u85 85) u98 98),Z2648,Z2648⟩,⟨Z3760,(R Z7535 u82 82),Z3760,Z3760⟩⟩,⟨⟨(R Z588 u44 44),Z4744,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1634 32),Z5738,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2985,(R Z7126 u89 89),Z2985,Z2985⟩,⟨Z4046,(R (R Z7634 u85 85) u89 89),Z4046,Z4046⟩⟩,⟨⟨Z992,Z5005,Z992,Z992⟩,⟨Z1988,Z6714,Z1988,Z1988⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7252 u98 98),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,⟨Z4206,Z7774,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,Z5357,Z1311,Z1311⟩,⟨(R u77 Z2339 77),(R Z6847 u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3575,Z7393,Z3575,Z3575⟩⟩,⟨⟨Z385,Z4600,Z385,Z385⟩,⟨(R u77 Z1502 77),Z5544,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2774,Z7034,Z2774,Z2774⟩,⟨Z3855,(R (R Z7556 u82 82) u116 116),Z3855,Z3855⟩⟩,⟨⟨(R u77 Z654 77),Z4840,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u50 Z1726 50),Z6023,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z3032,(R Z7175 u83 83),Z3032,Z3032⟩,⟨Z4080,(R Z7670 u85 85),Z4080,Z4080⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5081,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R Z6742 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7281 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨Z4248,Z7832,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4462,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1360,Z5397,Z1360,Z1360⟩,⟨(R u48 Z2404 48),Z6882,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3649,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3649,Z3649⟩⟩,⟨⟨Z475,Z4658,Z475,Z475⟩,⟨(R u96 Z1548 96),Z5624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2823,Z7061,Z2823,Z2823⟩,⟨Z3878,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4939,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1821,(R Z6269 u116 116),Z1821,Z1821⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7208 u82 82),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,⟨Z4120,(R Z7702 u89 89),Z4120,Z4120⟩⟩,⟨⟨Z1148,Z5129,Z1148,Z1148⟩,⟨Z2136,(R Z6767 u85 85),Z2136,Z2136⟩,⟨Z3385,(R Z7316 u82 82),Z3385,Z3385⟩,Z4280⟩⟩,⟨⟨⟨Z288,Z4516,Z288,Z288⟩,⟨(R (R Z1408 u83 83) u89 89),Z5441,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u113 Z2518 113),Z6930,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3704,(R (R Z7518 u82 82) u89 89),Z3704,Z3704⟩⟩,⟨⟨Z531,Z4706,Z531,Z531⟩,⟨(R u32 Z1579 32),Z5671,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R Z7097 u83 83) u98 98),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,⟨Z3990,(R Z7603 u83 83),Z3990,Z3990⟩⟩,⟨⟨(R u50 Z896 50),Z4969,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1923 u69 69),(R (R Z6405 u83 83) u89 89),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3156,(R (R Z7228 u85 85) u98 98),Z3156,Z3156⟩,⟨Z4164,(R Z7732 u89 89),Z4164,Z4164⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5194,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2209,(R Z6802 u82 82),Z2209,Z2209⟩,⟨Z3451,(R Z7334 u85 85),Z3451,Z3451⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4378,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1245 96),Z5331,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z6829 u89 89) u98 98),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3522,(R Z7364 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z346,Z4570,Z346,Z346⟩,⟨(R u96 Z1452 96),Z5489,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2718 113),(R Z6981 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3764,(R Z7539 u82 82),Z3764,Z3764⟩⟩,⟨⟨Z594,Z4790,Z594,Z594⟩,⟨(R u96 Z1643 96),Z5759,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2994 u114 114),Z7141,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4056,(R (R Z7640 u85 85) u89 89),Z4056,Z4056⟩⟩,⟨⟨Z1008,Z5014,Z1008,Z1008⟩,⟨Z1996,(R Z6720 u89 89),Z1996,Z1996⟩,⟨Z3233,(R Z7256 u98 98),Z3233,Z3233⟩,⟨Z4216,(R Z7783 u116 116),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4430,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z5372,Z1317,Z1317⟩,⟨(R u48 Z2349 48),(R Z6857 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3613,Z7397,Z3613,Z3613⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4618,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1520 32),Z5589,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2781 u114 114),(R Z7042 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3861,(R Z7560 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4906,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R Z1734 u33 33),Z6085,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z3047 u115 115),Z7179,(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4088,(R (R Z7676 u85 85) u116 116),Z4088,Z4088⟩⟩,⟨⟨Z1101,Z5092,Z1101,Z1101⟩,⟨(R u48 Z2045 48),Z6748,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3319,Z7288,Z3319,Z3319⟩,⟨Z4256,Z7850,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4476,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1371,Z5407,Z1371,Z1371⟩,⟨(R u48 Z2408 48),(R Z6903 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3663,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z504,Z4668,Z504,Z504⟩,⟨(R u96 Z1558 96),Z5638,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2836 u115 115),(R (R Z7082 u82 82) u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3882,(R (R Z7588 u83 83) u98 98),Z3882,Z3882⟩⟩,⟨⟨(R Z747 u13 13),Z4944,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R Z1843 u44 44),(R (R Z6359 u82 82) u89 89),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3121,(R Z7212 u82 82),Z3121,Z3121⟩,⟨Z4128,(R Z7709 u89 89),Z4128,Z4128⟩⟩,⟨⟨Z1160,Z5141,Z1160,Z1160⟩,⟨Z2156,(R Z6773 u116 116),Z2156,Z2156⟩,⟨Z3395,(R (R Z7321 u83 83) u89 89),Z3395,Z3395⟩,Z4290⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4524,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5447,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6951 u82 82),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3710,(R (R Z7523 u82 82) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z538,Z4722,Z538,Z538⟩,⟨(R u96 Z1599 96),Z5679,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2930 113),(R Z7105 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4006,(R Z7615 u83 83),Z4006,Z4006⟩⟩,⟨⟨(R u50 Z902 50),Z4981,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1934,(R (R Z6469 u85 85) u116 116),Z1934,Z1934⟩,⟨Z3179,(R Z7236 u85 85),Z3179,Z3179⟩,⟨Z4178,(R Z7739 u98 98),Z4178,Z4178⟩⟩,⟨⟨(R u32 Z1209 32),Z5222,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u108 Z2217 108),(R (R Z6807 u83 83) u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3456,(R Z7340 u85 85),Z3456,Z3456⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1260,Z5345,Z1260,Z1260⟩,⟨Z2295,(R Z6834 u89 89),Z2295,Z2295⟩,⟨Z3555,Z7370,Z3555,Z3555⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4582,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1463,Z5494,Z1463,Z1463⟩,⟨(R u50 Z2746 50),(R Z6999 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3825,(R (R Z7546 u82 82) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u108 Z601 108),Z4798,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1649 96),Z5796,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3005,(R Z7158 u116 116),Z3005,Z3005⟩,⟨Z4064,(R (R (R Z7646 u85 85) u98 98) u116 116),Z4064,Z4064⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5022,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2019,Z6729,Z2019,Z2019⟩,⟨Z3248,Z7268,Z3248,Z3248⟩,⟨Z4226,Z7796,Z4226,Z4226⟩⟩⟩,⟨⟨⟨Z141,Z4438,Z141,Z141⟩,⟨Z1330,Z5376,Z1330,Z1330⟩,⟨(R u48 Z2359 48),Z6867,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3617,(R (R Z7492 u82 82) u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z414 1),Z4634,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1530 32),Z5598,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2787,Z7049,Z2787,Z2787⟩,⟨Z3868,(R Z7564 u82 82),Z3868,Z3868⟩⟩,⟨⟨(R Z693 u13 13),Z4914,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6159,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z3052,Z7185,Z3052,Z3052⟩,⟨Z4098,(R (R Z7690 u89 89) u98 98),Z4098,Z4098⟩⟩,⟨⟨Z1112,Z5101,Z1112,Z1112⟩,⟨Z2084,(R Z6754 u98 98),Z2084,Z2084⟩,⟨Z3325,(R (R Z7308 u82 82) u85 85),Z3325,Z3325⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4490,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1377,Z5422,Z1377,Z1377⟩,⟨(R u48 Z2456 48),Z6912,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3672,(R (R Z7510 u82 82) u85 85),Z3672,Z3672⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4676,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1570,Z5654,Z1570,Z1570⟩,⟨Z2862,(R Z7086 u82 82),Z2862,Z2862⟩,⟨Z3886,(R (R Z7593 u83 83) u98 98),Z3886,Z3886⟩⟩,⟨⟨(R u77 Z762 77),Z4953,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1871,(R Z6373 u82 82),Z1871,Z1871⟩,⟨Z3134,(R (R Z7217 u83 83) u98 98),Z3134,Z3134⟩,⟨Z4138,(R Z7716 u89 89),Z4138,Z4138⟩⟩,⟨⟨Z1167,Z5158,Z1167,Z1167⟩,⟨(R u108 Z2165 108),(R (R Z6794 u82 82) u85 85),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3427,(R Z7325 u83 83),Z3427,Z3427⟩,Z4302⟩⟩,⟨⟨⟨Z308,Z4534,Z308,Z308⟩,⟨(R u32 Z1424 32),Z5455,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6956 u82 82),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3733,(R (R Z7527 u82 82) u98 98),Z3733,Z3733⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4735,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),Z5697,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2958,(R (R Z7112 u85 85) u116 116),Z2958,Z2958⟩,⟨Z4014,(R (R Z7620 u83 83) u116 116),Z4014,Z4014⟩⟩,⟨⟨Z944,Z4990,Z944,Z944⟩,⟨Z1960,(R Z6557 u98 98),Z1960,Z1960⟩,⟨Z3184,(R (R Z7242 u89 89) u116 116),Z3184,Z3184⟩,⟨Z4190,(R Z7752 u98 98),Z4190,Z4190⟩⟩,⟨⟨(R u32 Z1216 32),Z5239,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u108 Z2224 108),(R Z6811 u83 83),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3464,(R Z7345 u89 89),Z3464,Z3464⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4402,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5352,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2316,(R Z6838 u89 89),Z2316,Z2316⟩,⟨Z3561,Z7381,Z3561,Z3561⟩⟩,⟨⟨Z378,Z4590,Z378,Z378⟩,⟨Z1477,Z5511,Z1477,Z1477⟩,⟨Z2750,(R Z7025 u116 116),Z2750,Z2750⟩,⟨Z3831,(R (R Z7552 u82 82) u116 116),Z3831,Z3831⟩⟩,⟨⟨(R u108 Z611 108),Z4817,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5973 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7167,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4072,(R (R Z7650 u85 85) u98 98),Z4072,Z4072⟩⟩,⟨⟨Z1044,Z5055,Z1044,Z1044⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6736 u85 85),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7275,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,⟨Z4234,(R Z7820 u116 116),Z4234,Z4234⟩⟩⟩,⟨⟨⟨Z161,Z4448,Z161,Z161⟩,⟨(R (R Z1354 u82 82) u89 89),Z5383,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6872 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3641,(R (R Z7497 u82 82) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z426 1),Z4646,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1534 32),Z5611,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2807,(R Z7055 u83 83),Z2807,Z2807⟩,⟨Z3873,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3873,Z3873⟩⟩,⟨⟨(R u77 Z702 77),Z4924,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6221,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z3078 u44 44),(R (R Z7204 u82 82) u89 89),(R Z3078 u44 44),(R Z3078 u44 44)⟩,⟨Z4110,(R (R Z7695 u89 89) u98 98),Z4110,Z4110⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5121,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2110,Z6761,Z2110,Z2110⟩,⟨Z3333,(R Z7312 u82 82),Z3333,Z3333⟩,Z4272⟩⟩,⟨⟨⟨Z262,Z4502,Z262,Z262⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨(R u48 Z2469 48),(R Z6919 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3688,(R (R Z7514 u82 82) u89 89),Z3688,Z3688⟩⟩,⟨⟨Z518,Z4688,Z518,Z518⟩,⟨(R u32 Z1575 32),Z5663,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2870,(R Z7091 u82 82),Z2870,Z2870⟩,⟨Z3982,(R Z7597 u83 83),Z3982,Z3982⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4959,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6389 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3141,(R Z7224 u83 83),Z3141,Z3141⟩,⟨Z4154,(R Z7727 u89 89),Z4154,Z4154⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5172,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2189,(R Z6798 u82 82),Z2189,Z2189⟩,⟨Z3434,(R Z7329 u83 83),Z3434,Z3434⟩,Z4316⟩⟩,⟨⟨⟨Z315,Z4552,Z315,Z315⟩,⟨(R u32 Z1431 32),Z5467,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z6961 u83 83) u98 98),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3741,(R Z7531 u82 82),Z3741,Z3741⟩⟩,⟨⟨Z565,Z4739,Z565,Z565⟩,⟨(R u96 Z1607 96),Z5719,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 Z2964 50),(R Z7119 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z4026,(R Z7629 u83 83),Z4026,Z4026⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4995,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6629 u116 116),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3202,(R Z7246 u89 89),Z3202,Z3202⟩,⟨Z4198,(R (R Z7757 u98 98) u116 116),Z4198,Z4198⟩⟩,⟨⟨(R u96 Z1229 96),Z5271,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2241 u111 111),(R Z6816 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3500,(R Z7350 u89 89),Z3500,Z3500⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4370,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1241 96),Z5321,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R Z6823 u85 85) u116 116),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3515,(R Z7359 u98 98),Z3515,Z3515⟩⟩,⟨⟨Z334,Z4564,Z334,Z334⟩,⟨(R u96 Z1446 96),Z5476,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2708 113),(R Z6973 u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3761,(R Z7536 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R Z590 u44 44),Z4785,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1638 32),Z5742,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2988,(R (R Z7131 u98 98) u116 116),Z2988,Z2988⟩,⟨Z4050,(R (R Z7636 u85 85) u89 89),Z4050,Z4050⟩⟩,⟨⟨Z993,Z5006,Z993,Z993⟩,⟨Z1989,Z6715,Z1989,Z1989⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7253 u98 98),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,⟨Z4210,(R Z7776 u116 116),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1312,Z5362,Z1312,Z1312⟩,⟨(R u77 Z2340 77),(R Z6850 u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3589,Z7394,Z3589,Z3589⟩⟩,⟨⟨Z391,Z4606,Z391,Z391⟩,⟨(R u77 Z1508 77),Z5550,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2775,Z7037,Z2775,Z2775⟩,⟨Z3858,(R Z7557 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R u77 Z660 77),Z4861,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u50 Z1728 50),Z6039,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z3035,(R Z7176 u85 85),Z3035,Z3035⟩,⟨Z4082,(R Z7671 u85 85),Z4082,Z4082⟩⟩,⟨⟨Z1095,Z5082,Z1095,Z1095⟩,⟨(R u48 Z2038 48),Z6743,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7284,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨Z4250,(R Z7837 u116 116),Z4250,Z4250⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4466,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1362,Z5398,Z1362,Z1362⟩,⟨(R u48 Z2405 48),Z6897,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3651,(R (R (R Z7502 u82 82) u85 85) u98 98),Z3651,Z3651⟩⟩,⟨⟨Z478,Z4660,Z478,Z478⟩,⟨(R u96 Z1549 96),Z5632,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2833,Z7064,Z2833,Z2833⟩,⟨Z3879,(R (R Z7584 u83 83) u89 89),Z3879,Z3879⟩⟩,⟨⟨Z724,Z4940,Z724,Z724⟩,⟨Z1822,(R (R Z6349 u82 82) u83 83),Z1822,Z1822⟩,⟨Z3105,(R (R Z7209 u82 82) u116 116),Z3105,Z3105⟩,⟨Z4122,(R Z7703 u89 89),Z4122,Z4122⟩⟩,⟨⟨Z1149,Z5131,Z1149,Z1149⟩,⟨Z2144,(R Z6768 u89 89),Z2144,Z2144⟩,⟨Z3388,(R Z7317 u82 82),Z3388,Z3388⟩,Z4282⟩⟩,⟨⟨⟨Z289,Z4518,Z289,Z289⟩,⟨(R (R Z1410 u83 83) u89 89),Z5442,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u113 Z2519 113),(R (R Z6948 u82 82) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3706,(R (R Z7519 u82 82) u89 89),Z3706,Z3706⟩⟩,⟨⟨Z533,Z4710,Z533,Z533⟩,⟨(R u32 Z1580 32),Z5672,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2921 113),(R (R Z7101 u83 83) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3994,(R Z7604 u83 83),Z3994,Z3994⟩⟩,⟨⟨(R u50 Z898 50),Z4970,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1924,(R (R Z6425 u83 83) u116 116),Z1924,Z1924⟩,⟨Z3157,(R Z7230 u85 85),Z3157,Z3157⟩,⟨Z4166,(R Z7733 u98 98),Z4166,Z4166⟩⟩,⟨⟨Z1201,Z5198,Z1201,Z1201⟩,⟨(R Z2211 u44 44),(R Z6803 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3452,(R Z7336 u85 85),Z3452,Z3452⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4382,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u96 Z1247 96),Z5340,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z6830 u89 89),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4572,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5491,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2719 113),(R Z6987 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3821,(R (R Z7540 u82 82) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u108 Z595 108),Z4791,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 Z1644 96),Z5764,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2996 u114 114),Z7148,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4058,(R (R Z7641 u85 85) u89 89),Z4058,Z4058⟩⟩,⟨⟨Z1014,Z5015,Z1014,Z1014⟩,⟨Z2002,(R Z6721 u98 98),Z2002,Z2002⟩,⟨Z3234,Z7261,Z3234,Z3234⟩,⟨Z4218,(R Z7785 u116 116),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4432,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1324,Z5373,Z1324,Z1324⟩,⟨(R u48 Z2350 48),Z6858,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3614,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4620,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1521 32),Z5591,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2782 u114 114),(R Z7043 u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3862,(R Z7561 u82 82),Z3862,Z3862⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4911,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1765,(R Z6115 u82 82),Z1765,Z1765⟩,⟨(R Z3049 u115 115),Z7180,(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4090,(R Z7681 u85 85),Z4090,Z4090⟩⟩,⟨⟨Z1102,Z5093,Z1102,Z1102⟩,⟨(R u48 Z2047 48),(R Z6750 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3320,Z7290,Z3320,Z3320⟩,⟨Z4258,Z7852,Z4258,Z4258⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4478,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R u48 Z2409 48),(R Z6904 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3665,(R (R Z7507 u82 82) u85 85),Z3665,Z3665⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4670,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1559 96),Z5642,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2838 u115 115),(R (R Z7083 u82 82) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3883,(R (R Z7589 u83 83) u98 98),Z3883,Z3883⟩⟩,⟨⟨(R Z748 u13 13),Z4945,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1844 u44 44),(R (R Z6361 u82 82) u98 98),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7213 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4130,(R Z7710 u89 89),Z4130,Z4130⟩⟩,⟨⟨Z1161,Z5147,Z1161,Z1161⟩,⟨(R Z2158 u44 44),Z6776,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3397,(R (R Z7322 u83 83) u98 98),Z3397,Z3397⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4526,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1418 32),Z5449,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6952 u82 82),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3718,(R (R Z7524 u82 82) u98 98),Z3718,Z3718⟩⟩,⟨⟨Z544,Z4726,Z544,Z544⟩,⟨(R u96 Z1600 96),Z5687,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2933 113),(R Z7106 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4008,(R Z7616 u83 83),Z4008,Z4008⟩⟩,⟨⟨(R u50 Z903 50),Z4982,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1937,(R Z6525 u89 89),Z1937,Z1937⟩,⟨Z3180,(R (R Z7238 u89 89) u98 98),Z3180,Z3180⟩,⟨Z4182,(R Z7740 u98 98),Z4182,Z4182⟩⟩,⟨⟨(R u32 Z1210 32),Z5235,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u108 Z2218 108),(R (R Z6808 u83 83) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3460,(R Z7341 u85 85),Z3460,Z3460⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4394,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1266,Z5346,Z1266,Z1266⟩,⟨Z2300,(R Z6835 u89 89),Z2300,Z2300⟩,⟨Z3557,(R Z7377 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z353,Z4584,Z353,Z353⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R u50 Z2747 50),(R Z7000 u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3828,(R Z7548 u82 82),Z3828,Z3828⟩⟩,⟨⟨Z605,Z4801,Z605,Z605⟩,⟨(R u96 Z1652 96),Z5797,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3006,(R Z7159 u116 116),Z3006,Z3006⟩,⟨Z4066,(R (R Z7647 u85 85) u98 98),Z4066,Z4066⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5028,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z2022,Z6732,Z2022,Z2022⟩,⟨Z3250,Z7269,Z3250,Z3250⟩,⟨Z4228,Z7810,Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z158,Z4442,Z158,Z158⟩,⟨Z1333,Z5377,Z1333,Z1333⟩,⟨(R u48 Z2360 48),(R Z6869 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3618,(R (R Z7493 u82 82) u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z415 1),Z4638,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1531 32),Z5602,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2795,Z7050,Z2795,Z2795⟩,⟨Z3869,(R Z7565 u82 82),Z3869,Z3869⟩⟩,⟨⟨(R Z694 u13 13),Z4915,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6177 u82 82),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z3054,Z7186,Z3054,Z3054⟩,⟨Z4100,(R (R (R Z7691 u89 89) u98 98) u116 116),Z4100,Z4100⟩⟩,⟨⟨Z1114,Z5117,Z1114,Z1114⟩,⟨(R (R Z2107 u33 33) u57 57),Z6755,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3326,(R (R Z7309 u82 82) u89 89),Z3326,Z3326⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1378,Z5424,Z1378,Z1378⟩,⟨(R u48 Z2458 48),Z6914,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3675,(R (R Z7511 u82 82) u85 85),Z3675,Z3675⟩⟩,⟨⟨(R Z511 u66 66),Z4678,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1572,Z5656,Z1572,Z1572⟩,⟨Z2864,(R Z7087 u82 82),Z2864,Z2864⟩,⟨Z3974,(R (R Z7594 u83 83) u98 98),Z3974,Z3974⟩⟩,⟨⟨(R u77 Z764 77),Z4954,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1873,(R (R Z6377 u82 82) u116 116),Z1873,Z1873⟩,⟨Z3135,(R Z7220 u83 83),Z3135,Z3135⟩,⟨Z4142,(R (R Z7720 u89 89) u116 116),Z4142,Z4142⟩⟩,⟨⟨Z1172,Z5160,Z1172,Z1172⟩,⟨(R u108 Z2166 108),(R (R Z6795 u82 82) u89 89),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3430,(R (R Z7326 u83 83) u116 116),Z3430,Z3430⟩,Z4306⟩⟩,⟨⟨⟨Z309,Z4542,Z309,Z309⟩,⟨(R u32 Z1425 32),Z5463,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6957 u82 82),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3735,(R (R Z7528 u82 82) u98 98),Z3735,Z3735⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4736,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),Z5701,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2959,(R Z7114 u85 85),Z2959,Z2959⟩,⟨Z4018,(R (R Z7621 u83 83) u116 116),Z4018,Z4018⟩⟩,⟨⟨(R Z957 u17 17),Z4991,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R Z6561 u98 98),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z3189,(R Z7243 u89 89),Z3189,Z3189⟩,⟨Z4192,(R (R Z7754 u98 98) u116 116),Z4192,Z4192⟩⟩,⟨⟨(R u32 Z1218 32),Z5241,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u108 Z2225 108),(R (R Z6812 u83 83) u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3465,(R Z7346 u89 89),Z3465,Z3465⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4406,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨(R Z2318 u13 13),(R (R Z6842 u98 98) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3564,(R Z7384 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z379,Z4594,Z379,Z379⟩,⟨Z1484,Z5512,Z1484,Z1484⟩,⟨(R u50 Z2753 50),Z7027,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3832,(R (R Z7553 u82 82) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R Z612 u80 80),Z4826,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5977 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3026,Z7169,Z3026,Z3026⟩,⟨Z4074,(R Z7653 u85 85),Z4074,Z4074⟩⟩,⟨⟨Z1056,Z5073,Z1056,Z1056⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6737 u89 89),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7276,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨Z4238,(R Z7821 u116 116),Z4238,Z4238⟩⟩⟩,⟨⟨⟨Z184,Z4450,Z184,Z184⟩,⟨(R (R Z1355 u82 82) u89 89),Z5384,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6873 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3644,(R (R Z7498 u82 82) u83 83),Z3644,Z3644⟩⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨(R u32 Z1535 32),Z5616,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7056 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3874,(R (R Z7579 u83 83) u89 89),Z3874,Z3874⟩⟩,⟨⟨(R u77 Z703 77),Z4930,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6223,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u108 Z3081 108),(R (R Z7205 u82 82) u98 98),(R u108 Z3081 108),(R u108 Z3081 108)⟩,⟨Z4114,(R Z7697 u89 89),Z4114,Z4114⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5126,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2133 u73 73),Z6762,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3335,(R Z7313 u82 82),Z3335,Z3335⟩,Z4274⟩⟩,⟨⟨⟨Z263,Z4506,Z263,Z263⟩,⟨Z1396,Z5436,Z1396,Z1396⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z6921 u89 89),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3699,(R (R Z7515 u82 82) u89 89),Z3699,Z3699⟩⟩,⟨⟨Z519,Z4690,Z519,Z519⟩,⟨(R u32 Z1576 32),Z5665,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R Z7092 u82 82),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,⟨Z3984,(R Z7598 u83 83),Z3984,Z3984⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4960,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,(R Z6393 u82 82),Z1899,Z1899⟩,⟨Z3147,(R Z7225 u83 83),Z3147,Z3147⟩,⟨Z4158,(R Z7728 u89 89),Z4158,Z4158⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5173,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2203,(R Z6799 u82 82),Z2203,Z2203⟩,⟨Z3436,(R Z7330 u83 83),Z3436,Z3436⟩,Z4318⟩⟩,⟨⟨⟨Z316,Z4554,Z316,Z316⟩,⟨(R u32 Z1432 32),Z5468,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2645,(R Z6962 u83 83),Z2645,Z2645⟩,⟨Z3756,(R Z7532 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z567,Z4740,Z567,Z567⟩,⟨(R u96 Z1608 96),Z5724,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2965,(R Z7120 u89 89),Z2965,Z2965⟩,⟨Z4034,(R Z7630 u83 83),Z4034,Z4034⟩⟩,⟨⟨Z989,Z4996,Z989,Z989⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z6641,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7248 u98 98),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,⟨Z4200,(R Z7764 u98 98),Z4200,Z4200⟩⟩,⟨⟨(R u96 Z1232 96),Z5314,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6817 u83 83),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3503,(R Z7351 u89 89),Z3503,Z3503⟩,Z4354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32758 ok32758)
