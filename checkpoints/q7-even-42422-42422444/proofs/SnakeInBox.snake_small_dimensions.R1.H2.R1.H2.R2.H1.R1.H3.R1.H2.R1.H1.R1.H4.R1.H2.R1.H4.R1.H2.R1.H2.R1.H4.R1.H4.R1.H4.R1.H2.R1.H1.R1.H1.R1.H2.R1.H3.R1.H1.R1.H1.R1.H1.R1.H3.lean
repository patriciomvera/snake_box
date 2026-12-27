import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s18643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 134150754304026) (lf 90117) (lf 90117)) (lf 12416639145) (lf 122610245066955) (lf 3375457)) (node (node (lf 11879456911) (lf 9224119719063502241818) (lf 11879456911) (lf 11879456911)) (lf 12819292319) (lf 1099005867796758692) (lf 900814488306475052)) (node (node (lf 819750800968704134) (lf 9076689894855773044786) (lf 819750800968704134) (lf 819750800968704134)) (lf 128107668906181) (lf 9298276040562678857908) (lf 78074720927756)) (node (lf 11879702701) (lf 16174948497) (lf 3350935) (lf 91268994875406))) (node (node (node (lf 10268844167) (lf 108863597101106) (lf 10268844167) (lf 10268844167)) (lf 138001394393267) (lf 14832853205) (lf 3178869)) (node (node (lf 32437673631771) (lf 9224263834251578359834) (lf 32437673631771) (lf 32437673631771)) (lf 581699) (lf 9150666052579048063176) (lf 918833285130780707)) (node (node (lf 128104984289447) (lf 7453376426261984362564) (lf 128104984289447) (lf 128104984289447)) (lf 99740291233317385788735498) (lf 136905775554793) (lf 111060070252556)) (node (lf 133603213615283) (lf 14564368595) (lf 3211559) (lf 6125057700878335901710))) (node (node (node (lf 5033385995) (lf 111063962566726) (lf 5033385995) (lf 5033385995)) (lf 4094124061) (lf 17114587355) (lf 3539327)) (node (node (lf 990895282651873420) (lf 7748542328248197529636) (lf 990895282651873420) (lf 990895282651873420)) (lf 125908377247941) (lf 8389238829) (lf 1135017065582231619)) (node (node (lf 1417261) (lf 9002920943954426413126) (lf 1417261) (lf 1417261)) (lf 121509793849485) (lf 1144052860663513306) (lf 91268860657676)) (node (lf 134702322573477) (lf 119311441748167) (lf 3391797) (lf 7748515294555805351950))) (node (node (node (lf 43432789811215) (lf 1900648) (lf 43432789811215) (lf 43432789811215)) (lf 16980091037) (lf 876611) (lf 783713199668355102)) (node (node (lf 10773132748219717271556) (lf 9224281855247157641254) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 8486466157489772093634) (lf 16846315731) (lf 981902379597906006)) (node (node (lf 11879702695) (lf 115462277578826) (lf 11879702695) (lf 11879702695)) (lf 936862535504150670) (lf 140204578889919) (lf 9002902897670079692812)) (node (lf 105015642841255) (lf 14564368585) (lf 3260743) (lf 9224281842053018107918)))) (node (node (node (node (lf 1161964990027087876) (lf 97867541135396) (lf 1161964990027087876) (lf 1161964990027087876)) (lf 12416622745) (lf 122610245001371) (lf 3228003)) (node (node (lf 12147990681) (lf 97866870046746) (lf 12147990681) (lf 12147990681)) (lf 17114325151) (lf 16577781959) (lf 981879282806915107)) (node (node (lf 1035927981531652230) (lf 111062620389426) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15638143177) (lf 69826975031351) (lf 7231763265011608305676)) (node (lf 11879686313) (lf 1522266157712302146) (lf 3244301) (lf 111060204470286))) (node (node (node (lf 13490135175) (lf 1458226) (lf 13490135175) (lf 13490135175)) (lf 12819325107) (lf 14832804045) (lf 3277175)) (node (node (lf 120409073901723) (lf 9002956948562189631514) (lf 120409073901723) (lf 120409073901723)) (lf 1630403) (lf 9150666052579047833768) (lf 1135006070465789987)) (node (node (lf 128104984289445) (lf 111063828348996) (lf 128104984289445) (lf 128104984289445)) (lf 119860459299010) (lf 1121531563521933528) (lf 134149814779916)) (node (lf 133053390684339) (lf 134704470319301) (lf 3424553) (lf 91268994875406))) (node (node (node (lf 42334217707533) (lf 134153707094086) (lf 42334217707533) (lf 42334217707533)) (lf 8389107765) (lf 14967038111) (lf 774698303698001936)) (node (node (lf 122056462254222) (lf 135250937036836) (lf 122056462254222) (lf 122056462254222)) (lf 1026937276696404162) (lf 1639378441197944876) (lf 1080976068271767587)) (node (node (lf 11879686309) (lf 115462009143366) (lf 11879686309) (lf 11879686309)) (lf 936861435992506508) (lf 1144052310303523002) (lf 7305712370893166362636)) (node (lf 16443187381) (lf 135804116164807) (lf 3391803) (lf 9076680867865308987406))) (node (node (node (lf 96217938927759) (lf 1998964) (lf 96217938927759) (lf 96217938927759)) (lf 8523341883) (lf 1990885) (lf 981871586225446942)) (node (node (lf 125906229502117) (lf 137450094542886) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 2007157) (lf 1080983770423492698)) (node (node (lf 12819226767) (lf 127556905664586) (lf 12819226767) (lf 12819226767)) (lf 5436465169) (lf 140204511576254) (lf 8560199054298754662412)) (node (lf 1107989974287311026) (lf 14564270233) (lf 3195211) (lf 9076743918260092289038)))) (node (node (node (node (lf 4630618117) (lf 137449960325156) (lf 4630618117) (lf 4630618117)) (lf 16711622809) (lf 138003407855771) (lf 3260777)) (node (node (lf 12080873624) (lf 7748515301152875118618) (lf 12080873624) (lf 12080873624)) (lf 1564857) (lf 1908841) (lf 1135001672419213347)) (node (node (lf 10920724719606218145828) (lf 115460666966066) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 58829979623499) (lf 140204310323415) (lf 8559928838321111941132)) (node (lf 16174686377) (lf 981902380739748034) (lf 3522847) (lf 134149948997646))) (node (node (node (lf 109962438246534) (lf 108864805060676) (lf 109962438246534) (lf 109962438246534)) (lf 138001528610971) (lf 14832738461) (lf 3219847)) (node (node (lf 119859250954395) (lf 137449289236506) (lf 119859250954395) (lf 119859250954395)) (lf 42336097181701) (lf 8255266891) (lf 981884780365135907)) (node (node (lf 15637881001) (lf 9076743947946906239044) (lf 15637881001) (lf 15637881001)) (lf 42336231399437) (lf 1121530463204868280) (lf 6567734521552385032204)) (node (lf 11363464596172608782372) (lf 14564368581) (lf 3408175) (lf 7453286324582622838798))) (node (node (node (lf 112711552868493) (lf 127556905664586) (lf 112711552868493) (lf 112711552868493)) (lf 12685107373) (lf 1585318752055656528) (lf 981863889644052496)) (node (node (lf 303139) (lf 9002893904764476096550) (lf 303139) (lf 303139)) (lf 1468216364308684866) (lf 132506722107568) (lf 963883575726948387)) (node (node (lf 12684992653) (lf 127556637229126) (lf 12684992653) (lf 12684992653)) (lf 1695823) (lf 139105067245757) (lf 97865930522636)) (node (lf 9002857885867424759972) (lf 1108004270019068102) (lf 3440961) (lf 8560181040999756775438))) (node (node (node (lf 783713206245908614) (lf 137455329034356) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228243487) (lf 1990851) (lf 900812289283219496)) (node (node (lf 125356406538405) (lf 107764085456946) (lf 125356406538405) (lf 125356406538405)) (lf 114912455614661) (lf 1675407239156768820) (lf 1144034160575987747)) (node (node (lf 3288719401) (lf 9224416987425234813010) (lf 3288719401) (lf 3288719401)) (lf 14027448521) (lf 3195139) (lf 8560235083095773691916)) (node (lf 1515577) (lf 50033349713947) (lf 3490127) (lf 135249460641806)))) (node (node (node (node (lf 1630343) (lf 115459861659686) (lf 1630343) (lf 1630343)) (lf 11584834534455804051482) (lf 9224371956933029675162) (lf 3309933)) (node (node (lf 14228553884) (lf 8560181047596826542106) (lf 14228553884) (lf 14228553884)) (lf 1515697) (lf 66527500509225) (lf 963865983540641827)) (node (node (lf 101716168335525) (lf 9076843017243103920178) (lf 101716168335525) (lf 101716168335525)) (lf 99740291233317385855918146) (lf 9372063017957162926262) (lf 91268860657676)) (node (lf 1378131176279400482) (lf 1744981) (lf 3260709) (lf 6567734522651896659982))) (node (node (node (lf 1812045835) (lf 1605700) (lf 1812045835) (lf 1812045835)) (lf 16845856923) (lf 8523604047) (lf 3416479)) (node (node (lf 12684861595) (lf 97867541135396) (lf 12684861595) (lf 12684861595)) (lf 11953868501719538221060) (lf 7181279277) (lf 1135009369000722467)) (node (node (lf 12483674284) (lf 9076897070334237114436) (lf 12483674284) (lf 12483674284)) (lf 114912724082885) (lf 13946306041455445885018) (lf 6125057699778824273932)) (node (lf 134702591025331) (lf 9003002018649834406084) (lf 3195187) (lf 9076599803072016171022))) (node (node (node (lf 112161729937549) (lf 137452510462026) (lf 112161729937549) (lf 112161729937549)) (lf 12685058205) (lf 1810649) (lf 918820090991108124)) (node (node (lf 29140078370853) (lf 108862791794726) (lf 29140078370853) (lf 29140078370853)) (lf 127008023060679) (lf 16443662515) (lf 1135020364117164067)) (node (node (lf 1433647) (lf 135253218738246) (lf 1433647) (lf 1433647)) (lf 114912858300559) (lf 139104999932092) (lf 7453376395475658784780)) (node (lf 93696104730989123407855654) (lf 14564384981) (lf 3293509) (lf 7748542316153569624078))) (node (node (node (lf 26939175854093) (lf 9224110711864247484442) (lf 26939175854093) (lf 26939175854093)) (lf 12819325103) (lf 15638241445) (lf 981891932425502760)) (node (node (lf 1324087979945549858) (lf 7748524321546269409330) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 14564270279) (lf 9298276040563618513076) (lf 1135043453861691427)) (node (node (lf 3288702993) (lf 9076897078030818508882) (lf 3288702993) (lf 3288702993)) (lf 16174948557) (lf 3260675) (lf 127552744914956)) (node (lf 3825639465) (lf 138003542139091) (lf 3277139) (lf 108861986488346))))) (node (node (node (node (node (lf 548869) (lf 135250265948186) (lf 548869) (lf 548869)) (lf 12416639129) (lf 138003676356819) (lf 3514795)) (node (node (lf 11879456909) (lf 7231925402294775332890) (lf 11879456909) (lf 11879456909)) (lf 17114325175) (lf 16577798375) (lf 918828887084204067)) (node (node (lf 1035927981531660455) (lf 9224263847445717893170) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14564270277) (lf 2023543) (lf 5682236762817187397644)) (node (lf 11879702697) (lf 50033618231379) (lf 3547567) (lf 97866064740366))) (node (node (node (lf 11342585991) (lf 111062620389426) (lf 11342585991) (lf 11342585991)) (lf 12685107355) (lf 14832853197) (lf 3277173)) (node (node (lf 50031738707979) (lf 111061009776666) (lf 50031738707979) (lf 50031738707979)) (lf 614467) (lf 9150666052579048063144) (lf 963869282075574307)) (node (node (lf 12416524455) (lf 7748524331441874059332) (lf 12416524455) (lf 12416524455)) (lf 120410416455883) (lf 136905775456441) (lf 115458116829196)) (node (lf 102266796671155) (lf 121510330785989) (lf 3260711) (lf 7231862345302922264590))) (node (node (node (lf 1155085) (lf 115462009143366) (lf 1155085) (lf 1155085)) (lf 8389107771) (lf 14967070879) (lf 112163272884259)) (node (node (lf 1288081174635470862) (lf 8560235096289913225252) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 8412670172896167502018) (lf 1639378441600843852) (lf 963882476215304227)) (node (node (lf 3288702989) (lf 9076707920249398837318) (lf 3288702989) (lf 3288702989)) (lf 114912724033677) (lf 1144052860663513274) (lf 9002758782482003574796)) (node (lf 16443154611) (lf 135804250415315) (lf 3408183) (lf 8560172033800502018062))) (node (node (node (lf 43433863553039) (lf 134155988795496) (lf 43433863553039) (lf 43433863553039)) (lf 4228341815) (lf 876579) (lf 918821190502735902)) (node (node (lf 10773132750418740527108) (lf 115459861659686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7896134315035445444742) (lf 16846315699) (lf 1117010363385823267)) (node (node (lf 11879702671) (lf 9002956974950468698186) (lf 11879702671) (lf 11879702671)) (lf 999913480378695822) (lf 140204310257855) (lf 9076689873965052117004)) (node (lf 135801968418983) (lf 16711885013) (lf 3293511) (lf 8560235084195285319694)))) (node (node (node (node (lf 1597575) (lf 108862657576996) (lf 1597575) (lf 1597575)) (lf 16711622837) (lf 138003676356763) (lf 3260771)) (node (node (lf 14295474329) (lf 9002812833374113513498) (lf 14295474329) (lf 14295474329)) (lf 9371806279240076607646) (lf 16577781927) (lf 981891932693938220)) (node (node (lf 1384489) (lf 9002920932959310135346) (lf 1384489) (lf 1384489)) (lf 8560262142083443769540) (lf 1684412239320891446) (lf 7305550241306580729868)) (node (lf 11879686289) (lf 1522266157846519874) (lf 3490065) (lf 115458251046926))) (node (node (node (lf 11342651537) (lf 134152364916786) (lf 11342651537) (lf 11342651537)) (lf 105015911276699) (lf 16980353237) (lf 3449251)) (node (node (lf 102265185861787) (lf 9076743924857162055706) (lf 102265185861787) (lf 102265185861787)) (lf 1663171) (lf 9150666052578913616040) (lf 1135006070465912884)) (node (node (lf 12416524453) (lf 9224281871739832057924) (lf 12416524453) (lf 12416524453)) (lf 119860593516738) (lf 1121531563521933496) (lf 135249326424076)) (node (lf 133053390700723) (lf 14295916741) (lf 3457321) (lf 9224119712466432475150))) (node (node (node (lf 42334217805837) (lf 135253218738246) (lf 42334217805837) (lf 42334217805837)) (lf 4094009373) (lf 17114587343) (lf 783705503086960656)) (node (node (lf 122058542669978) (lf 97867675353126) (lf 122058542669978) (lf 122058542669978)) (lf 1026937276964839618) (lf 1974385) (lf 1117004865827602467)) (node (node (lf 11879686285) (lf 9002956972751445442630) (lf 11879686285) (lf 11879686285)) (lf 990906280989769868) (lf 2072701) (lf 7453286323483111211020)) (node (lf 12685058213) (lf 9076798002144061571270) (lf 3350935) (lf 9224254820455253835790))) (node (node (node (lf 96217938911367) (lf 2015350) (lf 96217938911367) (lf 96217938911367)) (lf 4228309039) (lf 1876163) (lf 981891931754414110)) (node (node (lf 98967590600869) (lf 7305793456577180106802) (lf 98967590600869) (lf 98967590600869)) (lf 1646665) (lf 68727597867061) (lf 1117012562409111587)) (node (node (lf 105015105872015) (lf 135253487173706) (lf 105015105872015) (lf 105015105872015)) (lf 5436416017) (lf 140204243140798) (lf 111060070252556)) (node (lf 1107986675685277862) (lf 16711884953) (lf 3244363) (lf 127552879132686)))) (node (node (node (node (lf 4630814725) (lf 97867675353126) (lf 4630814725) (lf 4630814725)) (lf 1531963) (lf 138003407790235) (lf 3342697)) (node (node (lf 14228357272) (lf 9224254827052323602458) (lf 14228357272) (lf 14228357272)) (lf 1564849) (lf 66528037642313) (lf 1135001672419401772)) (node (node (lf 89464347826477860678582308) (lf 9076743938051301589042) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 50032947060747) (lf 9372063017957968363702) (lf 78074720927756)) (node (lf 16174686353) (lf 1089988771796639938) (lf 3178789) (lf 135249460641806))) (node (node (node (lf 109962438312070) (lf 111063828348996) (lf 109962438312070) (lf 109962438312070)) (lf 12550824091) (lf 16980353181) (lf 3244411)) (node (node (lf 119859250970779) (lf 91270471270436) (lf 119859250970779) (lf 119859250970779)) (lf 46734412128261) (lf 7584178253) (lf 981891933365026870)) (node (node (lf 8560118009301034123428) (lf 9224317900536851087428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167996941) (lf 2056315) (lf 7305604284502109274124)) (node (lf 11363716797751741530148) (lf 134705007206597) (lf 3440943) (lf 7748434229762512535566))) (node (node (node (lf 112711552966797) (lf 1654858) (lf 112711552966797) (lf 112711552966797)) (lf 12685107357) (lf 1827037) (lf 1080943082922598416)) (node (node (lf 319523) (lf 9224254833649393369126) (lf 319523) (lf 319523)) (lf 1468220762355195970) (lf 16577896691) (lf 981897974504865827)) (node (node (lf 97318390243469) (lf 9003056051943247773766) (lf 97318390243469) (lf 97318390243469)) (lf 43435743043599) (lf 139105000128732) (lf 9224173754562449391628)) (node (lf 1499191) (lf 1108007568621101254) (lf 3473729) (lf 108861181181966))) (node (node (node (lf 927837190414786694) (lf 137455463252086) (lf 927837190414786694) (lf 927837190414786694)) (lf 8523341871) (lf 133056343867586) (lf 918826688060915747)) (node (node (lf 125356406571173) (lf 9002893911361545863218) (lf 125356406571173) (lf 125356406571173)) (lf 119310502125765) (lf 1675407238955171892) (lf 1144034165206794330)) (node (node (lf 3288719377) (lf 134154512400466) (lf 3288719377) (lf 3288719377)) (lf 16174948559) (lf 3219847) (lf 115458116829196)) (node (lf 3825655861) (lf 67626072694811) (lf 3162451) (lf 137448483930126)))) (node (node (node (node (lf 11208351879) (lf 1359910) (lf 11208351879) (lf 11208351879)) (lf 11585104751533025091634) (lf 9224371956933029609626) (lf 3342701)) (node (node (lf 1515673) (lf 108861986488346) (lf 1515673) (lf 1515673)) (lf 104466222612656) (lf 1621357445551554600) (lf 981880382318559267)) (node (node (lf 11342766245) (lf 135251876560946) (lf 11342766245) (lf 11342766245)) (lf 99739700883462732043010058) (lf 9372058511608756486326) (lf 97865930522636)) (node (lf 1378133375302656034) (lf 64327672045651) (lf 3309861) (lf 7305604285601620901902))) (node (node (node (lf 5033271307) (lf 134153572876356) (lf 5033271307) (lf 5033271307)) (lf 9224227824150620029082) (lf 8523603999) (lf 3359103)) (node (node (lf 14832345243) (lf 7453376408669798318116) (lf 14832345243) (lf 14832345243)) (lf 11953868503918561476612) (lf 8389533773) (lf 981894675969933347)) (node (node (lf 1425580) (lf 7748542346939895201862) (lf 1425580) (lf 1425580)) (lf 114912724082829) (lf 13946297033705294348346) (lf 7305649320498383061004)) (node (lf 103915996995749) (lf 1761367) (lf 3277107) (lf 9224173755661961019406))) (node (node (node (lf 112161730035853) (lf 1720402) (lf 112161730035853) (lf 112161730035853)) (lf 16980091061) (lf 1810641) (lf 981870486713819164)) (node (node (lf 29139809902597) (lf 9224263840848648126502) (lf 29139809902597) (lf 29139809902597)) (lf 127008023109831) (lf 16846348531) (lf 1135023662652096547)) (node (node (lf 11142112670088899641358) (lf 137452242026566) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 122609439695047) (lf 139104597278908) (lf 7748524300655548481548)) (node (lf 101717107957927) (lf 14564384969) (lf 3342661) (lf 8560199055398266290190))) (node (node (node (lf 10035389090457605750796) (lf 7453232287984164061210) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12819325087) (lf 16443547845) (lf 1080956277062393896)) (node (node (lf 1324087980348203042) (lf 8560181060790966075442) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 15638012103) (lf 9298276040563618382004) (lf 1135043453861691459)) (node (node (lf 3288670225) (lf 137455463252086) (lf 3288670225) (lf 3288670225)) (lf 14027432081) (lf 3293443) (lf 135249326424076)) (node (lf 3825639449) (lf 121510733439131) (lf 3293523) (lf 115459056353306))))) (node (node (node (node (node (lf 286731) (lf 137449289236506) (lf 286731) (lf 286731)) (lf 16711622839) (lf 122610245066907) (lf 3162467)) (node (node (lf 14026940557) (lf 7305712378589747757082) (lf 14026940557) (lf 14026940557)) (lf 12819226783) (lf 15638257863) (lf 927836086473162787)) (node (node (lf 1035923583082487942) (lf 7748542335944778924082) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15638012101) (lf 69827109511255) (lf 6051171644292049518604)) (node (lf 11879702673) (lf 12470404365078758056002) (lf 3383707) (lf 107761669537806))) (node (node (node (lf 13490069639) (lf 115460666966066) (lf 13490069639) (lf 13490069639)) (lf 16845873339) (lf 16980353243) (lf 3211639)) (node (node (lf 10404369013426366930954) (lf 8560235090792355086362) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 680003) (lf 8855486620552901755048) (lf 981883680853491747)) (node (node (lf 15637749927) (lf 108864805060676) (lf 15637749927) (lf 15637749927)) (lf 981897982156300482) (lf 136905775325369) (lf 127552744914956)) (node (lf 1089973376620331187) (lf 134705007206611) (lf 3309863) (lf 7748371179367729233934))) (node (node (node (lf 24740957921293) (lf 127556637229126) (lf 24740957921293) (lf 24740957921293)) (lf 4094074925) (lf 14967038159) (lf 119859854393379)) (node (node (lf 105014032031887) (lf 115459727441956) (lf 105014032031887) (lf 105014032031887)) (lf 954875284611965122) (lf 1639378441600843820) (lf 981896874993221667)) (node (node (lf 3020201997) (lf 9224281872839343685702) (lf 3020201997) (lf 3020201997)) (lf 121509793800333) (lf 1144052860663316666) (lf 9224119711366920847372)) (node (lf 12416622757) (lf 122609976631495) (lf 3424567) (lf 107761669537806))) (node (node (node (lf 43433863667727) (lf 135255500439656) (lf 43433863667727) (lf 43433863667727)) (lf 4228341807) (lf 194620672196642) (lf 927828389891694622)) (node (node (lf 99517413531813) (lf 9224317884044176670758) (lf 99517413531813) (lf 99517413531813)) (lf 8486430125394151096454) (lf 16309182643) (lf 1144031961552699427)) (node (node (lf 12819226791) (lf 9076743951245441122378) (lf 12819226791) (lf 12819226791)) (lf 999912930287337614) (lf 140204511772862) (lf 9224263826554996965388)) (node (lf 135802505322663) (lf 14564368537) (lf 3342663) (lf 115458251046926)))) (node (node (node (node (lf 1589382) (lf 1343524) (lf 1589382) (lf 1589382)) (lf 12416524441) (lf 138003407855819) (lf 3309923)) (node (node (lf 14295670937) (lf 9076599809669085937690) (lf 14295670937) (lf 14295670937)) (lf 1441185969646010416) (lf 15503777959) (lf 1080958476085461027)) (node (node (lf 26940786663461) (lf 9076707909254282559538) (lf 26940786663461) (lf 26940786663461)) (lf 1663051) (lf 1684415537855774774) (lf 7453124193896525578252)) (node (lf 16174686381) (lf 120410953392339) (lf 3244315) (lf 127552879132686))) (node (node (node (lf 13490266265) (lf 135251876560946) (lf 13490266265) (lf 13490266265)) (lf 12819325083) (lf 14832803997) (lf 3162491)) (node (node (lf 119857371906203) (lf 134150754304026) (lf 119857371906203) (lf 119857371906203)) (lf 1728707) (lf 1007723) (lf 963870381587218467)) (node (node (lf 128105521160357) (lf 115461874925636) (lf 128105521160357) (lf 128105521160357)) (lf 1679437) (lf 1121531563521802424) (lf 137448349712396)) (node (lf 1482805) (lf 16443416787) (lf 3391789) (lf 7231925395697705566222))) (node (node (node (lf 81000834017453136196747268) (lf 137452242026566) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 8389107757) (lf 14966972575) (lf 918813493921341456)) (node (node (lf 999903581552459918) (lf 9002812839971183280166) (lf 999903581552459918) (lf 999903581552459918)) (lf 1630279) (lf 16175136976) (lf 1135019264605519907)) (node (node (lf 12684992677) (lf 9076743949046417866822) (lf 12684992677) (lf 12684992677)) (lf 990904631520952460) (lf 8389615733) (lf 7748434228663000907788)) (node (lf 16443220149) (lf 999917878962176198) (lf 3375425) (lf 7453376396575170412558))) (node (node (node (lf 113810124955783) (lf 2048122) (lf 113810124955783) (lf 113810124955783)) (lf 4228309023) (lf 1990887) (lf 1080950779503992862)) (node (node (lf 1026919682631073957) (lf 7748515314347014651954) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 57729259987013) (lf 66528305913909) (lf 1135026961187029027)) (node (node (lf 855780697969049742) (lf 9224480033421971603530) (lf 855780697969049742) (lf 855780697969049742)) (lf 7583965201) (lf 3162371) (lf 9002920912068589207564)) (node (lf 1107989974287311014) (lf 1794139) (lf 3293515) (lf 9224416950041839468558)))) (node (node (node (node (lf 1171591) (lf 107763280150566) (lf 1171591) (lf 1171591)) (lf 67624193450011) (lf 9224371956933029675210) (lf 3178861)) (node (node (lf 116560313417880) (lf 7453376403172240179226) (lf 116560313417880) (lf 116560313417880)) (lf 1548473) (lf 66528037642281) (lf 918829986595848227)) (node (node (lf 10920940892388331929636) (lf 127555295051826) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 58829040082955) (lf 9372063017957968232630) (lf 9002650696090946486284)) (node (lf 1466419) (lf 1089990970819895490) (lf 3195173) (lf 137448483930126))) (node (node (node (lf 109962438312080) (lf 115461874925636) (lf 109962438312080) (lf 109962438312080)) (lf 16845856947) (lf 1826911) (lf 3277179)) (node (node (lf 1286173) (lf 9002758795676143108132) (lf 1286173) (lf 1286173)) (lf 11953868503918762827842) (lf 8389484621) (lf 1116992771199516707)) (node (node (lf 12550791341) (lf 134153572876356) (lf 12550791341) (lf 12550791341)) (lf 5436448781) (lf 69827377979451) (lf 7748326142271943819276)) (node (lf 101716973740197) (lf 14832804037) (lf 3457327) (lf 8560090969007209201678))) (node (node (node (lf 94568470151309) (lf 134153975529546) (lf 94568470151309) (lf 94568470151309)) (lf 16980091067) (lf 1827033) (lf 1134986279256350736)) (node (node (lf 417827) (lf 7453376409769309945894) (lf 417827) (lf 417827)) (lf 1468220762757849154) (lf 16846332147) (lf 981897981551394894)) (node (node (lf 103915460010125) (lf 9224416980828165046342) (lf 103915460010125) (lf 103915460010125)) (lf 12322848423588720590862) (lf 139105000128700) (lf 7748515293456293724172)) (node (lf 65424633258023) (lf 1108007568553951430) (lf 3178821) (lf 9076689875064563744782))) (node (node (node (lf 927837191354318991) (lf 7305649328194964455450) (lf 927837191354318991) (lf 927837191354318991)) (lf 8523341855) (lf 16443580645) (lf 963862685005709347)) (node (node (lf 1368103) (lf 9224254840246463135794) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 139104933028021) (lf 1117024657037197379)) (node (node (lf 7583703087) (lf 135254024044626) (lf 7583703087) (lf 7583703087)) (lf 14027448465) (lf 3227907) (lf 9002956940865608237068)) (node (lf 3825655849) (lf 67626072629275) (lf 3195219) (lf 91269800181786)))) (node (node (node (node (lf 13355835527) (lf 134151559610406) (lf 13355835527) (lf 13355835527)) (lf 12685107379) (lf 9224362949183415074970) (lf 3285391)) (node (node (lf 1777817) (lf 9002902905366661087258) (lf 1777817) (lf 1777817)) (lf 1597507) (lf 1621361843598065704) (lf 981891932828155950)) (node (node (lf 128104447402149) (lf 137450899849266) (lf 128104447402149) (lf 128104447402149)) (lf 99740291179273090748661770) (lf 2039929) (lf 107761535320076)) (node (lf 1378133375436873762) (lf 64327135158341) (lf 3326245) (lf 7748326143371455447054))) (node (node (node (lf 1812062219) (lf 135253084520516) (lf 1812062219) (lf 1812062219)) (lf 1548349) (lf 14967070935) (lf 3383707)) (node (node (lf 103914386186381) (lf 7748524313849688014884) (lf 103914386186381) (lf 103914386186381)) (lf 117111747322053) (lf 8389533741) (lf 1080973869248479299)) (node (node (lf 1523884) (lf 8560199086184591867974) (lf 1523884) (lf 1523884)) (lf 121509793849541) (lf 139105067032763) (lf 7748371178268217606156)) (node (lf 12685058227) (lf 48934106587207) (lf 3309875) (lf 7305793436785970806798))) (node (node (node (lf 1171471) (lf 135254024044626) (lf 1171471) (lf 1171471)) (lf 12684992669) (lf 1777873) (lf 1134992876326117404)) (node (node (lf 10773132750418941878306) (lf 7748542329347709157414) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 118211393151111) (lf 16577880275) (lf 1135023662652096579)) (node (node (lf 1360121175547961382) (lf 9224471024023693590598) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 122609439694991) (lf 2089087) (lf 8560181039900245147660)) (node (lf 135802102669491) (lf 16711885015) (lf 3162439) (lf 111060204470286))) (node (node (node (lf 1225023082331250702) (lf 7748380193164053757978) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 17114325179) (lf 16443547813) (lf 1116985074618228776)) (node (node (lf 100617059377319) (lf 108863597101106) (lf 100617059377319) (lf 100617059377319)) (lf 128107132035269) (lf 9150688575524852891828) (lf 1144050653250650147)) (node (lf 7583703081) (lf 16174948553) (lf 3318163) (lf 137448349712396)) (node (lf 8120639529) (lf 138003542139083) (lf 3342675) (lf 127553684439066))))) (node (node (node (node (node (lf 548875) (lf 91270471270436) (lf 548875) (lf 548875)) (lf 12416622761) (lf 138003676356811) (lf 3195235)) (node (node (lf 936845489248256140) (lf 8560090975604278968346) (lf 936845489248256140) (lf 936845489248256140)) (lf 17114325167) (lf 15638257831) (lf 963864884028997667)) (node (node (lf 1035927981128999046) (lf 8560199075189475590194) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15638077641) (lf 69827109511223) (lf 6567680478356856487948)) (node (lf 16174686383) (lf 1522263958689046594) (lf 3178765) (lf 108861181181966))) (node (node (node (lf 11342651527) (lf 127555295051826) (lf 11342651527) (lf 11342651527)) (lf 138001394393243) (lf 14832853149) (lf 3252619)) (node (node (lf 10404369013426501148682) (lf 115459056353306) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1614019) (lf 9150634525732254580904) (lf 981891933230809140)) (node (node (lf 11879653541) (lf 7748542345840383574084) (lf 11879653541) (lf 11879653541)) (lf 113263389532354) (lf 136905641238745) (lf 1146892)) (node (lf 133053122248883) (lf 14832804051) (lf 3326247) (lf 90169483231246))) (node (node (node (lf 42333143965709) (lf 1622086) (lf 42333143965709) (lf 42333143965709)) (lf 4094074909) (lf 17114587351) (lf 711647908310794256)) (node (node (lf 104464276209806) (lf 134151425392676) (lf 104464276209806) (lf 104464276209806)) (lf 1026932878649893058) (lf 1639371844128178220) (lf 981896882039767116)) (node (node (lf 11068316686594672459788) (lf 8560235114981610897478) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 990906280989769924) (lf 1135045111048782010) (lf 7231925394598193938444)) (node (lf 134702591025317) (lf 135804653068499) (lf 3473719) (lf 9002893891570336563214))) (node (node (node (lf 87420906365063) (lf 137454523727976) (lf 87420906365063) (lf 87420906365063)) (lf 4228341791) (lf 1892581) (lf 963857187447529502)) (node (node (lf 125905692598437) (lf 135251071254566) (lf 125905692598437) (lf 125905692598437)) (lf 8486466154191170060422) (lf 9224480056519836713138) (lf 1080983764853276707)) (node (node (lf 11745419407) (lf 9224317903835385970762) (lf 11745419407) (lf 11745419407)) (lf 5436465225) (lf 1148555360443547838) (lf 7748542315054057996300)) (node (lf 855785096552530086) (lf 16711885001) (lf 3375433) (lf 9002956941965119864846)))) (node (node (node (node (lf 2483134469) (lf 135250937036836) (lf 2483134469) (lf 2483134469)) (lf 16711622825) (lf 120410684874907) (lf 3342691)) (node (node (lf 14295670941) (lf 7453367395972985421850) (lf 14295670941) (lf 14295670941)) (lf 1564861) (lf 1108013067185733798) (lf 1116987273641484332)) (node (node (lf 57727112241189) (lf 9224281861844227407922) (lf 57727112241189) (lf 57727112241189)) (lf 58829174317131) (lf 136905775308983) (lf 7748272099076415275020)) (node (lf 11879653521) (lf 133605361377491) (lf 3293467) (lf 1163278))) (node (node (node (lf 92369178460294) (lf 137450899849266) (lf 92369178460294) (lf 92369178460294)) (lf 16845889723) (lf 16980353229) (lf 3187075)) (node (node (lf 981886983952629915) (lf 135250265948186) (lf 981886983952629915) (lf 981886983952629915)) (lf 46734412161093) (lf 876619) (lf 963877534855512118)) (node (node (lf 15637749925) (lf 9002956971651933814852) (lf 15637749925) (lf 15637749925)) (lf 5167996997) (lf 1121531562716496056) (lf 6125012663782550487052)) (node (lf 64324987412517) (lf 134704738771141) (lf 3359023) (lf 7305712371992677990414))) (node (node (node (lf 95118293082253) (lf 115462277578826) (lf 95118293082253) (lf 95118293082253)) (lf 12685107381) (lf 17114587295) (lf 927820693310300176)) (node (node (lf 122058542669966) (lf 9224173768856100552742) (lf 122058542669966) (lf 122058542669966)) (lf 47834058006599) (lf 16174940336) (lf 1144026463994478627)) (node (node (lf 11611185293) (lf 9224317901636362715206) (lf 11611185293) (lf 11611185293)) (lf 990906280989720716) (lf 139105067245789) (lf 8560090967907697573900)) (node (lf 16443154597) (lf 1108007568621101266) (lf 3408193) (lf 7748524301755060109326))) (node (node (node (lf 113811198828687) (lf 135256305746036) (lf 113811198828687) (lf 113811198828687)) (lf 8523341879) (lf 1892547) (lf 1134993975837745182)) (node (node (lf 125355869667493) (lf 8560172053591711318066) (lf 125355869667493) (lf 125355869667493)) (lf 12101532535098593321028) (lf 68727329169461) (lf 1135026965952036954)) (node (node (lf 1450033) (lf 127557442535506) (lf 1450033) (lf 1450033)) (lf 14027448525) (lf 3187075) (lf 9076707888363561631756)) (node (lf 1107989974220161190) (lf 67626072694859) (lf 3342667) (lf 134149948997646)))) (node (node (node (node (lf 1368199) (lf 111061815083046) (lf 1368199) (lf 1368199)) (lf 67623924949019) (lf 8191345281055680184474) (lf 3244397)) (node (node (lf 14228553880) (lf 7748524308352129875994) (lf 14228553880) (lf 14228553880)) (lf 1548465) (lf 62129453998121) (lf 927837185984806947)) (node (node (lf 97318121824421) (lf 9003056040948131495986) (lf 97318121824421) (lf 97318121824421)) (lf 58829979607051) (lf 9150697582724241866934) (lf 84671790792716)) (node (lf 32439284441139) (lf 1089990970954113218) (lf 3227941) (lf 6125012664882062114830))) (node (node (node (lf 1006739467) (lf 127556503011396) (lf 1006739467) (lf 1006739467)) (lf 138001260109979) (lf 8523604055) (lf 3309947)) (node (node (lf 10537361549) (lf 7305712384087305895972) (lf 10537361549) (lf 10537361549)) (lf 11953832472922519257092) (lf 8389484589) (lf 981886979388424227)) (node (node (lf 12483674284) (lf 137452107808836) (lf 12483674284) (lf 12483674284)) (lf 5167947789) (lf 69827243499579) (lf 9002704739286475030540)) (node (lf 12416622771) (lf 16443416773) (lf 3506479) (lf 97866064740366))) (node (node (node (lf 112160656195725) (lf 135253487173706) (lf 112160656195725) (lf 112160656195725)) (lf 12685058221) (lf 1827025) (lf 981868287690563608)) (node (node (lf 1351717) (lf 7748524314949199642662) (lf 1351717) (lf 1351717)) (lf 118211393167559) (lf 16443662547) (lf 1080977167783411747)) (node (node (lf 846773498580074636) (lf 134153707094086) (lf 846773498580074636) (lf 846773498580074636)) (lf 114912858300615) (lf 1139548161054572732) (lf 107761535320076)) (node (lf 11437260579666835947558) (lf 8120901717) (lf 3260741) (lf 9224263827654508593166))) (node (node (node (lf 927837191354310790) (lf 90170288537626) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819325111) (lf 15638241477) (lf 981877083783626787)) (node (node (lf 1324083581899038754) (lf 7453376416366379712562) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 13490512069) (lf 9298276040563618513108) (lf 1135039055815114787)) (node (node (lf 3288703017) (lf 137453047332946) (lf 3288703017) (lf 3288703017)) (lf 14027432137) (lf 3252619) (lf 9224317869750525509644)) (node (lf 3825655833) (lf 121510733439179) (lf 3227987) (lf 107762474844186)))) (node (node (node (node (lf 13356032135) (lf 107764085456946) (lf 13356032135) (lf 13356032135)) (lf 103916399648923) (lf 9224371956382669815962) (lf 3482023)) (node (node (lf 14564139161) (lf 9076689881661633511450) (lf 14564139161) (lf 14564139161)) (lf 565315) (lf 136904835899593) (lf 1135002771930857507)) (node (node (lf 11879653543) (lf 9224480020227832070194) (lf 11879653543) (lf 11879653543)) (lf 99740291233316286277107722) (lf 66528440393833) (lf 108861046964236)) (node (lf 102816619602099) (lf 119311307530437) (lf 3162407) (lf 84671925010446))) (node (node (node (lf 5033287691) (lf 137452107808836) (lf 5033287691) (lf 5033287691)) (lf 4094124085) (lf 14967070927) (lf 3473791)) (node (node (lf 12684861581) (lf 9002902910864219226148) (lf 12684861581) (lf 12684861581)) (lf 125907840344261) (lf 7583932461) (lf 1117002666804314179)) (node (node (lf 1523886) (lf 111063962566726) (lf 1523886) (lf 1523886)) (lf 112713566560397) (lf 140204578660539) (lf 6567788564747913576460)) (node (lf 12148170917) (lf 65426781003847) (lf 3326259) (lf 7453367389375915655182))) (node (node (node (lf 25840603766799) (lf 137453047332946) (lf 25840603766799) (lf 25840603766799)) (lf 16980091053) (lf 122060556402896) (lf 774706000279396382)) (node (node (lf 10773096719422698307588) (lf 111061815083046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 127008023044231) (lf 16577880243) (lf 981902372551442467)) (node (node (lf 1360121175547961358) (lf 8560235117180634153034) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 8191291231262545068174) (lf 1720444884563509310) (lf 108861046964236)) (node (lf 135802102669479) (lf 14564384921) (lf 3211591) (lf 9076707889463073259534))) (node (node (node (lf 9731956877) (lf 91269800181786) (lf 9731956877) (lf 9731956877)) (lf 12819292335) (lf 15369543845) (lf 1134999473396146216)) (node (node (lf 96218610196615) (lf 9002902918560800620594) (lf 96218610196615) (lf 96218610196615)) (lf 14027399365) (lf 9298262528114529304756) (lf 9298086866831360507980)) (node (lf 7583703057) (lf 14027399313) (lf 3326211) (lf 84671925010446)) (node (lf 12416639157) (lf 138003542139035) (lf 3318163) (lf 1261594))))))
set_option maxRecDepth 524288 in
private def p18643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4a538c46b0019187e30f846494df17a416a49bd85a626f41c34a6d8b7a25f2535c20103d1071e0e38119142d29a61f5809694cf072c0794a65868a0b2a517c1ad01d5276e14080ce8c730efc40546218c420b92317c00f01bd164615384d50b2118ae2a584cb0985189e05b805a8c4711fc165462186a20c7230fc5fb070d187618e82eb065a0b1a30bc3330639180e1a982d48a1b14341c5855d07da15222ffc2a7145d17c610389da856b0a7c15a42bb853e0aea15cc29f05710ade14f82b681bf034406f42d385420b4a071c0d101c5038606880e081bb034406e431d85460c7218fc2a3063d0c6e151831a86330a8c18c432185460c822e5c6030be100262e580088b7f172c2df458f8bfe163a2dac61f0b69171631585c48b9318e42e4460d8c3a188a2e9c6270c2d162631385888aff18bc31044658c1a1192146c5d3051900262bf8008870f0a941c3438b854a0e2a531c2a70019268606a89a0833703540cd40f981a603e207bc0d301ed0b5615082d493f310fc4fc4a0d854e28324fdc2a713f527a615389e893bf081c4ef42c7854e0b1a193c2ab064d0b1615382c485970a9c1654393855a0e4a1c8c2ad07210b0e15382c285cf0aa417342e385520b8a172c2a905c90e561568394872f0ab41cb432585560c92194c2ab0651270e15389c28b0b09742c245d1851a17442d4c62b0b51298605b80b08b9b173414649bf80fe01624d5c0d313550d9615083bf137d0d861b2845706c1297e02089bb865e267a31ec03f137516be31e85ae94bb0ab44c54a5b8556262a52cc213028204f252bc167003601da52ac233027d26fe1f789be94a7059c00d810894a30aac2394a4f847204fa526c0d51499023e04780b0949b06bc06e4a4b88de2872524c51f0a150cae207832a948f053c1a746298c3a18a24dac0d1136918d630e86348c6308cc0d5419d81aa06722efc5b90c62177c168c2a105a1267606a899c948b0d444e640fb8542034c07d4a1b81aa286a2bdc465001215ec306457382b215ca2b8c2a105aa00242ef86310ae116862d080f88c1f183c232498f88de119c16346098c12263a303c0d30c0d290e0c58086948311042b54a3f8136025a51ec2610ab127e61b789f894770ddc211845e94730dfc04349c388ee270a51bc45308ae0d2a51ac3db088a28ce1b8845e9463135c15683ad072928be1a582c4945b059c09f4a2b867e015a2c5c6030b150db60bf836d00f528a62698475144f120c2394a2585520bdc1634a2385ee00ca2c8c47b08e5160e2c18590859311fc1644a21811a00d22d5c61f0b55287e0a780ee943b005c00646258c62189250dc2171339286623e84f88333034c0cc4a15854e285250bc47d01e128561db8a1493870c14163498982ce04124c1c98908c9181623e89c28a03181423244ab88ca260c18e44a98956119c25444fb8a0211a427d4a1588f60b2a2eec9910bb9284e00c800c9423166c2ecc5ff0bb1175623285d50c5e181211bc4e3046e06aa2fcc2a3007e0c722bcc0090bf218742bc40fb8b4203ea507c44b08bd0ba615482e8941b11dc1654a0b84ba04f2504c2ad079927f621389fc940f094c502c277053527de1db8096882f27dc20b4a0388fe03c2500c47901e127fe08c816c93fb10fc22f4519854e0dc421f89fb0a32117c19183e1059527ee2108423059527e6191835e8b9f173c146451986e2146422f49f787220e4c270841a93eb0a9c164451985e60d7a28ac51508da14624f9c4df035127b6238800c8c77110c05845ad8c7216b2300c26313d9161621880530181114622886010b0a18ec2af49f187c2025a4f6c23f03e6065c14689ed0361170631c85c093df0a344f6c5c10c72173a4f5c3e70a5d275600f89d48b1b189c2c649e988ee0b224f3c165027d279613b813e93c7136c23949e189aa11ca4efc0e513bb095c0e849db84ae062414d49d9885e156a4ebc1c5023203c24e4c2a713912756246810893a706fc0d449d189c611ca4e7c27b018d17de2f585f6939b0aac19549cb846a04fa170c2a905c110e621c855e93930eac1ca46338c4e18ca4e3c2a705ea0b824e2c14f00a9185631786149387073c07946078b4203da2f1c60708c9169e2ff85e28aeb15d4004459f8b26167a2bec0090af715f42bd45818b02169a4e0c2a5137d26ee1508353137515ce069857301f526fe16a838b137b177c31885f4937712bc4cb45eb8c4e17aa4dcc2bb0adf17542b7856d8ada00224dbc14f01e526d600980e2934f034c4d3459d8b0216724d9c2ab067e0b2a1c4c2a5071126c64c885f2931b00244c680e28bf717fc2fd460b88ca0e2430589af8c3a17e22d0c4650b4218c430349ad8bf617fc2de49ab821e03e24cec465133a06722b9c5a10ae616e40ce49a9930216e20ccc1990b7215cc2d080f8934f07540ce49a58c1611922c9c62f0b25268e4d0899d08c926860d7819a8b0f18bc2c3499f854612bc4c94983930617aa4cec60b0b7718742dd4999855a26624cdc07f002a01ca4ccc3ab0595265e2bb83208bdb17fc2f6499585460cbc18f49938aee0c7a00ec01d001915de2bb85ea8bd3261c2f449918c5e17524c7c2a308c926362c9862f0ad9262e00a800c9313181c4c3c6310bbd15de2bb89858c1211924c1c6270c11260631885a092ff034c07d497d81aa06621c2c2a50709) (ReplayFast.packedGroup 6 0x80c0834bbd840e07fc0834a67829a299a5ddc3f307152ee617d8b06976f00bc019837f14850f561a9857087a30f5422a83d09473113c06749ef87e60e224c7c33f131d05561f083d905cd054e0a98155053506ce4f781b291970f7429448b986520dd434bc43f06c5193e05b80aa823b046c00b8479090e04740788b01020e09fc0ff8ac48c9722e4465869702c2059c325864f176a04f40a78685802e28e410482030d0a03c2584c14f027928e60178a3916112dae3db890906a623f24ebc289089e033234bc64f027d194e21285588c9f232c327816102ca04d434b865305351a5e45c88cb023219960e280ea8c9f232c00b864e8cc311fc4eb464f9172232c5b5813b119622e40a68149053609dc32580170201192e45c811b1195191e32586650cc2191a325c6970c960194327469780be198434b4bb5827a04fc0a6814902ca0a6a39fc14f0e7d2ece1b984cc976311e45d7c48313c51cfe09d813d168e1cfa29bc2ed056d14d629a85370dd92eb6229834e8a7f110429f856697570a1c13e813e93cb09fc4f24ba98a8a152426a855a974f11fc5cc4ba594660c9a5d1c43d08be0f6c1ec82c8973b28d422282c907b2117a519c47f0c460ca416383e1087e10845194b9b864e273417282e9170f10f45c3466180c601843304a1f968e05b239fc14f143e1cfc5cd80f2973304f409d80ef01e62e641278b9c9737093c5cd4ba1847202c25cfc13d02762e7613c8b9b83060a6a5ccc0f3040e03ba5b1c1c514e304ac078473f829e287c10380f28ca722e40a6873f14cd19263248655097a194a467c01f16c51b6608d86d8919b0f9c298473f94e222e423e80d501a605345c9813d04a6093c12a822501d603fc46788cd0a9a008c348865d138a1cfc32a4b978852117a37bc1cb169d1b66077825701e11b5e00f82e88d93053409e468d829a04ea342c467020d0d3634286d7097a1b621a4c34d08b60d2225fc4bf0d921a0c25e86cc897f1a3425f84bb0d211a3637b868c9197035406988ca8def130437b473f808a1cfa37ec25302791b8e289851b07ba14c2225c44b0ad51ad635a86e30a121bf25cac017024604022fbc3ef0bed2e4e09f825102752e462258568971f088c5c6c0b9015517462e88110971704945754b898702064c2674b8787b628ea2fbc3210bee0e2a5c2c23901652e0e112813c97030cf4179845e820b123400f810496ff04ec13b8b7d84022dba082c105040204fc13b8b7196e204fa5bdc449019d2de622680ce96ef110c0674b7584f6033a5b9c15102792dc609d8b6f8312094414d48b981aa034445c4b6d84020a6a5b5c11913ae119c0824b6993ca04025b3c149027526c64d882ba8c9b011432649b193620e225b2c4e507252d8e24682e496c30df42664b5f889203225aec3d916b7111422f4b5984f6110c05480ca96af12c41fa8320932f0a8c4cb4b55830a04ea5a9c3dd0a5d2d4612f8558969f02fc0484b4d87d614c25a5c301094d2d262068328968f04ec13c813c968b108c214839496870cb45a0c351064d2cfe109813e967b0aac0064b3b806e15f259cc5bf03352cde1a882d0966b042c0784b3196620aea599c23902792cc606885d48b43034c2d04b2f8bf60e22596c3f107112cae02083208aef15dc18c4b2980260ada593c9a5164b16ec4be4b2384260fb429d4b2182b204ea58fc1ad163b02dc04c4b1b846602ca58cc59313692c5e2078328962b0d3c05b80ac96270b740064b11867e0c9a587c3ad07252c36257831c9617138423943cf89b60f3a584c017023600ca583c01905c92a3654684c8960b004c15d4b03821e03da580c11b01dd264e151899295ff074c0d681a69573042c55c4af981a2004c57c4a7994f22732577c10b02822bba57ec2a914252bee00c82e695f3175415c4af781aa119257ac3ef07152bce069898495e303040484aef8026037a2cac595130203e2576c11b15d5284600982ed14212bae00b810495d3004417682b70bba0b42573c0c104b2025a572c42108352b8e27189d295c3061c2674adf88f60ebc56ec2f313e92b6e270841107292b661df82d495af0cbc15d831f15ab0e641f6839495a7074c0834ad183aa03e2567c3bb159b0e641c94acb88222a2a564c1d312fd2b1e156800c958b095c561c18105352a9e2a48543084a2a9a560c39d09e52afe0ea897c957b147c278481d902a0e7440e4abb831a133a55cc1ad01e12ade0ea80f902161824078411d890e047255ac3bf05a5047608e810495670e641f6838895630dec5214aaf870e0bac1dd82e6955b0c144f44aab865e0aea554c5490a8209542ad4aa784b6156a552c2050a592a8e270839507260b142018a9294230adc50880de8c3b0d4c30e41ef865a0b120f5c1ef052207aa30ec61d05a12a860ac897e953f0ea44fa4a9d874e0e5254dc47b07520b2a310c2eb0c412a660ea8782952f0fb41dd8a8a952b0eac4f44a9387b60f4a548c3f90806117a547c5470ab60a3c2b54a8d8c2a1402545c4e1072d15be2b782b695130d4c2d382d48c1306b44be431d863a17ac3044a8786f2133a542c373099d2a0e29684a89503135423a847294ff0bdc4fa4a7d85e20b922f4c5e90641260e4c182d294f70cb41cc82ca89570a8c19784aa94f30fb41c54a77854e11dc2394a7585d60e644fa450b8a16126407c4a7385da)) (q (ReplayFast.packedGroup 6 0x37a2cfc14102b2167a590c10f1641190622385688b0707544ba455f89a632d2061c55f0186160c3204cb58a4213f2659c14f0c09132619b84c89853034c6144cb1845a04da576c6d915da046c580810701e2060413f8bbd05352cd659a80f8995f2ef45624cad84fa15aa655c4ff09ee082c5a94c8f81a6323a654c54b035a13fa653c141166532960a7857316111cf6008873c9943004c6504621865e12bc310454f8a9e1502651c4af11bd18862ec85ed0c422ca2189c0010bb217ec18982ba994303446004c5388260ca2467c16118a5166e467859a993f00e43864c5382ca314a64ec5a501f1300614f857a93730a7c4dc4a5f87e2297a2b9c13b042615ca582cc0105752abe2fe85db155e0ae2467c5d90bf6300458246d7939a0c9c19188cf170e1b5a4cac04107e212bc4ca4c4b8082312a5eec04106a6321c5ee4c9b933601c409f844d04f6032a2f4c3530bd2180a64cc22f027d187e1ce861e965b0e7459645d58542175259bcb3713352f2e2c08bca992f00f439a4c95889a032a3bac77508ea1dc22cfc10f0b3e2c0a5e4c039001126a62d285bd179106360c684d08a6f0cdc29b497d935225f2649c5bd033530a6614860e8b3706bc2cd485f895a217a648c413139917562ea85368b2b16540704c8f807a15ea5a0c32d16820b422cdc59b0b7a2f42646c2d11686301250dc4ad1435322e25689369913043c2cd85a51643037c5908b02945f16fc0858a2f0335131e2f985fd0b26131a643c2a10765321603f8054990704ac3324ac18a9a2b020efc1df021132062f285fd14f12dfe233816714a626245bf8a2c98ff1674263c5bf17a112d61ce81af0969130626084c698fb261c59b4c7b876231e618182c498ef08d409e457987e201042bc4c7583c6294a620c5d9188131ce114829a98e305445f64c6f88a611641e64c6d829604f2635c0b7012531a62348229035609fc09f4c67843a095c09e40a5816a0292632c327087e1062081c1e30205318e12b824f027931861bd834698bf038c26484c18ba6165a25bc54d0a7512d600984c1096a12da4d6c9ad070d317613f8ac498b7021402c45df8bbe066a05fc0bf02a2015262cc2870a25308619d8c2082ab11a423383c102aa0e4a5adc9cd17c62d6a62bc46b1439314e14d81df18a5315600b810698a7048c0834c5188860322592c285019d16660708b250b31313e1438568989b10942a94c0198020e22625c3f1063d311e62380e0989311a423385170a260f7c22383cc988f042c569897c988b078c0d34c43841e14c2620cc01057530fe25787dc987b12b43f94c3b87fa0ca261cc3b907ca024261bc42108520ca218cc32f063130d604d8032986707545244c318b4e17ec53c415f8b5e057a53cc2d506a229e2617c235181917762ee82d2964305045904c1b81a2306a545c40d16922a2c4e64c2d8842117a17dc01905f60b9a189c3130711268e11981a88baf004c14f81af134512de15d85db0bae167430684b701c5130600980d1053e26943078b310c1a167427984c101c512e62a684c8862b2f9c307431186220c542bc44b5802612e425a80e3158218342cc47e1895a12bc3f04c2b87de12c43054c298b022674613cb3f12fd268e0718141027a084c4d145858b0a309609e8c23968e08ea3ddc4ad0f752e0e0a88b8298430d0422f4c1f970e273260ec5fd13dd306e3058b3118030fb419683288af315e41c4461d807e1872593c0d5164d187e152861e8adf0a7c2b743d5807e0f524d1c0d1134512ae25784aa84c7098c6004c1981aa0eca342c11b0d092cc60098b3097470a9c5d14b9d854e2e725c0c2f117012f9e1508be696d305945b44105820a27525a5c4771695305e0b08b6697ef120c5fb4bf589062fd24c4c01b1311305623d83b713e9304e272839696af01045ab49d389ca274a511c01914451b5e24686d6977312145dc45678512159a51cc28914712d361088b4c8a7f09f429f4c1189ca06aa607c47f058d303627281a8947b10cc51e4c0b87da0eec1cb4c0986ea021a603c42b0ab130161768b2898070a4c14c81e6883f08745ea441d883e114c20e4557884a155a0fdc1fb0b9d300611f81f305192ffe2338339058e0dc41934bfd8afe13ca225c5470a8a136c2254bfb89b2070c0d44bf9825e03ba5fbc4750a4212825fac4750a42128a003c007132528460878a10978f12b45e34bf383fe07b25f8c15508bd2fbe0c08156843f087c0d44bed843a04f25f5c43d0799260e15082ed13052fa621380c0876700f400443af875e0ecc22f4be781a600225f2c2e706e20ba225bc4b709e52f8e1948be186de27325efc4230695266623f899895f70bdc57d4bdd8bde0c825edc233037e068c0d4846914aa2db609e80f1030209fc0a68b6c97b30e6404c4bd7846604f22b3c44f0acd0cae155832a97ab05a40b1829a97a706a40ff81aa97a3038c5aeca59033528ce1918a3295170dbc2708b4509c22a2c5ae8394861f0adc18782d085930a9c1644b31853e2cc25e7c48314ed2f360b4807f0536026c0174ba9851e08bc5d58ba88c170a9430544a5890a0bd423b84a4979716fc5e4462f828a18ba5e4c97f033a2cfe0ac8b3e8b3f167c06f45778a4213e2003c005000e12c42bb4bc78a9a2a325e2c4750a42129a5e1c4d9034d2f060d680948443138c1108542977f) (ReplayFast.packedGroup 6 0x1a940fc80790c96087435b823d01aa19a413385cf0b9201ec10d865b0a6609842b285350de104460318049008a010c32580d101aa1ac40a3866904da057410e813505361a240f881b90b8e170c2d585c102221a940bcc245036104460f880d101a6081c088415d828e19a43258b1b00c6010c35b864b01a206ac0d184df09c6159437881150536096412d865b0a6a028443c414780c6010c3258147034604540de829a822b06dc3254079941602c40634063808a03440698165100d0126022804301a2034c024865102fe1b9c0318079050a059433487a100c22a143694079809219440bd8677008a05e4344813500c60454021864b01a2034c2f8829b02a2068c07e87a100f21ce208ac64b040e0452031c045009219440bd86770086018c14889fe80c7012432881790d1205ec33b80e5029a011409a86b702fe1b9c021864b01a60a6c2948bb5050a0a1c0d2866915c22a1437884e308b61b4c2ac80610a6a1eaa024c0490dce05f40318676822b08040d140638c8a008c00640458d3601140ba81730dce012432840458d360454021864b01a2034c022865102ba19a402f815b0b6616a42e28063043a08a414d81f103721ac41008111822219da0dcc1f10323035406981d680c71a6c0698115008a19440ae866900be056c2d885c90b5e010c06480d50d6e01ec32d8191147a1bb412185cd03e2018c14d419184ba04da031c0d50d3604540ae866901a60114328805f02b616c42e486b700f6196c2da85af0192018c35886b7147a1bb412182630b9a1a940fb80890cad018e35b869b022a0114328815d0cd2017c3258b1b0192034c14181e10de21e5c3d580a100c614d20aec13f028f192c11989ce822b192c139826504e21bc435b86690466275a022c69b01a601140ae404980860122064c9cb0c9501261c084ce808b192c4e58043027601140438051009e0544362865b17121b9c024807d846602c2024c5af0b62172432580d509761bb42aa855908a60324334804918e61adc03dc0a104820862024c64b03e206e42e682470d49011622d837b07021b1437384bb16a21bb2021c64b052605bc14b8435008a19440c9818b031e33ec33b8043018e19a2021c64b19f61a2434d80d101a609c40ae85b1009216b4021814718ee093412586ed00c728f432d40498dce1a2406885b10b5e16b4024865b049617340a381f903fa012c25e86a50dd61b1437684f513b101260608431086612fa022c4350d360a5c0b7864b01a6018c33b818903221a2467d86e700f619a402f827102b616dc2c5836d00860114024865b0d8a10c40604063886a0a4c325807d018e033c51c8cfb0de2052c031407d8532042c21a869b02de0344069866900be09c40ad85b70b66162c2d485cb0f4201f408a811115d60dac24881fd09161aec4f586ea8b9710d434d80d30cd2017c60b87808873034406985d0886b060c0c081610c960d541b4c0d101a6201a1aac1bf01d501ee14980c680c70a5c32580d308a610d422684490da6304c36f8cfd0182196c031869b02c2060434480450e81018e1b4816f01a2034c031827302ba16dc2da858b0b9618fc03d8355087201141df868902921e9267ec64b17b6295406880d302c222ca67dc233026d33e60c9808699ef135c1c9847b19cd33d626b83948a5309fc0c3829a87cf0f9c2944cf386520e541cb842916b70f645ad4cf188420f64677c43d08bd339e67389f499db29a427e4ceb80760cc418f4a0f97c6283c4e64ce9970e0cf451a89cc99cf0b2c5c38394972f27d416383d9172d18ee31d80aa99cb0cfc16349bf830226fa671c14117ad2c161ce8b04942f073c50b4ccb97c610c41a744b9866e12e2467c48b119d046e00b811a8bd300fc2f44537802214da63ac2a10af9274615589d095db005c576468585321a122bbc4750aed2c2e2458c7495df11d46654ad7855a2c2a535c4dd18890bee24282fa806301fc00a803094a712bc56b49bf81660a140b641d1841207424c4caef137d05ae00d800d08de05aa0ccc0f3033203ba0b5ca53131228b40b5827714d50076154801c83bf11ac4c5416b8916006c0b381df02d52aee52d87d286fb0df455d4ce1807a1f725a1cb43056d3156243812518a9166e1ce859a99bf073c0978a1682d726240b3816b16e12c162fe85db160933760d680988b37004c2cd4cdb825e280266cc2ab143915de269857699ab169c5a04c8d8bc217942dd8ab78b022ada4d6c3bf135926f61ce89bc8147028c1c54bcb85da32242d385d919192c061df81d51796320236cc1cf09fd046e36c811b1602052466a4b35853e1194189857a957f123c23949ad935a0e1c2fa85fd130216fc55f81ad032e2cd24d6c3bf135a269a0f2c3d90a2d05ae0f2816b0211335e19b874299a30de46684cd596d20a6a669c4a719a306442674ccf877e0e1a666c2af059e0c6a5e4c29f00222f22665c4d30a4213da25bc4ad096d32a62dd8635033632a429d4cbd87e2010414f860b197a264a664c3f307e22512590c5811641331e1f989448fab227c01e87d4998b26042c98b20998712c448e4cc1844604f2595c3f1165515ce2b9813c833306b40858198984f309c4d34cbf851215aa65ec2b30af532ee020803d0fb12cb601c803d0e1d131e0d784c7165932e61ce860a996f0fc44704cb590da12c442944c18982))) (q (q (ReplayFast.packedGroup 6 0x1b3435086950d9e19cc365866304ea05c403c40478832108404c404580c605bc05040058c96028411a821d008613a42ab823301a22fa403a806100f6001402284bf06e6011c2a6804b0c8603344c58cf88097010c32580a1046608d403a806100f6018c0698333066e23845d288d2808f1974366804b0d21011600280630086192c0508233046a01d4030807b043a13a42ab80d117d208a40a4829b036a011c572841d0c46045402282050d521b6c27686f8808f192c03180a1045208740a4829b000a010c119823500ea018403d84e90aae03445f482ab174a0114023898b1811011632581b501a6011419b86a109d61b2c1088090808f197436680470ca9001603180430c960284119823500c20874274855701a22fa41148213000a034c231872f0e8a12dc2a686370c5a19742c78615014e05dc0a081350292131434f829b04e205d40f881b50d52091c14685b502b6017402f8c090ca905de021864b014208cc11a807500c201ec25f813b06e62b82068c0430c960284119823500ea018403d8063029e016c02c842708362cf40df802301d50336341864d0cb101ee21183230835018603180750c96028411a8229043a08cc02180d100c20a6c0da8115040201ec32580a104520874030829b008608cc11a807501a2018c0da8115040604ec0a78be9012101860bc864b014208a4119807502ee03340318c170292010c11a821d0426034c030417996ce018a0bbc0630292058c09d4117836a077408a40618306061c0c2811701da155c1a6864900c21ea2076c1c108fa03b208bc00501a6118c32f866d11d221fc053858f0c6e12f429d40d182f2107203ac0a10086034421f8441088610f40bb8401101a192c0df864b04520874069811502f603ac100829b0306063c03a8647022e1ea20bdc64b045208740698149029e0a6c0b78a3703ba0814473874111be0ccc36786cb0a0a1b0a0bbc043087e192c050823504661074193817702f606d4095819082f7028432582350466010c20e843f064e05dc0d98229043a0a6c0a48b9f037e05ea0d9c64b045208740cf8191040206865b78b9e8323115c22980f108fe291c075416f8c9608a410e8c170536076c325822902de11a40d08b9901e204d408c8b7082df192c10e8229034e06d40b74177808610f4220864b06d205dc26f81e30916146a0bbc64b00860da421f80a1046a08cc20e86d701a2231406888c90086110c21e843f14ae03440bb863901a2199c368869900ca1e9a0bbc043087a110c220864b014208a410e80d1026a058414d81f103b618e433386e50d0e1ab413a85070d6a082c10786a30cea09140bb843882ff319c606417398222fcc60640a1814204fc0c88368828f2b1463b40a18c9604fc0b2816101420a6c0ed81468143192c0bf8173027e0594021864b03c6290405082210203097c5f640a18c9604fc080819101a206a426c8b8d10220344050854d118d0286068813d04ba097c32e866f0d72028443b41b18c9606d40ed81108323192c0c881a3035211a45b64191837e192a0b9cc670c95040609f80430c96110c142817302022f6c065417f98ce068a0becc6713e505e620c8423064d05ce09f828516ee010a0a3c1b70345013e0c5804f02ad044e05582810355012622c83d2808b15344694043809204fc325804300c60124364804517aa06d410080f108d206a2024c063008a010c325821d0452051c024811302df305c14d41478c9608a410e81dd17aa2d9c14d407380e232540394113808a192c11481ed0093192c11a81130d36051c13982710091051e02282010cee044c34d8171040a1bac0f8864b033e1a9411a804300ba034c0ad80790b5e1bb42e68a3d048e196a089c0450402192c0cf807b00c7034440640458086192c06886b1008a018c08989cb022a051c58589d5027e08a41e885650dbe1bc4284880e828f01141b4411589ca069a089c0450086040606880d302ce22ca031c11500c6010c3258c6717a90356114813e80c701140218063040e192c09f822916e1018e358869b04d6017432580d101aa034c33b817103ea056c2d985a90b8a044c0ec8063036e192c0e1850309220344069852b116a147c375406380360402022c64b037e0112024c6690ace1bc2022c6b10222011432582290d4a07cc0a3804300ba034c0248bd505361a6c0b7814902b61a242d782450b9901263588111008a1a940f9804300ba034406a81910b8e170c2da85c100921a6c09a81790d11012614c80d302b605c40ba81730cee1b9c328812d07021342022c64b046a08a4137826d0de219a422785688087192c0318049008606ec0a3404380c6192c0df80490222010c32582290536018c0248045026a06d407980fd0c9505ee07680fd88d2069a024c063008a010c325827f02ba0a6c0da820100921adc03dc13501d50126021804504fe192c031815d053601ec33481b50406195c352804901aa08fc13381fb01fa172410c415d843a1b220a3c21d034504460d1864a81fb011413f80630092010c325829b03e206d410282010d4a1bac03c86ed01fa08d409a80ed08fa155207ec6690c962c6c35b8b090142196c21980c080f709fc3258bdb018d01e606880d5049213ac0d9406380c6010c32583690222076c14d8c630c96010c03183690222076c14d821d008a03f433b81e30092) (ReplayFast.packedGroup 6 0xe541c983f70786117a2fcc3ab139211a419485f913e9182e226832a8bf30af467483908bef0a9c60a8097005200322b2c1ff0aca04fa24ec4b107ea08f20c3c51f157a061c24e459f9666167c52745e3858e27d41b781b286ff00cc017837f0615177619b85d5828a317a2e8c0ad16ea02c22e7c3bb159a0ae22e2c13d027608b411185c48b9b12bc197826c8b97169c2ec8b4305a117262098ba08b8311a420785c1072d171e1a9823e8b8b058414d43fb87f62a720aac155072d170e57380928b8311a42078043072916de17685dd0a6d10ee1ef809286bf10fc4fc82c505960dc4234835f07260fdc51a433385460ccc126428983522f4c562423789c608dc06689a281970a2406540c3802e233a032c43b00ca030a2dac3a3059611a454e45b3858611a41ca45b1855a0a9c61c809888830ab41558441082916be12885ad845e0a6a2d5c4d7161d0c0618089e88197113c06545a98852163e1bb845e87d70fac108852c8b17093c13c829a8afb0fbc11e453b89de14ea225cc91082608e4225457b864e146419443e9873e0fa40bd846913e915e61d48cf68aeb0754404457190420efc412446388c60b422b7c1b313e915b615182468a670eac29945678c62268c1198a55036e159662e813c823f047c091829a85fb0dbc17e82c68aaf0a54103807a8aab0fbc120453f85da0ad227ac03f06a613d2299cce70725055623382e9087e2f941c981551859142e29a85330a1514d619c83268a6733c44e6452f853e14ae15d899103ed021e0438a4316a914a61a985f88a1712144e34509854e2872283c4e5075a070c27f4505895a07ca280c9df006913d625885f689d7070c61744e9801e09aa268c2eb0591131601d84af0c2d12fe11a81aa897b08d460840dd821e0372255c03d01a110d6152843488cb26bc0fc4463930e07c221cc01301c110d61d2838a8867077453643d5842612da1d9c2f513d10e9600485fc87030ccc0e04373949218a40fc436d85a200242f240ed86a60b42002c00501d90dae0028b3a81a300140684369800a26ea1aac0050c3d0d360028b34863b00145e44315800a0c52188c00518010b5e0028c2a851b001465e4283800a297a13ac005197109ce0028bdc84df00141d9426d800a1752135c0051319099e0028c8684cb001463a4263800a15e212cc005130509360028bc6849700141884249800a2a32123c0050af5091600283d4848700143054241800a265a11fc005161908f600289928443001418e421b800a12aa10cc0050ad907f6002857483f7001430741f9800a26920fbc0050a0107d6002898483e7001423241f1800a178a0eec0050af90026002800883b300142b841d7800a18f20e0c005133d06e6002856e836b00144dc41b387620ed422f4007800a12c4003409f813e025a0d8c4df034d03f608c81b501fa03c20d2c3e314d1067e5018b6f01e5064e0df81148207122c08141918916078c0be418f8a5e2d4c1f18392830f1834308417d820e060c08440d58aaa194c06a855882f70f7c1f2839282f3137c622417786e228d416b830b08f627ea0bac47917f105c60b88895198e24ea0b8c171129e0fd444b417187e20fbc450416f802e079a0aec183005d056e13b81ec828f10cc2ad411797aa059c0f381ed083e05f2088c14f026d04060a4812701dd03b659d8c9c811f067c047804681ab0e9467a40d383fe2812068c2a50af903360ff8c7718ba272a064c6251302261c1df81d50a162ad2053c1dd036e069a050c475075a33d426b83930abe10f467683d280f7024404b842d018101d624284728097012c031c06307e20fcc495406392660fd4493404b912622441f7888e800b192c02584e3046a01d400289cb17a62f52002c075009600141f6864b046a138c2a4806300f60694141813d158604fa03dc04b0192018c025800507da192c11a84e30a920a1c0a34079846a2b8a031c06300960a4414c816d0191018e03a864b0096138c11a806302ca058414d81db035501d6325804b09c600141f682350202151a031c64b1396012a030c18b0536076c5ca404b8096018a02fc22913cd012e3258bdb0096192c0da807900be0804075405f80f2012c03a80610c9606d400283ed01a6045402f8329174e2f8c1a780fd0e7d01e602580750c9606d403c8a0300c2083414a814f15e101e6025829500ea01840a780c10c9606d400283ed01a601e4194805f022a080c0484079829e291c5f0834880eb05bc0d840618c96012c0da800507da01841948c3708620262025c64b009605240a6829b045201d413f81bf022101d606a864a8097192c0ae804a80c3192c00283ed01a6017c2728a9c80bf017c472887d07ea237202fc05f07e60fbc43d405f996e2202025c64b173e0d52023c4e5072901162728cf2808730dc5ad40058c96034c02180a104660874114823500ea018c030807b01a22fa402280050096011c14d814900f2017c3a188d1066e12fc0c980cc80bf018c32580a104520874023829b0292017a03cc0630c960284114821d008e0a6c0a482350086155c02fcb9f01d9011e32580a1046a087402186530c96018c02180a1046608d403a806100960114002821d01a22fa403d8047026a05da025c07b14662b9431140478c9606d40f880d3008e139408b81150a7e08041028b590096286466b88d08097)) (q (ReplayFast.packedGroup 6 0x33a42ea84d510fa0a8c15082a512760a7c49185910eb60b0c14e88b5079628a419384d5146a05dc2a745d590fa0a84152829f182a248a161c29f05420a94491847b000611841ed83dd07b20b0c27b84fd05920cb42a581ad0baa22f243ec87d053e0a9456f892c90fb21f4222843d05460a944e68960919f0a7c152892c90fb0a7c15288cf10fa19cc49648d1890a2a02339c33d0ce5233e358887d853e21f42c882d918291ac619386b106510d5e193832906ae1b92466c4e111930fe454e48c787921aea45ac43d088a0c92450c5b508bd225e15082a3053e0eac490489596ea04fa2b6c4af0ad9224e51c84488a67137429948918356093c0d3473d80261cf2447c9cd0dcb100437248818d6e27320dcc011037113e6424839d1085081e26a855109f10256103820d0129180e1df8602893f127c466487f895e1daa43ec2a50546249a43dc205032210620b1c16302d22b142c5813c8e07010401f870281030a6c5ea8080824f05240934081802a0204039418f875a063a43cc161103b087414d4439853e07dc0fd85930b0210e440cc0f9035a074c08a4817854600fc0ee453d807e0d4c1b6418f88d20e5423a81a90a7a063a40ac2ad145117de0e185f690270efc32085fb1775087e0de821e86cb0d4c1b24639877e3202287c3bb0c7113ee20980b282ab0f240aa431b80260c52144c383063508162348c690511063e2728393022a13ec102850f031d0ad62d385d916820ad2408c4af065e07cc2ec82b486870d0c16241098212069a1efc3df0d6d20261548a0880a30144558480784be2fba3fac20915891eae100820702291e9e08f8aea8f4b11a41018209034d029e11480a705351e860ed829a8f2f07544d44781986e0f843a2c35d08bd1d0e0ea8c268e8308345df473980823382397c3450589129e01c84a68e33034415281f284c3085c59c414784c2051a172cb6117660b9237cc4af16551bc600787088ddb167459044e9854612bc0fd44a7828a13a221bc437017f01fc05f446587de1192250c4a719a21282375ccd309411b9e14c829502ae3092372c3f708bd18ae1978aab056e0e64175862a83730cdc01b81b8821304240d546df827e2e0c5ea46d3839228fa29fc2ed0a7e2b3c16946238526188a212c4250ab50db6150836c886f058c3694411882210da24ec0410939194601f85c68bbb00442ee461f829a187a2bec4b10af9045e13f811685fb0bf4328461185ee18422fbc3b70bed0c662578318813f071404f41138456044a0cfc47f033d1b6e20785f885fb11dc17e46d980260ae22afc4750abd14f612a853c8b530f842d446d7890e2e2a227c44f197d092e151824a8da700545e6431585420c52131c2a304c51b4628b84470a250e1e15283868d9f1a0c67844498a36144c637868308920f7422f46cd830a287a232c465071510ee1ec843a844f1544113457183aa15c2365c82b03aa21ba364c85d03aa2092362c2a501a22bda361c40b08bd1aee2238cac8d73101c4e6456b975615aa35bc42319dd1ad6425885706a61e4a358c43f07fa0d5c22f462b95de18ac5fb46ad880a117a097c305155a336c0978a208d532e9419c833d17462e744e6466d94d6078c245866c897b10f41e984590835033625e80cd185d0a261198a55051204f2352c4dd072d1a2616582c706e206ca136c29f05da09b466a81f282a70a6c0a98127824e03aa188c6a5055a206415388150556205c14e86890d5207cc18983108d530aac6514689855a206415388150556205c34482830fe91a261558817095e1a941558817053a07dc0fd85930b7e1a2438c803b048d1a2615682a70d120e6458e81ad0386073c4098bd1100d1a96153881508d6004400987190e7e201a351c1cf01311a8626f856687c70f8c180469f8466068a34dc01500fe01ca34cc29502a2171234ac0b700a91a461ad83570366178c5c082ca8b0f0fbc0eb4437855a08e4527800d016601ac21b44518b0e264402682bb016a2f6221bc28516f509c621b8450844f089c2a1406584e20192344c81d103114f629e86528d0f28ec2038a368d07115c22e83cc8cef00ec11e467594de0c6a339c33908bd0ebe5888ce513660dc41d7466f854a07da336c1091821190615081f28a6b0d5c29a415588d205520bec5170a2609f4320410982fa04245de858a8cd311dc2994667816e0242331c3c50cbf0e8c22f43a588fe06fc1d281a68cbb1034518465b89ae1b6232cc47b0a6513f6233846d09f9195e1f682428b9f0bb42e78a728cab0d64193465188ee185a326c44d00de2c92325c4e50a65192627085328c8f11ec54f464587320e422f4c4af0bd1190e4fa863f88d20e4a2aac4b10aa9184600c8afb0c220b92216c42d077118f60e18bc28c730fb42f44637969a3122316c277050202aa311c58b050a02aa231c2ed08c5171e19785c68c3b0bb455a40fd83b603f211ac5a70bda18720c8c4e3046905e626f80a7002e05e424581e3032206ac2c5810885d312241e4839707260ba45f2843f08422fc2069c24f01a5187e0a48bab0535185e2228b9685f711dc17d8aad144a2ee41ec8429088a0bf422f4075855201d21d2c27701e62df407841e587c607921c3c3a5070d0ebe1d782bd080e0ca230ac4ad03f218d425b4235846a15960d48565035513461cc84d08c2311142f1460f89ba) (q (ReplayFast.packedGroup 6 0xc15e829f030e0a8c173815501fe0b6a15ec39f05e60b1214fc535079e1b941ad88a0853b061c14e853509990a761518852830f000c4e1418388fe1cfa001c18705460a944b082c300060a7c0c182bd05390b062a6890e857b0b041bb82bd05e61ab41c8418385860a7c16f848503060a7a161c2a1030e0b0a16fc3ab053d000e0c382a30542000c420429d853e05de1d5864280070a7c0bb8187053e0a741e480ff0546000c1bc84a50c8e0b6e465844710a10a7614e8187053e0b6c16e83ab084610fc20b42db853e0b6c1d582de85b70bdc14fc2a3053e061c494425b88da13f412d84f68583108c16d425789ca15920c3c2e104ae061c1bb82e5053e0a841608924830f0a7c15082c1030e095c171892485cb0be444742e1919e0b0612b818705820b8415e82e380320b8a170c2c1030e095c17b82df85c2119c4fa425b84b61562160c18704ae1754195833d06720cfc16e83ab0dca0fa42e14257830e0a9415083230582095c4a482dd87560e4212bc25705830b041ad832306de061c16e83230582061c1d0839085bb117c16dc42907210b06152829f031a24b215fc3e305e9063600c8a62830f0e8c19c833d000628d460f4183800605de15e82bf14fd000e15182a500060f64214845f030605dc19f81870cc6213a0c3c2a3054a0a8449d8647078e10aa0c1c2fb00060a8c15282a102ee0cfc44b893a82ef000c21482c10c2e33c44e6834a800727a4001817713ea119c583417782ee0a8c15282a1127627d4234847b072a10ac1e186b682ef000c19f833d02ee273420783df0b8505de4f4800311020f7407f82a5099a111c4b74003859203fc15282a1088a060c0bb867307ba000c45e82db05ba0bd417284471185000e222867307ba0cfc19680ff030e0f1415282a1000611843ad8947028a111c265818d09821a0424c868e830f0f7407f82a505422d2c16d894882ef3054151818305420a9449d82db02ee259c16488c1088a03fc4b1854d030e117c2a983dd169619fc36086fb0932257a0c3c32d05460a94001846108620d143b3814519ba317a0c1c445030611cc5a24183888a117c1e083c303060bf44fa847b0855060e2228323092903fe0c382df075e03fc2228183085e0f9c19e8323146a12561ca847388d2178a1f3c2df075e03fc2228183085e061c1f383db146a1b942da442f87b2197a1f3c2c505bd060e07f82df06e20dbc16280ff06de061c1d7838d065103fe0bb818705be0ebc1f383db07b227342178b1108ee103c164829d001a0e3c3738473030603fc099447396e204ec5c9829302ad10be0c382df07ce0f642b589cc87cf0b7c0c383e7067222021f3c327030d0f3e29a86e506490ebe16f81870baa14d41d783cf139a33c453f43cf85be17540c38691075f175416f818708ce0ebc1e2c2dd14c50bc61788c0e87470a7c41c438f89ca0e8c2b24357950a2a1c19342df853e0a9449682570782061c14e8357071e0c8c1d7846705bd0ebe00c8b9a871f061c14e8b1313990b7e1c7847305be00321d1c7ab043a08a40d04257853e0a844924189831221520c3c3af0a9e0eac0c341898a9a21620c3c54f030e0e8c17b848514fe0b142ff84691689061e0c483a30a9e042c0bb82a30542250c12b8aad127a0f3c1f3894108560bac01683c5030e28f45e043e788f62a6c4fa8a3715250f3e15182a102ee25142a5854d128211ec26b8caa878b0a8c150894112860c141f3842e84af0eac2a741898a9e0eac15182a10746153c1e4875902ee25141e184dd155a0f144a08c430a9a14cc23f8395117631340a286fb0dba1a4c276818902ae095c35543c588f614ca1d1c3a305460a842a783c902ee0f1c1e1829f12420eac15182a1128a0a7c49083c51282153426e810b000611845568c43079e119c23f839511760fb462686dd0df613b407085970c6614e42ae851303a616542cc88d511ee005c33643cf879e14444fa43c588f60ea454d83cf0b1e27d21d1c54f075e0e8c1e2442f892a24f21e2c2a10546250c0bb89450a9e0f141ed830507a624f4229843d14620f9c21743c58a9e191c2a78a9508550e8e1e083c505ee0e8c22f83ab06850e8e1d1872e885f25042a9854088570a84151893d12860a7c4908177128a232c4a0854d0a3e1bec6268553085610bc2d945418a9a125628f86fa879f0e8c532417782ee0a9415183cf12c1111e22386f50d7e125c33e4447888e19c4249867a888f126424a86bc82ef13844648447078a0f240bb84e10a820e341e0845f079e0ebc242c2f1003229fc162846706de29f21e7c44702ee0f3c24284e1078a0f24206854195521aec5474485854a216a17ac48505ea11dc37543cf88a611642a084e1079d150622383fd0cb215041528547118e0a7c61d833d125919661fe842f0651029605280988bab0a8415289488ad70b2c5c389f48a230bfc22f444785b20a941508a8b12910b6615082c3854624fa0bbc44705b20a84151829f124205dc2c88511058605da16cc44705b20a744f082a3053e11ec41942d985460a7c16c8c151251153e15182a512c1111e32e844708f6233a223c177053a135423985110587111c2b5417782ee135432c82c287972fbc09f42c385860ebe151829f12510b0e32e817785460a7c15282a110fa248c49d847b075e0a8c15082a510fa24ec14f89230baa) (ReplayFast.packedGroup 6 0xdd4007842b006e1dfa215cb0104aa0f1c3fe82ab115e28a4456435b86b610362098239149e2ccc403844b050e15121adc00f057e0dd4155840d03221e6401b800904aa221c23b8baf06b5103600782bf06ea0aac0c888830f32118401b888700122c144458a2906b718e444642bf86ea0d6c215840d057e003c38b42bf8e2e1dfc28c803704aa1ff415f80a28a331ccc3cd800f006e0aac28f83c704aa227c44e8a29113110ae1ad842b081b314c19e8413149e2ccc5d4840c88570dd41e1435b89223244209842b06b62492215c49108563244209835a8857004c3c3842b0e3d12461ba87fe86b70d6c11c8a4f164a02ca215c03718a60cb4648841303fa162421585d1016a329c026442b889a2e12206c80708950f2e0ea842a878b04fc09e818102da0a3c1e5437580b22032135c7a300221c12051c52b0145067632081338bf6169c1df8a78814719cc35840599516216c52d826b0a16067405183c5032220e419f8b110a6a0ca461d83510b220fb420389c107760cfc344846907da03d463d82f508be0b141ba8399145601641c4808b0282052c2f985fb006a164c4d4810b0266310c1008a4d0a2e1b2a1e2c50b04d6067405182c71071028e051849086db1e4451487928147004c051859b055621ac5148868833b064441440a587320e0c05240a38a3e18e41df81d50f2e16fc0ce85fb014509ae52d826a85e70754218426b8a160644135872705e600e4007825510c10bce1b683c505e61c8a1e2c36d055611dc5d7871b0e561e5c2d385fb08510db601c800f055611dc5d783c505e6209428f83c706da25e2179c40d09c22d241798394878b00e40078be70c7214641e3800f055611dc5d7886f06db0edc1e28c1506020bac3438a4506d90f1e0ee85bd035e0f1c4d045198072003c5f386390556141623b8baf105909ae0c8826b055614643d68709001e00e412a851f0f861f2451485050f8d146613585190e3a003c1b58c89106d14661358757001e0644135850b0a32153c2a08553055628a45458505125d154e54589308a9f2a2c4764519807a003c5f38639055620f45148518896b043c3174429999e29d455a42f3867210a420682f284d7142c135849190c211860098bca84d72a2c0c884910a160aac2a78a29175e12d4596801308c2154c0d7826b028a1c8a2a9c01304321dd40a2833705bf0b7c1354461802608643a68145066e0b7c23044b58aa600e401e8707096a1c522a9c01317ce2c14434454f8a9e2cb42a780130aa61fa428f87b28aa7004c412854110b9153e2a78039007a1c022a7c01317ce18e4435454b8d9a04ea15fc45d057d14663ab88f10a0a24d2285cafd108d0ece23b83b30d22142a163c33f16220ca423b8519058d14d629a8467131e26cc5888bff0f0114d623385348a8300f428f4535931e0cfc2bd408181022f5464c452b86b61ae228fc1dd0f2d144658c81f68a0b06bc2304485807a09560ee8c888363141c5188bfb04aa194a081c1e309be06c40d58485041608a443c8b71020513f66058240897f14b4552820b034d0fe61a9803f097d0f1e52c826a87870644444434389b60eac1c989c9078e0f0c1fc8a9105ea0d0a25fc4bf048113de1df843489db2a2432044d1807e15b2266c3310ced07660ec8a970641132e0fc81fb0b761674623418f8386063a260c62103e512fe1f689c8894f003c1b544a5930e07c224cc01514c50c8619085eb03f912560ee8c92890b137c0be81aa88e726440fb4465835a177a231c1f1198a07da001c00308c5118600184a6888f000c408437380060dca219c0030c2910c60018432885f000c2824005800600121b5c00306d510ae0018c28882f000c647426f800609ba1fbc003143509ae001826a87cf000c60c424d80060932124c00304910f8e0018af28433000c10c41fd800607f20fdc00303f507e600181f883ef000c0fb41f5800607d20f9c00303e507c600181f083bb000c0ee4009800600221edc00313390f66098802e879f262401842478006091a1e4c33115d10f161db8a0c87830e6455643af95fe038218cc003096207cc2f681f9135e19bc4c883ef065e0c6459482cf15e90ea600184b1077e11921d1c32f0a5104e65508138873f0cc433b8ad516610d361ce8317869a092c0da831713610de6087834e805b073c60a802d13ed0dbe23f8c8d08fe26b42688ab486b3070c31e8bfb012e026c0ad434f80061682151c55f054615da1a2c003066e14aa191c4dd08f2289a17fc003164d0bf61568a1c85f711fc32542f987562ab2050c1c3014101d623a807485ef000c25781f885eb0c0c28842f389c20d3c1a583a9073e283c5544121853604840f642e78fd625a41a9895085cb075442b42e38006181a170c00315f10b7e0d6845085b713741ca80430d490b660f184df097d0b0e0ea897d12fd0af614b816c854b1374307840107290a8e12a8c068543085c0cd418786b21d120aac3ab0c7e0b2a001c003074503fe1f083db16c9000e0aa80ff00060a94150894905460a8400182a51292061c17f86e5064a0a8400182a512921b942da8a3505b90a8e1d582c4853f15ec163429d87ee16d20c3c39f18f1055616c80ff81fe000c512846715f503fe0c38155053e0a7400180ff144a0bdc511847b169a111a14fc2a512dd055617b8003144a0a7400c847b08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19e34a80670c9d0e1e1df83868a7b149c37541038916040a29ac5310dc61154627452b83a61a7a290c4e502f60e840db809686bf0fb4219424b875617e4125835f08022c4419385c307d219ca152c6e507420a9228cc1f30b4e176429f45078a9a07e431a825716460112282c29b029604ea230c461194113ae01d8ca0898f00fc01d870689832f5409f43078472293c5998bef171e1544183442d812e10b404844b3895a243a002c005157210c224dc4ad12550f661ce83d888e716fc55b4461896225da0d8c58311c503f607e81b0878700441e142bd866212720f0c13b027a09e415e8c22818f275c06382810a3506c60f081b088a306bc2a685dc889f31fc0fd4437837e30ba0c7c4eb031d0fc641e8013101d0e360ea8385869e2ae417f426b84d6004c378419983aa06621bec14f0a96271206dc1d501b50d163c987010f06053c0ea8572861f053c03d42b988e60ae2184c1c5140106ee197849c8363305c14d81bb043a30320b9c4e5046618c44f28172831f063c0d8429d80220d12090c2010241096e233825a814f0874053425d8522188a12ac20d0aad05960b288788237315c08d402d805a285a125c33d0539081e01d870282c70e3436740bb831e141a027c25d009d006606b801880eb0044228401d8052024a00cc01914ba01d4009801d0032126441a407588c201d400e896f00322974103801d00b2213a057c3f1012b090c53d823c803b006424c801d002620e200ec07502c600741038836803b058c103801902c601d400e80bb062e1ffc1cc8b330282293c11c80af0e4a02dc36f8095086d007600c801d00ea25420b1c05910660954125810f02c5095600c801d00b22102125c05900ea25a2103c2550b3e01043ff416385da1bb42ed8613180a126c25981fa8177004c1f8804104960c3c21a4075803201d452782391666262c05d816308e22f541038b8f04be0c1e227854282c72ccc5278239131611c405d8bd502c6097c12e854707fe16c205dc0150262026c1be802f06120c1c03480ab016602ec361437d826230d2103c47502d214841be81310be2081c5ea437d881a0df45fa434187322c7a057c03b015d01d600c834100ea2974007801309320e143aa4341803212641a0846194ba00621a0c07500b21ffc1a08927082301042b6434180b201d44b087ff0082064403a81dd0b4a16f448883c70e8625cc00485db03ba18641a08974878700242f7833119d62b540da40758032126403a83c30031100e00780130e390f0e0078013070a1d5a03ac0750932006203ac7ff0a320f0c03a430f80822f9c2ed85ef0bca0fc418a8ccd061d0d0e1cc8b2e80eb14641a187ff008201d420183c71269100e2638afd12ad01d626a8075124a010400485ef13290f660048aae878b0efc41e434380320d0c009800f032212641c28746868701643ff84c100820fc40c8828315fa0d0c4104385802a2e0c03f808101360f621a1c4f711e20a9c282424b93622f9c12583210bfa176c1c282cf0db10abe11c8a4f055e2cca174c66912910abe530864f05120fb414283890fea0e646354289963a2acc530424586a600fc18b80090a7a09142f782af051102be19880ae84c708e45278a610c9e102c592401980321ffc07a8239149e2ccc1e2818102da0a1432741ef8472293c4df8b3283b31294301418d88222b2a00cc0190f1d03360ea82fe803300f413184e10a3223340ec801300320d4c41c83ab13920e4c1f68403077619d417a81ee8033098c066851903b2003c00984610032063442583430e3d00662708831107a006417444e98b0216fc3a141d9819a14641f384e8819b00f413184e1019a0b34295854506a60764009800f0a6a153c1dd88f1075627241a183ed15460cb433a454f89c20e4c1d588f08a6b1d1c1d589c907260fb429a41d98a8a098c0668353007a12bc0ec454580b214ac4844535877617a2066c263055a284c06688208a570334131c2630f1d1476222880884c7216c131851907e2075a28cc05910a513060c889088923004c494448599320a6a212c4250a8511860ea84af01b5098e131801308560634423444b95fa24fa215cafd12490d06257862a846b08d40f9426384c601641a0896119762f9c27443a3895e0e8a206c48317890d06131805906821e241e1c4af00820c521e0c14b05350d0602c826304ce17bc42983530df109ce1f8827284c7098c1a08afd0f9d0d0602c82630682121457e8946868332ec0c8834115fa23e425783e7078e205c2ed861b129616942de84d50e8625343158bcf12450d0649d8905055223441e3896284c7098c57e87d284c7016401e80d104c612141a0896884c7016457e8262868312bc0f94263868224fc1e08262868300f400485ef1082265449242df8912184215fc4af098102be16f821880df010401e8c9e80b32a2c02c80af1189016602c83c30826314c648806f0819016654580af00b20afc07a8341114d0afe2068059015e0afc54587350f3a003c01b82ab078e147c12a88a9115628a445243c380b202bc54588a6857f01641e140af857e12446298c91082610ac037c239149e2ccc0378053015d10ae07a834198a60d042098239149e2ea4636816c86eb314c2e4805316650afe20682bf06ea21da1adc51d0a29036e17f80db069d0afe52d840d06ea1c5c206835b057e) (ReplayFast.packedGroup 6 0x21b457e82a713161e3c2c38846856708b4333809b05350abe4b884b50eed09ce0ac8227827604fc0a082130a7603720adc1a702b606a2097c1bf044d0256097880d09320252138c02700f502560168095174e05045d2832d0fe609343f74227874a06a204ac4990f160acc24c87e10f2a1e2423f8783012a00ec3c883ef08fe0bdc1c2860d0c6a0d140cbc1d3085e17ec2a684ad08660e2c29c8197077615741ad412f81ea203423f812f04e62bf4159802d09ce089c2478a50844f11fc1598271095a089c15782e507090abe01f84ad08fe08d404a838d1299089e256847f03e207e44c389af044e23dc48684291209089e256847f046a089a138c2af04e10ace23f8a6717b606fc50189b700f6009c5314273825e203413982b3005a11fc533810116c60a6c4298ba50d5227945d582bf0a2a115429842cb857e303c16583b505e90afe19e833905ea15ba159c2af08fe12bc01f8235012a2522157c4af08fe08d44264273901a11fc16f427192da259c4a2836f121d04be02e812f101909b6204822d0165092e09f8149048308b414d422791f20fbc113873f0e9104be4e1817500a204ba113c03b0701088e22e853c81432bf405040a789be029a10ac0150b2d07a63428016825b04b4184406180c2005a0f1c31d0185076e022825707da0f520ecc32d0cae0ca20abc47b142a0edc56e85f7002e05b4348833f0a7e055a063cb5f018d05e6256829c81db1294076416b83aa032430e85b90bea17840b589a682cb088c5b94161885e17ec2a683f313de10cc2a285390736085419a82708267137c5e7410986a60902083c339067a06cc180845e820b1b6c12541038742170a067c1f305da000c13682b506a20acc4e683ed0a89005e00b880c80e72fec45f405f8db62bf4125401785fa005c3f280cf007e041c00b84610265005e3c781330026005c081805f00e6041426f81e305b201cc65a863102110416082886a821309cc3ff410380e605e40818105802e017c0838cb503b2214a081c05f12d5005e5258847019e04cc00b803f057d033e429805f90b6041c082813300e6033c08187f1077e042402f879e82131fcc2568812819f041c0398103020e041409980730026033c084805f077e21aa084c8af0a8e22c2067c03d021213dc435405f8026017c52a8bd702ca05840a083ed08120e2c06785f3171e164c14d80e303b606b434f416594aa2c6c32689cc82130fcc2b5897a820b1e3c4238073020a042403985910ffd042600f848d0266004c1ec8868820b1364246801f0212076c08281650ac904ce2848838824b21ac31c8133001200dc2e48640823f12b44364107832201ce039880c8187176c2f285ce80e7030c039850900261f1206fc23508d213f2061c2fd19b201cc28580c30a12004c496849106a600042aa8013126d030e285807319b2142420180c30916155a061c491002620d400984af078a13b2039c2fd023e1edc208811f0a12142c1138cd90fca1f8408380730dae030c11185a080e7122c00b82cd03f6167403985c50282037c0858aeb026a1682083c7e1020e121c0928c5503a6005c5b481f909960f6c4d781ad042604f41448bb70e8207a2083c7e1002e0b340fd859d143a11bc03985c50282037c085810716d207a2113c11f0fca17bc08f841119b2293c61f81f90bfa26bc26a82af060e030c5c78a39044d17f6599814103f616744da81af0f2117e619b80748823047c66c84110ffd05ae314821302d5104620887888bdf142408f87c48bd320b430e88268b1b0efc42b44c586a61312122c3370499047e17e811f19b2091401f8822848b047c66c856d1211047e66c811f048a00fc4b042458b3e091a08fccd9048a00f43ff8a4b006e005c2f481f9099626bc0d6858d05121a64109822d023e2b4c1ed458d807e16322f4ccb504c621fa122c50b0a12336412382450a19177e29f8c7d03e112ce66184b28bbb12bc4844595895a247227ec353007e13f4276450f8b56143c518458d806e1daa190c03f06a60fbc2588320878f051412642db806e0f1a152c2a505b50db61b6878c886b06bc1504245848a214a0fec35316ad074663581d11639010e26b804319e9029601e81fd0b1a0fcc2ca80a508691756056860b0ba11726256877c844f135411345bd8826314c66580b08b6b2bf447e43d9807a0f622d9c037192d07360e68b4e8b63094c04845a181862e3c05c863b1649167e25789608b3312bc4b5458f895e24fa286c4af125113e627c883082d70efc28640af808202ba04ac3ef01290186030816a8247026421085b080e71d045de8123006628fc1f0837e80c3059c00d858f145a04ec5c9822900c201ca2cbc07f005d14f623a853c8b2b09bc60e4591803e1234082805f17ae2e6c0b08caf0c9a1a7c5c787a08b1f059c52a4583884e1052047c4e5046618c44d1808f0c9e10144ed457b82da055a2bbc33b0ca915ce207832b162e2f8c1b184530c161b6c58a456b84ce18e22abcb83018604fc11787a68aa707cc1ce8c4104e915461ce829c8a9f0ca44e68be3175a0d8a2a3c133085d0a5e52a8bef17ad0a4e26c856682af07845f78157027e0a4c11d416d851e0a5c0b68b928a8b10cc52c824c86b70d6c278453f864e27342048672872f0bb415cc1f1130e0b4c56782b8864b0aec16a832d06a20c92021c043072d)) (q (ReplayFast.packedGroup 6 0xb442d405d807600442b6402d805a003c02e847d1966181450b81cf14ce0504097813110a60cbc0a380c90e49051e01d807482632cf4013807b047216f2091c5af098101d6008807504310176016800f00ba051c0988155024621aa0aac865160221420a3c3c5028e20f441b883b03aa12bc1b94147907a2c04419405d805a017409781318192218c257839d03e60d542238313059e086a02ec05d10a6296c3c7405d805a04bc26d8131011603d402e816d08ce0bb40dc88690e4e26f40a78ca50a960eec64181d30a2e2e7c31b849f006904ce641829a826300b4430412f801e20e2064c2ed095e173412c80010191022e533808b025b299c0808b630535022e26d822f0ac2022a094c00f1251049613f86e2824718740b585e508d211ca083c27510dd0326223838306d102be3bc80c90ef5028e4a085510eb1022e21285488093026404881e507722d346378516805b337c096847914ce022c14d8049045e04fc0ac886b03aa25fc2d185bb0059024e007883c810316640fa85eb10ae0cbc2948792809308bc26d8bb10ac215245538543028e048a016c60919b500160088004801f003c00c802d0c9211fc406402d801e00644068049001e11fc01680810145012624c8107005a12bc00780930092244423f8081001e1cfc04984c701ea02bc44481ef07da0ffc205823d08be0cb4178402d801e0124049802d11f9041e0078049025102061d88adc80932bf4007847f009200b4040847f0b1e027e0fd84731095020600782a708fe278c2448847005b003c00c880d001e024c414800f00322034153802d01020034007847f013e08e45278a6702b201ac5ea80b3038a0fb4501810b041a03dc04b85a5073217ec1c4859f05c5027e23f82a7001a104c6298c9117c60cf41a8835d00da061c2f181b301660bac04f8213046211940cf4081801e0064406802d001e11fc5338b6301010256533812d01162f54242402d801e0064406847f005a01265b1804908a6101c533810117520a6a024c47f059500b604a802d001e00644068093009100b60078019101a11fc5b1802d001e299c0808107053502560078019101a024c092812f012a1e0a097c00f0032203409281298126208a092c00f0032203423f8a67005a2d8c080829b020e049404a87e506de1fc204ac00f003202544064125801e0064406847f024a0e344b2412586de25aa083c22f08fe136c2b085490a8627ec2ad409588fe08d2049c4e3025d017e0ac828a8093167c2ee836f0b31003e04981830932003c049847f07560b244cc83770a66017c57e80490129017e02f800e812b05dc0aa83770129041614a85c30182082404c4049946e01241a5409582aa2f7c16e4093854e262c00783ab012a011c5b2843d0c96081457e81050836109c2118093058a00a45314095901a0a9c4c58129001e0254083857907562bf425781250f06037c410412595fa12bc0f8862502622134092884507da0e444258849077630ca098c0df07961e4a094c2a713160254083800f15fa041465a81f11302261c1d5812908d20e4c4e484bd087a0f4c22e8c7b07d231ac5ef412995fa21041d589f505d60b441738b6b05ca26aa083c2a71316003c2bc8095020e12bc26e89c907da2bf409483f90f1d04a6257884d024b07c44c08845024a23fc0b08432824b21140fb857f0b2607c44c081f50c6621240d7854d160609cc2794107854e262c0078afd020a214a04ac2f9001f003c06b80948117052409480ee801f0afc52d82bf001e0edc2fb8c15024a20340ab82eb08f626cc07a8aad060604cc42f85df0af5003e15f8a5b057e04c40458125101a217c0fd859d055e1dcc00781f308c6041c1b587e2820f041c3b84133929e251c3ad84ad001e118a083c4ad08c5022e15f8477053e0cb4083845508a60b1c1d98125101a03d4182808b026605b442f8297018207cc0cb84a108da0ba44bb819d0fce0f1c387419d8b6609940078772832f0fac296820b0121022e15f82c701ea05b4045857a824b0afc406812514b6055c50a833d182a0bac23d83b7136617dc07a8aad06060bd42bd8a630a7e10240148351089a025c05981ad0426065c168819d03e607ec16c85bf0dda066c0078748833b30f42e484ad05be25520cbc5e1130e16ec0cd81f1187a172416f8914824b0afc52d82bf024a04c619f8b1106522cf421f801d08b6021420c80b71455007621f8c7b036627f400e82c4824b0afc092880d01ea05b42bd8afd0116089c0cb819c81170c144e18aad020e0ce41d88409010e14fc226826d016602b40458035026206820cec71f001e118c47d800f0fa20b6c4a94197844e06740f981fb1862065c007836b0dda1e320cbc1f50c6607dc2bf872b0e5a1c94394871b06f206bc2a68197070613ca113c5c9095a30f416f886682c32cfc581410788ee041c14f4125857e203407a8a5b15fa05b417b8297024a21b416683f3095a07cc0fa8227102630c431983bd0e4e058443442cd895a07ec3fe82cd0e2d04965568133073204943ff89ef0bf610ba092c8b1060230f42e4800f024a256a180c301033a21ca180c7d70eca003c20b42f7867e2c44194829f087e0d8c22d887a85bf003c1b58c88844f07cc0fd81f5048616742c0863305b21bb4581800f02b2089c3b042d98eba129c3e842cd801e1bb215fc85310b6) (ReplayFast.packedGroup 6 0xab44c58005013e050407980ef02ea06b408582e302b232c405182a1063a1cb2051c7170a6e1ff204fc09f065e14a4380879106661e5204fc7210312132204bc00914ce2cf4156898b00ea00b40d68b990282001406a808703f607cc0fa85bf0bb2174c04f80970e5a14dc433409f80120ab44c5800519b6017c0d680970e5a201443980110a821e5204bc2a10e2e12e4400408b88b2040a043c3ad0cb501de5cc873f028209143a4407595fa15ca02fc2ad0645002600780091071012647a843311e50056257849a8013216c57e8009037e00544db814f18e211a40758b47034e08040a94015801206fc5ed801508d206a4114821d00f61e94093829a802b00240df8bdb14ce03cc078807500f6052414d82290352009c4f640098012077c39f8a6700be00240248005001e01d45ea812d002a296c09f827b00ee01c41a88087142e073c015807a810f021c65a81f1130e0b542c683bf051a200a03ac1c504aa03c202fc00903be00245338b6302510026002800908d6017c03a814f001a020661281cb0dee009c075405f80be01d40a7869502762d1c0c2813280eb002423e8005001e021c03a800908f20124002808b196a0202045ccb5000707ec27486b50006219203ac00908fa00140078075010f213427c81790e3d01d6004847908fa01240028075010217243dd891b006e0efc2db8146810307c44c385e880eb2c04439886f00ea1caa02fc14d1981002639f80810012017c0028cb480bf022c04340098102299c59e873f001200b613880f08013073c0d6800514ce0204612873f025a27945d5800f033a00b41f68c510426017c00440818092001404b8cb50102336c4db80a3013e23f2051c1f103f607cc4c385d901da11cc057853710c902060028097196a04b402481ad039e03dc0408959014603340b54081825a020407bc22d016e09740884081800a025c65a804903e207ec4c380ed08e60202076cb6b02d6055a04bca6716c604b4116800f167a03b409e819d0e7e05641f6800901e2042c01380f702da025a004c049000a06b40e7800912b20b0c2ca81768013041c2e48c3d002200dc0048828820f05dc5808106810f01bc38c4075873a05e2024c04913160054237846b08e204b45b18169027604fc30f827704f6144c28d807707ba1472024c005001e03d40978075010e02e423c847d08d611a4233800d009204c205cc29501360c3c6414049824a049c0b7829b0092053437e4087839603a4612407588fa11ac0068075024e058405c812b013628fc216845d07c200d43338086817311e423e846908ce02e4092c287024902e623c847d08d2119c0b7829b017201220b0c12708fa1a3409d813f01da0acc073809b147e10b422e83e1010e00d203ac47908fa11a423381c5039603a4076813d0b16300c03a412f800a299c09789b701e2058403d8027167a058c037c06f040e228a0b1ccb503e617b40c6416194ce04b40978b6319b603c40858005001e08b40768159050a0a1c13f80b307da194c0b084d309fe0e6407b8b2f0b4905860b0809d169a2fac28a4161812e10b40b181a50a2904be0968005001e06b40e7817d032e09e439f813d02c232d40cc8001025d05860b0819d939a0ca45f18a4708a60d8a0ccc247011700440454197835a04fc109802d823e07dc0fd857f0b7e066c016418d90a60cbc625857d1009022e380871f01161c820bec1cf16c604b45338005045a03b414280b302c3047c1f6816082ef07dc2bf802d805a20aa0b0c27510d1055614580b30156158c2c1413188f21a3409d813f029e08ec13b863700f504be0fb857f10d20e742798317031104a65ea80ed849604ea060c13b027a056456480748117081c07640758a6a05f2016cac1105d00160168a8b005a10dc0168afd055a003c002818d00ea23ac47b8885065e0104045823e80eb0014060814f161204ec109815900ea112a060c005018212bc016818d055a003c0f985d90bda10ac4c5832f09c22bf4103831f07da0e541cc82bb00221d7a060c02d031a001457e82ad001e24843ac88a30022262c3e6858f082d025601d83c2800b001401684e1025e214c04a8479065e12bc15684fd0a32262c3da4095805a06342708095029e2c2409d821302b201d62578074812b12bc1978479055a13f428c898b040e0f0c388408b93162daa03ac1fb145e0b8a002c50b005a2bf400280751212022c52e8b6b0e7e24541e487508117001403a89090e7e02542638afd02c101d60aa8005805a063439f84e10252001403a8a5d01161fac3cf81770e25022e1a98207043501d6016818d0e7e0ab404a8bb1040e171c3f880750e250016094802d119a063439f8a67018204c456b8afd01ea0014045848e82630eb43514005805a0634451873f055a02545d8806f000a1c343ef801103aa04c2002c19703aa001443f8384832f1dbc0088599082d04a601684e10252297400787c5001e143427e4075866200440cc82f3028206b403a4187865e14620bbc01103c501e60088314805b01e4016882882db0d0c2d2416b898e05865b5821a82af23dc56c890c82ab003c47840ed86a6091c11082b101d9051e48b874f12320e740088386805b2bf401640098a3e0024582886e826311e421881dd043206b42d28a0101e6042c0a08ad10bf21dba016c02d108d03260078924805b))) (q (q (ReplayFast.packedGroup 6 0x9dc1e0404f809611c40d58891034e002c114829b0106052c02a813b01120572025c1b70532041c15580fd0ffe0ab400584710552069c0d481d304060804085802f101a03ac20e804f0276056402580d901f6332206cc6a70cf2036434540fb803603ea025c2ad055632ec00d80eb055a0a9c15482ab01fe004c02587c1124e0424491410d80363282085c10b0406080410a410b84ee281c14d82511909040e0058102820f0184188410384fe0a0403840fd88e2159a002c27f00090186235846f15da0182050c01b03e1022e2c98087803607da040c01b03e501e6241847517f6070c4e882a2808f006c60d40018036000457e8003101a07dc2c981fb0f0e011c15585d716021bb41b6404795fa000c40680eb0f2a1e2418c87868013040c3f9804700f2021c04587ff01021fbc24e83f5065a10cc4e1821300123032045c079010e1ea404087ef09ca268c0078008808f1f7400d80470102141c3f74087823a005a040c0a100f301e4040800f0f51020600b82fb00f301e43d48017032601e43d480fd002d01e60c78afd0fde042c0e9808b02221f4403c8107010d01e600d8afd03e2260408581d300f204443e8810d010207ca045c10d01fd0206045808f0101044600d800306f2203203cc00300f22032086c01b0006203400983790f85041e00d800109ca07d4083863303b5042e3f780f500120452040c01b000620340fb859309ca09ac04087c30e220e7c3ed40878ffe0104001880d0fb6021c3df410782062bf43eb81030f9604043f6410580361332004c1ad0012011a07cc01b0a21011e08187f28013006c57e87a9000620342a6842f001207dc0fd81f50b4e0e642bf85810c66011c5b284f107da0eec1eb84330a72084c1348c1103a604143de82d301f225fc4d582d506ce0bbc086815f0bcd041600d80090732011c1f68433042630440e981f703f616042c98003101a26d40a0813882070bf407587a88203006c1cb40ff8036091a07bc7af06d61d2201bc785006e1c72079c21d02fd03a64bf80d3835a14aa067c09b006901ee03786e4809f013c048406f89ca0e3c07f817b0069006e00d811e803f04ec20f813c803703a4030801b01d2034c08c814f0cc9006e07480d30cc201bc07480f3019e034c0e3801b003e2a2c14a854f07fa04140e283b907ca01ea079cb3d00dd034e60b80d281d303a403740ef88fe04b2074c81b00b3000c02c406f81d2000c0378ca281a703bc5da406f81d201bc06940ef844a16b2069cc5702361cfc0f4406f81d203bc60b8b7f02ce28b409d806f172a034c53840ef81d2000c65140e981d2018407788b281e306b424a40ef80320302043c4e5010d03b6001880c81d7000c074c0191019039e007883e81cb0dac3e740e18026203206bc4b10519033e6488239149e193427d40cd86521a5c19340c398ca0ca2060c0d70173018440d40af8e660dac3cd40a393161e1a04fc1fb0b3a2cc4170832d05d60f3a04bc0b7081e1752045c5d90b4e103c609804707760e6419240878026043c061859d0b0220640704081821e0ebc1bc407993561f0a018c1f1069e261c4c0810b12fe00c40ac82eb166d01d613f8c5880df0534091405f88d21cfa016c1fb048e0c7401d88a2802b076429740098a9a12b45fe81f6800b08ac0d540038012000c4e981bf022a09dc5ed812701722072001c003000a2bf40644005801e000c4788003000a003c645800f00120054156898b000600b43c284690012003c27e8832805b003c0028009002a0ab44c5847d00062bf42e087f7012e20ec41f821706be067200ac00f000623c439f8003005a017c002800f0029017e00482ad1316003c0f985ed0f0a003c41984c50e3900b60018009000a003c52d8a67167a01d401681ad191607ec41f82610fed000e037800300122bf4156800501ea017c48180791316053c04b80a311ee06ec442407980de0014001800915fa017c48184ad03f2183423e88ff08f223ec1f186330ba610bc2ec854d08d2035c3a48011053a0cdc15b8399049a130c1ca81430926125c1f684f1096e18041a7405f80120ab400280f51316020400482ad131601bc23c84690006001402f84b300f207cc27e85d90e9614dc483405f80120ab44c5806f08f211f40018afd000a003c2e0809f012e022c0a480e701d202e40ce8be9013216541ab839903e60ad402f82ed0e9d01e63d881870f6901de19d8c5a80df1cfc001800915fa0014043806f120601dc47f406f800603040378005096501be0028003001e0024156898b14ce021c05780c100de07cc2f680790ea61c1c3a581fd0e610306004800f000a000c5b182ad1316299c04380af0116040459e8b99005a03942ca81f306ae1d4402fc003001200442e582eb05da030402f8a8281830dac3da40af95fa01d41a480d516d605ac1b0890b0e960b0419b86fe80070024156800501ea262c0018081829e003404080a3816e0df204bc5c1013e3092001c50b012e02bc001409f967a072c0a680eb027a009c2d8400388f211f423484670012001405181f50ba607cc2f681fb0b020024156898b15fa0014001809f0282320c06040a383e617640fd85c101460c743968729019e1c9204bc097015f001408f408b813a022a04bc0050012025c043ca6701aa021a04bc1f50ba607cc2f685d903f616fc04b812d0012) (ReplayFast.packedGroup 6 0x340b28113045a008408e83b9039200ba010c4530842174200ec017000e002c027800d0096026c1318165004e044a00bc0b714b6005c53080ad139a09ec5bc401794b6102400b80a9164a04fa00bc64f045a2e3c010813b02960a6c52d814f101a0dd40a0821308120fb459e8067016e0acc04d81ad0be207246358023064e015c042801d01f2005a011c0510b5200d2010c64f045a084c5c7840907da0dd403381350d2a189c0c2832d067e308414d809d056607246418c6b035a20341cc8099002f016c59c8048800f02dc5638007081e025c056806d1399001e52e8007075a0e841d383ab158e019c05b805f101a005c0a0803100ae046c0108085004a008c333845f035a2774202820b14c2084c267808b0952016c06085bf033601aa018c007074e0eac00b805100660d1c22b8031112900ce1d683a100ce02dc32780ad04a2101451d814b056602342804031806204d43274031964a115c1a34017800e0e9c1d58627002e0d1a014c14101f1009e0a58240802f1a541bd8626800f017c52e8017158e019c02f8a5d006602dc63585ab1462008402b832d09ae05ec0138029087a2bf41e9840d00962b6c0a0880d0062001a035c9b501ba23ba018ca3107da15e4018806b02061f1450887ea80d725a4508892880632bf43e9893f007e0702003ca3107da2bf446f87a9020600c400388da80bf02dc0a789c500be189c0c183fb18c1019e03380b7046601f4047864f088604fc59e806b1649047622c8455082a174208dc0b700ae062c3134113816e29843278443082a10842118c6b0042015a047c0b7046e08cc03e864f08861054210842318d62c743138209037a052c14d825d14a9019e27280b702260ab40068067011d012e34a8021009500ce0e880b7163a0a3c127803280cf087c4d18233036e0f04033401f81e601142bb86e50a420a6c0a5801e822f045c09b401b8036118a08cc01b08a1045600d85528223006c275410b8036175a00ac01b002900b600d802c812b006c04a410780360f2a081c01b0a1d037e00d80de81e3006c11a40db803613f206cc01b0571032e00d80da818f006c36240c580360a7205fc01b087102f600d86768173006c67540b3803614ba058c01b195102ae00d8274814b006c20b409f8036092204cc01b1661024600d82fe8113006c1214083803607e203fc01b03e901d610b803d01e20292038c1af0026019600d844e80c706bc07c405b803607ea02ac8a3007300e407f404f8016262a025c00b001900ce0588b770155002e235873f001500c646c835311bd002e00580b8805f0a6c041814b0d2900ae00d831a801700ac018804b01d60a44238846f0016144c3688568801700ac00581ff0406080401989f1006200ac025800b04060804019802f010a0a9c154846b08de0c2c5c484a28097002c15382a9041e0844292852306fd00c600d804f055a018402581eb054e0aa41558055108620d4364884f006219043c585ed0745015600d82ad05520f4402a88211016075400c83db05fe21340fc8213042e06b44d782890ffd01561df80630d5e00642ba404f901e006402a402b805603ac0278055855a0a9c15482ab109621cc41e880f10ba0c6442b404f80360154027804b055a00ac075806103d60aa41e882a700b6018c410880b1062075404f834105fd018e15583bf0d5e075441183a9105d016e00d805500960ab401582a910861b24018405580960ab401580eb00c207ac15483d1101a0154357805b105a0ab415482ab0f06208c031882480b7006c15482ab00b6036c03283bf048e210401f878680cb0ab415382a90556210c41a878b0ca2213a02dc2ad05520aac425879310e621742c3885680ab0ab415482ab00aa016c0ea82e50362212c3c984f510e5016e15682a90556016c54c86c91046018e4108365105d016e15682a90556244c480891f0f72161c4864055855a0a9c15482ab0ae220b417281b110961e4c43983f10641013e02582ad005603ac03081eb05520f4415382ab0ffe1074027880d012201d435986e10ae220b417281b1050620f2027c00b00fe015464d402b901a013c015804b055a01840058471055211bc00c805b00fe266c03880c503ce2e44224405b809e012c030805b03ce02dc316405b8032013c01582ad08e20aa4237889300c614141568471055611bc05e80ab015a094402d8423082a110421e851a80c70ab423882a908de224c00c804f00560aac1168154809f00ac031880d01d6013a031c2ad001611c4154846f00fe1a6c038810301961122027c04b00561ffc00d809108e211bc06382a905560ab420e8503054e022409f8b93047609f4289851b07ba0f34222804f00c60c6c0b8404f8d3a19ac37980650da900ae025806100aa03ac0158165009e152c34a404f855a11c4154846f030204d414d827f050a0a1c0274055817e2f52015c2ab055a107423787ff054e11c4154880d012200ac0c08151053609fc143851b0d0631bc2678559068e01d437786e909761b1a015c7ff012204f46128253049e016c02a832d0055024615587388057203415582ad083a00ac3ff407580360ab415382ab1942018a015c2ad054e0aac048809900560e6406c8063002606d2027c0750a3602cc1ee8bea8097041c025804f02160aa4423410b83a60224084c15901f5022609f8b930276)) (q (ReplayFast.packedGroup 6 0xd341cc8001004600644c584710e5a1ca41f78044801b01940d687250e52157c395400b800a1f641f380528013012400580250046002404080ed0026003400884ab01a201043e64011800e226a006c04f00150026005804f01020094011800301c2002c00680090956005c0118003101a016c01282ab01c2002c0068009010212ac02c859b00220432004c30d001100460118003101a1bb40038885113213a400e400d8046000c406802501c2007c0238399073a008c001880d00b603d4376800d1132227403c8358801b0c3405280088017009401180030052008400687490e76004c00582ab003e1ccc052803680170094010800d0046000c39d80130eb2002c268870a801700343ac80290e920644005400d802200a401c800d0556007c040898b01ed007e01e802317ae29540a0815900b603e42c080e8801b00e400880290046000c00f88b7117608cc198800d00e5007e0148023003201fc2f5801f11ee00bc481401f80720204008805d003e010a01cc005004600e401d801902e2004403f85eb0172015201dc0390052008c00188b710ea22ec0c88cc9020900e60088a5b010200e40574021800a009401180030e7a1d6c01080051276020452d80e480430014011875b004a000c39e802911f2001401d8331004603d40108019129e0af403f80bd0ffe16241f6807d016a338c0264029805201260028842805300f4009808100521e1c1b5871e80871d641b587cc805300a452d88408053010c01e807f0bd60204009802907de205c16b80b901560e64385876109a60116041898b0da611ac03280b1035a084c27f813f027a097c5ea4043804600f4040801300321d941b587d714b601744a2403d8046000c405402f87de02e2014c02301d6213403f85eb00520fbc05c871e805324fc011800305560384051802300b602041b584e90ec50096064802280170014005817100fe17ac05c82830e65002e00f800b1205007e07e898a803b001c00e8a290fa90076003895d113a01d43f74017800e2212004cabb0f9900160048a5d003a005c3f785790f0a007c02b8023000a297400e80170fde135c1568067020e1e4c514878c803f29743db801d802e001400f803f06a6007406d821b09ae037c479401d800a015c00f8353007e005c01180db043611a426b84dd01fe032c0788938802f0024011801f003a1ffc00b8057000a0064156882f07ea075c4c5878280130014272801f01b62974004401d80ae001400f801d005213940128631046606dc0d680db01f200240a081168053001c02b801d002e00bc38d401d802e0074011800f01ea05cc40f401d89ba0014014801e802f001400f801d002e1374014c0db0046003c156898b0f09005e02b81af002e00740498022802f005c011401d80e2015a002c023001e015c002802900462bf400c842b0026213408c801c80532bf44248057003e2bf426b842b002603fc04a804100521ffa00ec00515fa1c7c003801c8053001c38f4005800a16d4011800f0046015c57e88451062043c05f4005804600f42da800f003e008c00287ff0082015c00c8afd109a20c41fa8368800b1394011805701ea2bf40128631035a07fc41881ed000a00a4658403d8906137453b805709ba007c57e80810bb217b42da86a110621ffc009804114a500de4c5870a804b13944d1401f8046000c406805f0046016401b80f301aa02ec00f8043007a21c4017872c803f03cc011805901aa02ec12b8229008a10042728567071e003c57e82ad003e00d40378051184200941938357014e0dc402484bf0951010e011805f006e03cc02c80d50176020c31a81db10d100de01b8828807b008c02c80e6806f00dc2bc803d107100de011800f00be00f40218a5d007a142c040803708060992021c02300b2016c2df883f1076001c21a87f6807b0ab44c5804300c2142c02f80130096016c2ce80810026043408587ef007a0dac39b404b8142261c1958b17081e0d4419682d501660eec322404380be010c2078061032a0ab44c5804a80c3017c0308043081e10040ca802300b2142c2d583bb0142261c16a8351064e0cec61083df087607342c2406180b616fc03081af16ba018a030c00700be008c02c8061054a15dc3c7810d007a2002030c195004621c436583f71001017e02b806900c2017c038885480d3135c285805700c2004c01180d905d601a400c8afd0b560eb440a8a31087a0f4c22c82230a4e096a034c50b00ae018426b885100cf004c080405f80be242200dc01b0045017e0118003101a017c030c929001e008a02fc01300b61394156898b001209bc2b387fe80af03b4011401d95fa0ab44c58787003a1fe2029c0070ffd014603d80448097008c02c800301ea15ea024c00301ea120455f4035804603d42a5805111720c9a019c45b0676030a018c02318c608745c981a303a60422017c013010e164c0a28337018a038c277809e8047008c40d4027819a014c50f813a804b2a2c636814b184601dc37280448047018450e4021917a000c46b401d87ce016a00bc1d5012100361ce80b280170fbc0828748800f013c0058a63002e001c1318113045a03bc406800b001e0302005c017000e02dc00e8c6b0cce002c1318a4f170608e45ea8a610c9e07241ff80690772015c22e8346801700743338c6b002e001c05b800b009e) (q (ReplayFast.packedGroup 4 0x17439680d70ffd00360168720800b0014004800b009e00343b3800700590036004800b001a013c00880070ffd004600283f5020a1dca006c005032225da005c007001a002c3ff400d800a001c3ff8cbb0219002e02d826705061e22004c0230006203400980230006296c4068afd001200c45e5800b0526020402d85cb05d600343fe82670f19003626c856504522bf40118a5b055603d451481c30c7a00d40ad8121019d002e0058a5b15fa002400680050046016c00880a50fc9004613383f301561fba006c0230006203457e8009000e003408a8800801b008c001880d15fa002400380050ff5002e0118003101a2bf400480070046296c0c8800b014a1e52005c1911161001e0118bd714aa05040ac80f901a603ea000c8290046000c40680050002004c011801901ea013c57e800b000e00340f08033002a052c0328399004e3372005c00500022bf4004804f0026008c0158011001600fc3f240118046006443688530b0e1e3a005c00b00b50006000800d800a216a000c50b001a0004429400d8026008c006808106d60aac2cd8bcb1602262c1b6400d8002142c006809901120cb41f683290e410036009802307320e74006876d00ca006c08381ad0ed2157c3b7400d8026008c5e58b010019000601180810026205c0638111062e) (ReplayFast.packedGroup 0 0x8c00788390046000c00080e100ae142c004800b009e00140038191001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18643 : (runProg 6 (evenMask 217) (s18643,get4 s18643 0) p18643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6279 := (m.poolC false [10, 54] [63] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6277 u11 11) u55 55) u75 75) u119 119)
  have u80 := (R (R (R (R Z6278 u11 11) u55 55) u75 75) u119 119)
  have u64 := (R (R (R (R Z6279 u11 11) u55 55) u75 75) u119 119)
  have u128 := (R (R (R (R Z6280 u11 11) u55 55) u75 75) u119 119)
  have u54 := (R (R (R (R (R Z7388 u11 11) u55 55) u75 75) u118 118) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7304 u11 11) u75 75),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1444 96),Z2332,Z3758⟩,⟨⟨(R u68 Z385 68),Z7422,(R u68 Z385 68),(R u68 Z385 68)⟩,(R u96 Z1604 96),(R Z2574 u118 118),Z4331⟩,⟨⟨(R Z983 u81 81),Z7703,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1858,Z2998,(R (R Z6885 u11 11) u75 75)⟩,⟨(R u96 Z1229 96),(R u112 Z2076 112),Z3328,(R (R Z7055 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7344 u11 11) u75 75),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1499,(R u112 Z2375 112),Z3842⟩,⟨⟨Z621,Z7460,Z621,Z621⟩,(R u49 (R u1 Z1675 1) 49),Z2675,Z4433⟩,⟨⟨Z1022,Z7733,Z1022,Z1022⟩,Z1897,Z3080,(R (R Z6924 u11 11) u75 75)⟩,⟨Z1287,(R u74 Z2166 74),Z3500,Z7082⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7362 u11 11) u75 75),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1522 32),(R u112 Z2430 112),Z3886⟩,⟨⟨(R Z721 u80 80),Z7539,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1755,(R u54 Z2754 54),Z4583⟩,⟨⟨Z1095,Z7773,Z1095,Z1095⟩,Z1959,(R Z3152 u117 117),(R (R Z6967 u55 55) u119 119)⟩,⟨Z1342,Z2217,Z3564,Z7130⟩⟩,⟨⟨⟨Z309,(R (R (R (R Z7384 u11 11) u55 55) u75 75) u119 119),Z309,Z309⟩,(R u96 Z1561 96),(R u49 Z2500 49),Z4197⟩,⟨⟨(R Z907 u50 50),Z7611,(R Z907 u50 50),(R Z907 u50 50)⟩,Z1812,(R u113 Z2936 113),Z4676⟩,⟨⟨(R u85 Z1175 85),(R (R Z7799 u55 55) u119 119),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2026 u119 119),Z3250,Z7006⟩,⟨Z1397,(R u112 Z2279 112),Z3647,Z7151⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R (R Z7309 u11 11) u75 75),(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,(R u96 Z1451 96),Z2336,Z3769⟩,⟨⟨(R u74 Z497 74),(R (R Z7440 u55 55) u119 119),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1608 96),(R u113 Z2615 113),Z4349⟩,⟨⟨(R Z988 u81 81),(R (R Z7708 u55 55) u119 119),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u68 Z1864 68),Z3018,Z6891⟩,⟨(R u96 Z1238 96),(R (R Z2108 u9 9) u57 57),Z3375,(R (R Z7060 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R (R (R Z7349 u11 11) u55 55) u75 75) u119 119),(R u68 Z176 68),(R u68 Z176 68)⟩,(R u85 Z1503 85),(R u112 Z2385 112),Z3855⟩,⟨⟨Z660,Z7471,Z660,Z660⟩,(R u113 (R u65 Z1701 65) 113),Z2679,Z4461⟩,⟨⟨Z1028,(R (R Z7744 u55 55) u119 119),Z1028,Z1028⟩,(R (R Z1922 u69 69) u117 117),(R Z3099 u128 128),(R (R Z6929 u11 11) u75 75)⟩,⟨(R (R Z1305 u73 73) u81 81),Z2170,Z3510,(R (R Z7103 u55 55) u119 119)⟩⟩,⟨⟨⟨Z263,(R (R Z7367 u11 11) u75 75),Z263,Z263⟩,(R u32 Z1532 32),(R u112 Z2434 112),Z3989⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R (R Z7562 u55 55) u119 119),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,(R Z1762 u66 66),(R u54 (R Z2759 u50 50) 54),Z4605⟩,⟨⟨(R u85 Z1122 85),(R (R Z7778 u55 55) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z1973 u118 118),(R Z3157 u117 117),Z6983⟩,⟨(R u74 Z1349 74),Z2229,Z3591,Z7135⟩⟩,⟨⟨⟨Z334,(R (R (R (R Z7392 u11 11) u55 55) u75 75) u119 119),Z334,Z334⟩,(R u32 Z1576 32),(R u113 Z2508 113),Z4233⟩,⟨⟨Z927,(R (R Z7629 u55 55) u119 119),Z927,Z927⟩,Z1817,Z2946,Z4696⟩,⟨⟨(R u85 Z1188 85),(R (R Z7804 u55 55) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2039 48),(R (R Z3261 u119 119) u128 128),Z7010⟩,⟨(R Z1409 u75 75),(R u112 Z2286 112),Z3663,Z7156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7319 u11 11) u75 75),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1458 96),Z2340,Z3797⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z7446,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1644 96),Z2628,Z4361⟩,⟨⟨(R Z1010 u4 4),(R (R Z7714 u55 55) u119 119),(R Z1010 u4 4),(R Z1010 u4 4)⟩,Z1879,Z3042,Z6895⟩,⟨(R u96 Z1245 96),(R Z2131 u73 73),Z3467,(R (R Z7065 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),(R (R Z7353 u11 11) u75 75),(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,Z1508,(R u112 Z2389 112),Z3868⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7485 u55 55) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1725,(R u49 Z2698 49),Z4493⟩,⟨⟨(R u68 Z1035 68),Z7752,(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z1931,(R Z3104 u128 128),Z6935⟩,⟨(R Z1328 u10 10),(R u74 Z2177 74),Z3538,Z7120⟩⟩,⟨⟨⟨Z289,(R (R Z7371 u11 11) u75 75),Z289,Z289⟩,(R u96 Z1547 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4029⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7594,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1788 u3 3) u51 51),(R (R Z2892 u118 118) u128 128),Z4625⟩,⟨⟨(R u85 Z1129 85),(R (R Z7783 u55 55) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z1977,Z3191,(R (R Z6988 u55 55) u119 119)⟩,⟨Z1355,(R Z2239 u75 75),Z3616,Z7139⟩⟩,⟨⟨⟨(R Z347 u69 69),(R (R Z7396 u11 11) u75 75),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u32 Z1580 32),(R u113 Z2518 113),Z4275⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7693 u55 55) u119 119),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1845,(R (R Z2968 u50 50) u57 57),Z4705⟩,⟨⟨(R u32 Z1206 32),Z7822,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2061 112),Z3319,Z7016⟩,⟨Z1413,Z2313,Z3686,(R (R Z7168 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7325 u11 11) u75 75),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1487 u21 21),Z2344,Z3816⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z7455,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1652 96),Z2648,Z4397⟩,⟨⟨Z1017,Z7721,Z1017,Z1017⟩,Z1892,Z3050,(R (R Z6919 u11 11) u75 75)⟩,⟨(R (R Z1278 u9 9) u57 57),Z2136,Z3493,Z7071⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R (R Z7358 u11 11) u55 55) u75 75) u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u85 Z1512 85),(R u48 Z2409 48),Z3875⟩,⟨⟨(R u74 Z703 74),(R (R Z7518 u55 55) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1736 u50 50),(R u54 Z2744 54),Z4545⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7766,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z1951,(R Z3126 u57 57),Z6946⟩,⟨Z1337,Z2183,Z3555,Z7126⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7376 u11 11) u75 75),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1557 96),(R u112 Z2477 112),Z4153⟩,⟨⟨Z894,(R (R Z7601 u55 55) u119 119),Z894,Z894⟩,Z1799,(R u113 Z2928 113),Z4641⟩,⟨⟨Z1148,(R (R Z7792 u55 55) u119 119),Z1148,Z1148⟩,Z2007,(R (R Z3208 u118 118) u128 128),Z7001⟩,⟨Z1382,(R u112 Z2269 112),Z3639,Z7145⟩⟩,⟨⟨⟨Z356,Z7410,Z356,Z356⟩,(R u96 Z1600 96),(R u113 Z2552 113),Z4296⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7698,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u68 Z1853 68),Z2994,Z4721⟩,⟨⟨(R u32 Z1215 32),Z7830,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2070 112),Z3323,(R (R Z7023 u55 55) u119 119)⟩,⟨(R u32 Z1424 32),Z2327,Z3703,(R (R Z7298 u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7305 u11 11) u75 75),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1445 96),Z2333,Z3763⟩,⟨⟨(R u68 Z391 68),Z7434,(R u68 Z391 68),(R u68 Z391 68)⟩,(R u96 Z1605 96),(R u113 Z2603 113),Z4333⟩,⟨⟨(R Z984 u81 81),Z7704,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u68 Z1859 68),Z2999,Z6886⟩,⟨(R u96 Z1232 96),Z2084,Z3339,(R (R Z7057 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7345 u11 11) u75 75),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u85 Z1500 85),(R u112 Z2376 112),Z3847⟩,⟨⟨Z638,(R (R Z7464 u55 55) u119 119),Z638,Z638⟩,(R u49 (R u1 Z1678 1) 49),Z2676,Z4445⟩,⟨⟨(R u68 Z1023 68),Z7734,(R u68 Z1023 68),(R u68 Z1023 68)⟩,Z1899,Z3087,(R (R Z6925 u11 11) u75 75)⟩,⟨(R (R Z1301 u73 73) u81 81),Z2167,Z3503,Z7085⟩⟩,⟨⟨⟨Z247,(R (R Z7363 u11 11) u75 75),Z247,Z247⟩,(R u32 Z1523 32),(R u112 Z2431 112),Z3938⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z7546,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z1759,(R u54 (R Z2755 u50 50) 54),Z4597⟩,⟨⟨(R u54 Z1111 54),Z7774,(R u54 Z1111 54),(R u54 Z1111 54)⟩,Z1963,(R Z3153 u117 117),Z6968⟩,⟨(R u74 Z1343 74),Z2218,Z3574,Z7131⟩⟩,⟨⟨⟨Z310,(R (R Z7385 u11 11) u75 75),Z310,Z310⟩,(R u32 Z1573 32),(R u49 Z2501 49),Z4217⟩,⟨⟨(R Z908 u50 50),(R (R Z7614 u55 55) u119 119),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1813,(R u113 Z2937 113),Z4681⟩,⟨⟨(R u85 Z1177 85),Z7800,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2028 u119 119),Z3256,Z7007⟩,⟨Z1401,(R u112 Z2280 112),Z3649,Z7152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7311 u11 11) u75 75),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1452 96),Z2337,Z3771⟩,⟨⟨(R u74 Z498 74),Z7441,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1624,(R u113 Z2616 113),Z4352⟩,⟨⟨Z989,Z7709,Z989,Z989⟩,Z1865,(R (R Z3023 u51 51) u57 57),Z6892⟩,⟨(R u96 Z1241 96),(R (R Z2109 u9 9) u57 57),Z3397,(R (R Z7061 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z7350 u11 11) u75 75),(R u68 Z184 68),(R u68 Z184 68)⟩,Z1504,(R u112 Z2386 112),Z3861⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7472,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u113 (R u65 Z1704 65) 113),Z2680,Z4463⟩,⟨⟨(R u68 Z1029 68),Z7747,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R (R Z1923 u69 69) u117 117),(R Z3100 u128 128),(R (R Z6930 u11 11) u75 75)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u74 Z2171 74),Z3512,Z7106⟩⟩,⟨⟨⟨Z267,(R (R Z7368 u11 11) u75 75),Z267,Z267⟩,(R u32 Z1533 32),(R u112 Z2435 112),Z3993⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R (R Z7584 u55 55) u119 119),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,(R Z1763 u66 66),Z2840,Z4609⟩,⟨⟨(R u85 Z1124 85),Z7779,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z1974 u118 118),Z3158,Z6984⟩,⟨(R u74 Z1350 74),Z2236,Z3613,Z7136⟩⟩,⟨⟨⟨Z343,(R (R (R (R Z7393 u11 11) u55 55) u75 75) u119 119),Z343,Z343⟩,(R u32 Z1577 32),(R u113 Z2509 113),Z4236⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z7688,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1818,Z2959,Z4697⟩,⟨⟨Z1191,(R (R Z7813 u55 55) u119 119),Z1191,Z1191⟩,(R u48 Z2048 48),(R (R Z3262 u119 119) u128 128),(R (R Z7012 u55 55) u119 119)⟩,⟨(R Z1410 u75 75),(R u112 Z2287 112),Z3665,(R (R Z7159 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7321 u11 11) u75 75),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1466,Z2341,Z3800⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z7452,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1645 96),Z2645,Z4363⟩,⟨⟨Z1011,Z7716,Z1011,Z1011⟩,Z1880,Z3047,(R (R Z6897 u55 55) u119 119)⟩,⟨(R u96 Z1247 96),(R Z2133 u73 73),Z3488,(R (R Z7066 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),(R (R Z7354 u11 11) u75 75),(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,(R u85 Z1509 85),(R u112 Z2390 112),Z3869⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7497 u55 55) u119 119),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1730,(R u54 Z2737 54),Z4496⟩,⟨⟨Z1037,Z7753,Z1037,Z1037⟩,(R u54 Z1934 54),Z3105,Z6937⟩,⟨(R Z1331 u10 10),Z2179,Z3539,Z7121⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z7373 u11 11) u55 55) u75 75) u119 119),Z293,Z293⟩,(R u96 Z1548 96),(R u112 Z2472 112),Z4033⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1789 u3 3) u51 51),(R u113 Z2921 113),Z4629⟩,⟨⟨Z1133,Z7784,Z1133,Z1133⟩,Z1990,(R (R Z3205 u118 118) u128 128),Z6991⟩,⟨Z1360,(R Z2240 u75 75),Z3617,(R (R Z7141 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R Z7397 u11 11) u75 75),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1581 32),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4277⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z7694,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1846,(R (R Z2971 u50 50) u57 57),Z4708⟩,⟨⟨(R u32 Z1209 32),(R (R Z7827 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2064 112),Z3320,(R (R Z7018 u55 55) u119 119)⟩,⟨(R u32 Z1414 32),Z2314,Z3697,(R (R Z7169 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z7328 u11 11) u55 55) u75 75) u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1488 u21 21),Z2345,Z3817⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R (R Z7457 u55 55) u119 119),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2651 u50 50) u51 51),Z4401⟩,⟨⟨(R u68 Z1018 68),(R (R Z7728 u55 55) u119 119),(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z1893,Z3051,(R (R Z6921 u11 11) u75 75)⟩,⟨(R (R Z1279 u9 9) u57 57),Z2142,Z3495,Z7073⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7359 u11 11) u75 75),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1515,(R u48 Z2411 48),Z3880⟩,⟨⟨(R u74 Z704 74),Z7531,(R u74 Z704 74),(R u74 Z704 74)⟩,(R Z1737 u50 50),(R u54 Z2748 54),Z4569⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7769,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z1954,(R Z3130 u57 57),Z6950⟩,⟨Z1338,Z2189,Z3559,Z7127⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R (R Z7379 u11 11) u55 55) u75 75) u119 119),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1558 96),(R u112 Z2478 112),Z4169⟩,⟨⟨Z897,Z7604,Z897,Z897⟩,Z1808,(R u113 Z2930 113),Z4665⟩,⟨⟨(R Z1169 u21 21),(R (R Z7793 u55 55) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2014,(R (R Z3210 u118 118) u128 128),Z7002⟩,⟨Z1388,(R u112 Z2273 112),Z3641,Z7146⟩⟩,⟨⟨⟨(R Z377 u16 16),Z7415,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1601 96),(R u113 Z2556 113),Z4299⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7699,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u68 Z1854 68),Z2995,Z4723⟩,⟨⟨(R u32 Z1218 32),(R (R Z7851 u55 55) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2071 112),Z3325,(R (R Z7032 u55 55) u119 119)⟩,⟨(R u32 Z1425 32),Z2328,Z3704,(R (R Z7300 u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7306 u11 11) u75 75),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1446 96),Z2334,Z3765⟩,⟨⟨(R u68 Z392 68),Z7435,(R u68 Z392 68),(R u68 Z392 68)⟩,(R u96 Z1606 96),(R u113 Z2604 113),Z4337⟩,⟨⟨(R Z985 u81 81),Z7705,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u68 Z1860 68),Z3005,Z6887⟩,⟨(R u96 Z1235 96),(R Z2105 u9 9),Z3341,(R (R Z7058 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7346 u11 11) u75 75),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u85 Z1501 85),(R u112 Z2377 112),Z3852⟩,⟨⟨(R Z643 u9 9),Z7468,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u49 (R u1 Z1679 1) 49),Z2677,Z4449⟩,⟨⟨(R u68 Z1025 68),(R (R Z7737 u55 55) u119 119),(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R Z1919 u69 69),Z3088,(R (R Z6926 u11 11) u75 75)⟩,⟨(R Z1302 u81 81),Z2168,Z3505,Z7088⟩⟩,⟨⟨⟨Z261,(R (R Z7364 u11 11) u75 75),Z261,Z261⟩,(R u32 Z1530 32),(R u112 Z2432 112),Z3954⟩,⟨⟨Z764,(R (R Z7548 u55 55) u119 119),Z764,Z764⟩,(R Z1760 u66 66),(R u54 (R Z2756 u50 50) 54),Z4601⟩,⟨⟨(R u54 Z1114 54),Z7775,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z1968,(R Z3155 u117 117),Z6970⟩,⟨(R u74 Z1347 74),Z2226,Z3575,(R (R Z7133 u55 55) u119 119)⟩⟩,⟨⟨⟨Z320,(R (R Z7386 u11 11) u75 75),Z320,Z320⟩,(R u32 Z1574 32),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4221⟩,⟨⟨Z920,Z7617,Z920,Z920⟩,Z1814,(R u113 Z2939 113),Z4689⟩,⟨⟨(R u85 Z1185 85),Z7801,(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R Z2029 u119 119),(R (R Z3259 u119 119) u128 128),Z7008⟩,⟨Z1404,(R u112 Z2281 112),Z3651,(R (R Z7154 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R Z7316 u11 11) u55 55) u75 75) u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u96 Z1456 96),Z2338,Z3773⟩,⟨⟨(R u74 Z501 74),Z7442,(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2617 113),Z4353⟩,⟨⟨Z990,Z7710,Z990,Z990⟩,Z1871,(R (R Z3025 u51 51) u57 57),Z6893⟩,⟨(R u96 Z1242 96),Z2110,Z3445,(R (R Z7062 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z187 68),(R (R Z7351 u11 11) u75 75),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u85 Z1506 85),(R u112 Z2387 112),Z3865⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7483 u55 55) u119 119),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u113 (R u65 Z1705 65) 113),(R u54 (R u49 Z2686 49) 54),Z4489⟩,⟨⟨Z1030,(R (R Z7750 u55 55) u119 119),Z1030,Z1030⟩,Z1924,(R Z3101 u128 128),(R (R Z6931 u11 11) u75 75)⟩,⟨Z1307,(R u74 Z2172 74),Z3528,Z7118⟩⟩,⟨⟨⟨Z272,(R (R Z7369 u11 11) u75 75),Z272,Z272⟩,(R u32 Z1534 32),(R u112 Z2436 112),Z4013⟩,⟨⟨(R Z774 u80 80),Z7585,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1765,(R (R (R Z2887 u118 118) u119 119) u128 128),Z4613⟩,⟨⟨(R u85 Z1126 85),Z7780,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z1975 u118 118),(R u54 Z3163 54),Z6985⟩,⟨(R u74 Z1352 74),(R Z2237 u75 75),Z3614,Z7137⟩⟩,⟨⟨⟨Z344,(R (R (R (R Z7394 u11 11) u55 55) u75 75) u119 119),Z344,Z344⟩,(R u32 Z1578 32),(R u113 Z2512 113),Z4237⟩,⟨⟨(R Z931 u81 81),Z7690,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1821,Z2962,Z4701⟩,⟨⟨(R Z1199 u119 119),Z7817,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2050 48),Z3317,Z7013⟩,⟨(R Z1411 u75 75),Z2295,Z3668,Z7162⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7322 u11 11) u75 75),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1482,Z2342,Z3810⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z7453,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1648 96),Z2646,Z4385⟩,⟨⟨(R Z1012 u4 4),(R (R Z7719 u55 55) u119 119),(R Z1012 u4 4),(R Z1012 u4 4)⟩,Z1881,Z3048,Z6898⟩,⟨Z1254,(R Z2134 u73 73),Z3489,(R (R Z7067 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R (R Z7355 u11 11) u75 75),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,(R u85 Z1510 85),Z2401,Z3870⟩,⟨⟨Z671,Z7498,Z671,Z671⟩,(R Z1733 u50 50),(R u54 Z2742 54),Z4501⟩,⟨⟨(R u85 Z1070 85),(R (R Z7763 u55 55) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u54 Z1940 54),Z3109,Z6939⟩,⟨Z1335,(R u74 Z2180 74),Z3540,Z7122⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7374 u11 11) u75 75),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1549 96),(R u112 Z2473 112),Z4041⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7597,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1791 u3 3) u51 51),(R u113 Z2924 113),Z4632⟩,⟨⟨Z1138,Z7786,Z1138,Z1138⟩,(R Z2002 u55 55),(R (R Z3206 u118 118) u128 128),Z6994⟩,⟨Z1375,(R Z2241 u75 75),Z3632,Z7143⟩⟩,⟨⟨⟨(R Z350 u69 69),Z7402,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1582 32),(R u113 Z2550 113),Z4289⟩,⟨⟨Z936,Z7696,Z936,Z936⟩,Z1847,Z2985,Z4711⟩,⟨⟨(R u32 Z1210 32),(R (R Z7828 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2065 112),Z3321,Z7019⟩,⟨(R u32 Z1418 32),Z2315,Z3699,(R (R Z7294 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z7329 u11 11) u75 75),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1497 85),Z2346,Z3823⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z7458,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,Z1659,(R (R Z2652 u50 50) u51 51),Z4404⟩,⟨⟨Z1019,(R (R Z7729 u55 55) u119 119),Z1019,Z1019⟩,Z1894,Z3052,(R (R Z6922 u11 11) u75 75)⟩,⟨(R (R Z1280 u9 9) u57 57),Z2144,Z3496,Z7075⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7360 u11 11) u75 75),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1519,(R u112 Z2428 112),Z3881⟩,⟨⟨Z705,Z7532,Z705,Z705⟩,Z1749,(R u54 Z2749 54),Z4575⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7770,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z1955,Z3141,Z6952⟩,⟨(R u74 Z1339 74),Z2191,Z3560,Z7128⟩⟩,⟨⟨⟨Z300,(R (R Z7381 u11 11) u75 75),Z300,Z300⟩,(R u96 Z1559 96),(R u112 Z2481 112),Z4181⟩,⟨⟨(R Z905 u50 50),Z7605,(R Z905 u50 50),(R Z905 u50 50)⟩,Z1809,(R u113 Z2933 113),Z4667⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z7795,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2018,Z3211,Z7003⟩,⟨Z1390,(R u112 Z2274 112),Z3642,(R (R Z7148 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u16 16),Z7416,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,(R u96 Z1602 96),(R u113 Z2557 113),Z4303⟩,⟨⟨Z967,(R (R Z7701 u55 55) u119 119),Z967,Z967⟩,Z1856,Z2996,Z4725⟩,⟨(R u32 Z1219 32),(R u112 Z2073 112),Z3326,(R (R Z7033 u55 55) u119 119)⟩,⟨(R u32 Z1431 32),Z2329,Z3706,(R (R Z7301 u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7307 u11 11) u75 75),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1450 96),Z2335,Z3767⟩,⟨⟨(R Z403 u80 80),Z7438,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1607 96),(R u113 Z2605 113),Z4345⟩,⟨⟨(R Z986 u81 81),Z7706,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u68 Z1863 68),Z3006,Z6890⟩,⟨(R u96 Z1236 96),(R (R Z2107 u9 9) u57 57),Z3372,(R (R Z7059 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z7347 u11 11) u75 75),(R u68 Z175 68),(R u68 Z175 68)⟩,Z1502,(R u112 Z2378 112),Z3854⟩,⟨⟨(R Z644 u9 9),(R (R Z7470 u55 55) u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u113 (R u65 Z1695 65) 113),Z2678,Z4452⟩,⟨⟨(R u68 Z1027 68),Z7741,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R (R Z1920 u69 69) u117 117),Z3092,(R (R (R (R Z6928 u11 11) u55 55) u75 75) u119 119)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u74 Z2169 74),Z3506,(R (R Z7091 u55 55) u119 119)⟩⟩,⟨⟨⟨Z262,(R (R (R (R Z7366 u11 11) u55 55) u75 75) u119 119),Z262,Z262⟩,(R u32 Z1531 32),(R u112 Z2433 112),Z3981⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R Z7561 u55 55) u119 119),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R Z1761 u66 66),(R u54 (R Z2757 u50 50) 54),Z4604⟩,⟨⟨(R Z1116 u21 21),Z7776,(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z1971 u118 118),(R Z3156 u117 117),Z6982⟩,⟨Z1348,Z2227,Z3577,Z7134⟩⟩,⟨⟨⟨Z331,(R (R Z7387 u11 11) u75 75),Z331,Z331⟩,(R u32 Z1575 32),(R u113 Z2506 113),Z4229⟩,⟨⟨Z922,(R (R Z7628 u55 55) u119 119),Z922,Z922⟩,Z1815,Z2942,Z4693⟩,⟨⟨(R u85 Z1186 85),Z7802,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2035 48),(R Z3260 u128 128),Z7009⟩,⟨(R Z1407 u75 75),(R u112 Z2285 112),Z3652,Z7155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7318 u11 11) u75 75),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1457 96),Z2339,Z3774⟩,⟨⟨(R u74 Z504 74),Z7445,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1643 96),(R Z2626 u119 119),Z4359⟩,⟨⟨Z993,Z7711,Z993,Z993⟩,Z1874,Z3035,Z6894⟩,⟨(R u96 Z1244 96),Z2121,Z3447,(R (R (R (R Z7064 u11 11) u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),(R (R Z7352 u11 11) u75 75),(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,(R u85 Z1507 85),(R u112 Z2388 112),Z3866⟩,⟨⟨(R Z668 u69 69),(R (R Z7484 u55 55) u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1723,(R u54 (R u49 Z2687 49) 54),Z4492⟩,⟨⟨(R u68 Z1031 68),Z7751,(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R u54 Z1930 54),(R Z3103 u128 128),Z6933⟩,⟨Z1316,Z2176,Z3536,Z7119⟩⟩,⟨⟨⟨Z287,(R (R Z7370 u11 11) u75 75),Z287,Z287⟩,(R u96 Z1546 96),(R u112 Z2437 112),Z4017⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z7587,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1770,(R (R (R Z2890 u118 118) u119 119) u128 128),Z4617⟩,⟨⟨(R u85 Z1127 85),Z7781,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z1976 u118 118),Z3190,Z6986⟩,⟨(R u74 Z1353 74),(R Z2238 u75 75),Z3615,Z7138⟩⟩,⟨⟨⟨Z346,(R (R Z7395 u11 11) u75 75),Z346,Z346⟩,(R u32 Z1579 32),(R u113 Z2513 113),Z4245⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z7691,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R Z1844 u4 4),Z2965,Z4704⟩,⟨⟨Z1201,(R (R Z7819 u55 55) u119 119),Z1201,Z1201⟩,(R u112 Z2058 112),Z3318,Z7014⟩,⟨(R Z1412 u75 75),Z2312,Z3670,(R (R Z7167 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7324 u11 11) u75 75),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1485,Z2343,Z3813⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z7454,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1649 96),Z2647,Z4389⟩,⟨⟨Z1016,Z7720,Z1016,Z1016⟩,Z1891,Z3049,(R (R Z6917 u11 11) u75 75)⟩,⟨Z1255,(R Z2135 u73 73),Z3491,Z7069⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7356 u11 11) u75 75),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1511,(R u48 Z2407 48),Z3871⟩,⟨⟨(R u74 Z702 74),Z7513,(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1735 u50 50),(R u54 Z2743 54),Z4533⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7765 u55 55) u119 119),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u54 Z1943 54),Z3121,Z6943⟩,⟨(R u74 Z1336 74),(R u74 Z2182 74),Z3542,(R (R Z7124 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7375 u11 11) u75 75),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1556 96),(R u112 Z2474 112),Z4101⟩,⟨⟨Z883,Z7598,Z883,Z883⟩,Z1796,(R u113 Z2927 113),Z4633⟩,⟨⟨(R Z1147 u118 118),(R (R Z7791 u55 55) u119 119),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2004,(R Z3207 u128 128),(R (R Z6997 u55 55) u119 119)⟩,⟨(R Z1381 u11 11),(R u48 Z2254 48),Z3637,Z7144⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z7407 u55 55) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1599 96),(R u113 Z2551 113),Z4293⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7697,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u68 Z1848 68),Z2993,Z4713⟩,⟨⟨(R u32 Z1212 32),(R (R Z7829 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2067 112),Z3322,Z7021⟩,⟨(R u32 Z1419 32),Z2326,Z3701,(R (R Z7297 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z7343 u11 11) u75 75),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1498,Z2347,Z3830⟩,⟨⟨(R u74 Z607 74),Z7459,(R u74 Z607 74),(R u74 Z607 74)⟩,(R u49 (R u1 Z1669 1) 49),Z2668,Z4413⟩,⟨⟨(R u68 Z1021 68),Z7732,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z1896,Z3054,(R (R Z6923 u11 11) u75 75)⟩,⟨Z1281,Z2164,Z3498,(R (R Z7078 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7361 u11 11) u75 75),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1520 32),(R u112 Z2429 112),Z3884⟩,⟨⟨(R u74 Z714 74),Z7536,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1750,(R u54 Z2750 54),Z4579⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7772 u55 55) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z1957,Z3147,Z6960⟩,⟨(R u74 Z1341 74),Z2203,Z3561,Z7129⟩⟩,⟨⟨⟨Z308,(R (R Z7382 u11 11) u75 75),Z308,Z308⟩,(R u96 Z1560 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4193⟩,⟨⟨(R Z906 u50 50),(R (R Z7608 u55 55) u119 119),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1811,(R u113 Z2934 113),Z4673⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z7797,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,Z2025,(R (R Z3236 u55 55) u64 64),(R (R Z7005 u55 55) u119 119)⟩,⟨Z1395,(R u112 Z2275 112),Z3644,Z7150⟩⟩,⟨⟨⟨(R u68 Z380 68),(R (R Z7419 u55 55) u119 119),(R u68 Z380 68),(R u68 Z380 68)⟩,(R u96 Z1603 96),(R u113 Z2558 113),Z4307⟩,⟨⟨Z968,Z7702,Z968,Z968⟩,(R u68 Z1857 68),Z2997,Z5794⟩,⟨(R u32 Z1221 32),(R u112 Z2074 112),Z3327,(R (R Z7053 u11 11) u75 75)⟩,⟨(R u96 Z1440 96),Z2331,Z3756,(R (R (R (R Z7303 u11 11) u55 55) u75 75) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18643 ok18643)
