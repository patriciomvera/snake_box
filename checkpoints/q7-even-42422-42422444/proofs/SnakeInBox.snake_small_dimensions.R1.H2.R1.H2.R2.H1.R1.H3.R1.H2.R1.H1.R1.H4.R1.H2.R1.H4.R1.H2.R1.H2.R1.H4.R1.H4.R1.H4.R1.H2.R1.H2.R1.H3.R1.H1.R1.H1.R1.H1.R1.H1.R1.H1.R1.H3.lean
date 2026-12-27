import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14418 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 13556596778) (lf 1335435) (lf 1335435)) (lf 4228309023) (lf 140204511772862) (lf 7231763265011608305676)) (node (node (lf 14429708441) (lf 9224416987425234813010) (lf 14429708441) (lf 14429708441)) (lf 43435743043599) (lf 3195205) (lf 747675606824828942)) (node (lf 128105521160359) (lf 138003407855771) (lf 810737552788455440) (lf 115454224187412)) (node (lf 93091568025198314593337364) (lf 16175186096) (lf 1080962877555081268) (lf 945840589646479386))) (node (node (node (lf 24740957921293) (lf 909835981346619442) (lf 24740957921293) (lf 24740957921293)) (lf 1515697) (lf 3326221) (lf 1098955282677137420)) (node (lf 6107144219) (lf 6107603027) (lf 3539285) (lf 7748515294555805351950)) (node (lf 11068316686594672508940) (lf 6376054815) (lf 783715955829489692) (lf 909834881834975252)) (node (lf 8120639541) (lf 13724936103172250681396) (lf 1135019267223158860) (lf 130852219371546))) (node (node (node (lf 96217938927759) (lf 1126015363751493682) (lf 96217938927759) (lf 96217938927759)) (lf 179225630408775) (lf 3522847) (lf 1044912086343630860)) (node (lf 1302559) (lf 12544308436063486623764) (lf 3342691) (lf 9076897040647423164430)) (node (lf 131404458746023) (lf 1621361844068098088) (lf 918823944785068062) (lf 14093533204)) (node (lf 67624193450027) (lf 139654621749462) (lf 3355713556) (lf 16778215460))) (node (node (node (lf 96766755176584) (lf 9224281871739832057924) (lf 96766755176584) (lf 96766755176584)) (lf 1486246157188972619) (lf 3309867) (lf 747675606019375118)) (node (lf 161631833489447) (lf 8120901705) (lf 3187075) (lf 294932)) (node (lf 11879686289) (lf 16040943819) (lf 981879287706239020) (lf 10335059994)) (node (lf 8389107765) (lf 68727731871803) (lf 74769609424904) (lf 9224317884044176670758)))) (node (node (node (node (lf 1188989886728962057) (lf 1126015363751493674) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12819325103) (lf 1056889) (lf 8781289767206029213708)) (node (node (lf 14362787992) (lf 9003083080138081812562) (lf 14362787992) (lf 14362787992)) (lf 131405532717255) (lf 3211591) (lf 9529802766)) (node (lf 1044931881915957384) (lf 2072795) (lf 734172511369134104) (lf 137447141097492)) (node (lf 1499191) (lf 7852679251) (lf 918836589504331834) (lf 1107970178647736346))) (node (node (node (lf 1207006484530069517) (lf 945866977925742642) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1663171) (lf 3457297) (lf 7748326142271943819276)) (node (lf 6107389979) (lf 7718264915) (lf 3318163) (lf 9224254820455253835790)) (node (lf 12617883788) (lf 23757471850) (lf 900809546141335580) (lf 909835981346619412)) (node (lf 12416639145) (lf 136905641074869) (lf 981902377450422358) (lf 9224480007033692536858))) (node (node (node (lf 927828394321764490) (lf 15972810802) (lf 927828394321764490) (lf 927828394321764490)) (lf 1646665) (lf 3260709) (lf 1107962482066341900)) (node (lf 270367) (lf 16443416773) (lf 3285391) (lf 84665750994964)) (node (lf 1071953480082833550) (lf 132506789159081) (lf 810740302842593320) (lf 15570108436)) (node (lf 67623924883483) (lf 2039929) (lf 84671052791834) (lf 945847186716246054))) (node (node (node (lf 417819) (lf 134153572876356) (lf 417819) (lf 417819)) (lf 8634058123378647646346) (lf 3277107) (lf 891790796242714638)) (node (lf 100066833784994) (lf 67626072694859) (lf 3391869) (lf 891803990382395412)) (node (lf 3691421747) (lf 13503521126143666798638) (lf 810743601377476654) (lf 91269800181786)) (node (lf 12685107381) (lf 1144052860663447770) (lf 9126969352) (lf 107756703334442)))) (node (node (node (node (lf 109962438246537) (lf 1126035154961088554) (lf 109962438246537) (lf 109962438246537)) (lf 12819226783) (lf 3350935) (lf 76968230027276)) (node (node (lf 10330573028833030774804) (lf 9224480037820018114642) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1071970524325265550) (lf 3162443) (lf 909805195020877838)) (node (lf 1342104577880981547) (lf 1745053) (lf 837759151089598488) (lf 115454224252948)) (node (lf 65425170161703) (lf 7986896947) (lf 981886984287633466) (lf 7748515301152875118618))) (node (node (node (lf 918820095555379338) (lf 1098989367538040882) (lf 918820095555379338) (lf 918820095555379338)) (lf 178125984563269) (lf 3391773) (lf 1098955282677268492)) (node (lf 981886983952621706) (lf 119861130453186) (lf 3490145) (lf 8781559984283183562766)) (node (lf 61026049810471) (lf 1925283) (lf 1080953531236483100) (lf 1107994367903711252)) (node (lf 12416622745) (lf 1135041811574325428) (lf 1144052854756982908) (lf 115454224252964))) (node (node (node (lf 9346855575561) (lf 1099009158747635762) (lf 9346855575561) (lf 9346855575561)) (lf 40136939708425) (lf 3211559) (lf 111060070252556)) (node (lf 1368227) (lf 12618104422856315822162) (lf 3539313) (lf 10334978068)) (node (lf 7583703087) (lf 1925227) (lf 981877088682983464) (lf 16778215444)) (node (lf 104466222637210) (lf 136905775554793) (lf 1108000964973576225) (lf 1125991174495420454))) (node (node (node (lf 3556974613) (lf 9224480031222948347974) (lf 3556974613) (lf 3556974613)) (lf 42336231399437) (lf 3350935) (lf 9529622542)) (node (lf 31338833174565) (lf 12765696389844703002650) (lf 3506557) (lf 1071947978161569812)) (node (lf 7718002739) (lf 132507191861423) (lf 837768497676632116) (lf 891797393312661530)) (node (lf 12685058221) (lf 1711438235534573628) (lf 909801896485994504) (lf 409642)))) (node (node (node (node (lf 10403045515) (lf 1071964470836232242) (lf 10403045515) (lf 10403045515)) (lf 1564857) (lf 3547567) (lf 891789696731086860)) (node (lf 1269787) (lf 7583965257) (lf 3342667) (lf 1071934784022134798)) (node (lf 1417261) (lf 1135026967093543068) (lf 981874339165716504) (lf 134148203626516)) (node (lf 16577388711) (lf 2007157) (lf 954875282128011340) (lf 111061009776666))) (node (node (node (lf 1216014782356914191) (lf 14093533234) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 1026937276696404162) (lf 3522845) (lf 1125976880844193804)) (node (lf 10478020867438799962124) (lf 64327135158293) (lf 3195235) (lf 115458251046926)) (node (lf 91277957943850287122169870) (lf 16443547845) (lf 774708756708950046) (lf 1071967769371164692)) (node (lf 16711622809) (lf 13798705064518622036022) (lf 76969169657868) (lf 13556596772))) (node (node (node (lf 79724190736521) (lf 1126034055449444402) (lf 79724190736521) (lf 79724190736521)) (lf 1663051) (lf 3522857) (lf 130851279847436)) (node (lf 160532187676709) (lf 5973401685) (lf 3252619) (lf 2818867220)) (node (lf 11879702701) (lf 8255266891) (lf 837764099630121004) (lf 1126034055449444372)) (node (lf 4094124085) (lf 2056315) (lf 7748263089678137262088) (lf 7748542329347709157414))) (node (node (node (lf 46731190542357) (lf 137452510462026) (lf 46731190542357) (lf 46731190542357)) (lf 13758931085) (lf 3506497) (lf 1125977980355641358)) (node (lf 89464347826477860678582280) (lf 14698504347) (lf 734170311808974864) (lf 3355787284)) (node (lf 29140480991253) (lf 13577380161132323209264) (lf 954862087988478004) (lf 1125984577425588250)) (node (lf 1564735) (lf 139105000128700) (lf 111059801817096) (lf 13153894442))))) (node (node (node (node (node (lf 13020446858) (lf 1126010965704917034) (lf 13020446858) (lf 13020446858)) (lf 8523341879) (lf 140204511707326) (lf 7453124193896525578252)) (node (node (lf 14429905055) (lf 130855977467986) (lf 14429905055) (lf 14429905055)) (lf 61028197556239) (lf 3293509) (lf 882783596853936142)) (node (lf 128104447402121) (lf 138003407790235) (lf 837759150552727568) (lf 344084)) (node (lf 12617973941) (lf 16175136944) (lf 1116991674574110772) (lf 1044919782925025306))) (node (node (node (lf 42333143965709) (lf 945864778902454322) (lf 42333143965709) (lf 42333143965709)) (lf 104466222612656) (lf 3211535) (lf 1125976880844013580)) (node (lf 50031738724379) (lf 7718215763) (lf 3359063) (lf 107761669537806)) (node (lf 103365905588364) (lf 8523604047) (lf 810737553593761820) (lf 945863679390810132)) (node (lf 3825541145) (lf 13724918087124272185396) (lf 1144026466477916236) (lf 134150754304026))) (node (node (node (lf 113810124972175) (lf 15570108466) (lf 113810124972175) (lf 113810124972175)) (lf 179226167279687) (lf 3178789) (lf 9395650572)) (node (lf 10551960982613844549658) (lf 14295916741) (lf 3211625) (lf 9224470993237368012814)) (node (lf 131403384938639) (lf 1621361843598065704) (lf 981874339568369694) (lf 1098993765584617492)) (node (lf 32439015923739) (lf 139654621749430) (lf 8657453076) (lf 11140415526))) (node (node (node (lf 221205) (lf 115461874925636) (lf 221205) (lf 221205)) (lf 129207314800843) (lf 3326251) (lf 78068144308238)) (node (lf 161631833538599) (lf 8120901657) (lf 3219847) (lf 91262283989012)) (node (lf 16174686381) (lf 16846250187) (lf 1080958479508570156) (lf 1125984577425539098)) (node (lf 4094009373) (lf 69827243499579) (lf 74770146295816) (lf 134151559610406)))) (node (node (node (node (lf 92919001391241) (lf 15972810794) (lf 92919001391241) (lf 92919001391241)) (lf 12819325087) (lf 1056881) (lf 9076437672385918910476)) (node (node (lf 14362787998) (lf 9224444009022999085138) (lf 14362787998) (lf 14362787998)) (lf 131405532717199) (lf 3227975) (lf 1071934784022069262)) (node (lf 1044936279962468488) (lf 1794205) (lf 756694357796782104) (lf 107756703334420)) (node (lf 34638307680295) (lf 7852679219) (lf 927843788759089210) (lf 1125984577425653786))) (node (node (node (lf 1207006484530167821) (lf 1044946171204288562) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1728707) (lf 3408153) (lf 84671790792716)) (node (lf 837756402579759242) (lf 981902380739748034) (lf 3375457) (lf 7748542316153569624078)) (node (lf 1433647) (lf 1925349) (lf 918823944650850332) (lf 945864778902454292)) (node (lf 12416639129) (lf 1135043461982748884) (lf 1135024764781297750) (lf 3355787300))) (node (node (node (lf 927837190414786698) (lf 16375513138) (lf 927837190414786698) (lf 927837190414786698)) (lf 44535120453701) (lf 3309861) (lf 1125976880844259340)) (node (lf 270365) (lf 134154714497220) (lf 3408241) (lf 891797393312530452)) (node (lf 1071961176731410574) (lf 136904835670185) (lf 837761900606865448) (lf 15972810772)) (node (lf 94905178124558541550665754) (lf 66528440393833) (lf 1125984577425514522) (lf 11140481062))) (node (node (node (lf 679963) (lf 137452107808836) (lf 679963) (lf 679963)) (lf 8634058124478159274122) (lf 3326259) (lf 909805195020632078)) (node (lf 100067236438178) (lf 50033349713947) (lf 3416479) (lf 909818389160312852)) (node (lf 7717953587) (lf 13503584176538449985582) (lf 837765199141748782) (lf 9224119719063502241818)) (node (lf 12685107373) (lf 1144052860663447738) (lf 1071931485487005704) (lf 108856349179946)))) (node (node (node (node (lf 9597722763) (lf 909834881834975282) (lf 9597722763) (lf 9597722763)) (lf 17114325151) (lf 3449251) (lf 747674506507747340)) (node (node (lf 10330573028833030774792) (lf 137454926381166) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 5436465229) (lf 3195211) (lf 945833992576712718)) (node (lf 1342130966160048171) (lf 2072781) (lf 878304192119652376) (lf 127550328553492)) (node (lf 12416639143) (lf 8255332435) (lf 1080966176089964602) (lf 107762474844186))) (node (node (node (lf 918828891648401546) (lf 1107996566926999602) (lf 918828891648401546) (lf 918828891648401546)) (lf 178126521434181) (lf 3440925) (lf 91268860657676)) (node (lf 15944730714125) (lf 1744981) (lf 3514795) (lf 9002920913168100835342)) (node (lf 34637770743823) (lf 128658162860194) (lf 1116982328255512604) (lf 1126008766681628692)) (node (lf 16711622837) (lf 2023543) (lf 7600842279266732589100) (lf 409636))) (node (node (node (lf 82208726765350394861289480) (lf 1108016358136594482) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 57729796874311) (lf 3227943) (lf 115458116829196)) (node (lf 29140078370853) (lf 14430134471) (lf 3178869) (lf 1098962979258581012)) (node (lf 3288703017) (lf 8255299691) (lf 1134999476013858856) (lf 1108016358136594452)) (node (lf 137451705696443) (lf 136905708437688) (lf 1108000965712068690) (lf 7748515307749944885286))) (node (node (node (lf 3557007381) (lf 115462277578826) (lf 3557007381) (lf 3557007381)) (lf 13758980293) (lf 3408193) (lf 1071934784021889038)) (node (lf 22542605918217) (lf 16846119123) (lf 3539325) (lf 1098969576328445972)) (node (lf 11289920815357227335731) (lf 140203773255855) (lf 900818892459933748) (lf 945840589646413850)) (node (lf 12685058205) (lf 1711438235534524476) (lf 945830694041829384) (lf 130849266090026)))) (node (node (node (node (lf 13624270987) (lf 1098986069003108402) (lf 13624270987) (lf 13624270987)) (lf 1564849) (lf 3178761) (lf 909804095509004300)) (node (lf 32437673631771) (lf 7583965201) (lf 3359055) (lf 1098956382189010958)) (node (lf 26941055131685) (lf 6376087639) (lf 1134996726496591896) (lf 135247849472020)) (node (lf 1515577) (lf 68727597867093) (lf 981896879892283468) (lf 115459056353306))) (node (node (node (lf 1216014783430656015) (lf 1071972167417741362) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1026937276964839618) (lf 3359007) (lf 882782497342373900)) (node (lf 10478020867438799912972) (lf 64327403610181) (lf 3228003) (lf 9224317870850037137422)) (node (lf 97318524477583) (lf 1908841) (lf 810737553727979550) (lf 1098989367538040852)) (node (lf 1531963) (lf 140204444672215) (lf 76974471397388) (lf 1126010965704917028))) (node (node (node (lf 97316511015053) (lf 1126035154961088562) (lf 97316511015053) (lf 97316511015053)) (lf 50033081294923) (lf 3162411) (lf 134149814779916)) (node (lf 1368103) (lf 5973385289) (lf 3408249) (lf 3355738132)) (node (lf 11879702697) (lf 8255266859) (lf 918828892922937388) (lf 1126035154961088532)) (node (lf 4094124077) (lf 69827377979499) (lf 639585915219591176) (lf 9224281855247157641254))) (node (node (node (lf 46732801155093) (lf 9076897073632771997770) (lf 46732801155093) (lf 46732801155093)) (lf 1695823) (lf 3522881) (lf 693632411296284686)) (node (lf 97318121824393) (lf 16846119067) (lf 734172510832263184) (lf 107756703268884)) (node (lf 64324987412517) (lf 13577380161132323012656) (lf 954870335466537012) (lf 882790193923768346)) (node (lf 4228341815) (lf 69827243729007) (lf 115457848393736) (lf 1126007667169984554))))) (node (node (node (node (node (lf 1122313) (lf 14093533226) (lf 1122313) (lf 1122313)) (lf 8523341855) (lf 1056895) (lf 7748272099076415275020)) (node (node (lf 12215107736) (lf 134154512400466) (lf 12215107736) (lf 12215107736)) (lf 61028197523471) (lf 3342661) (lf 909805195020812302)) (node (lf 828759099802173576) (lf 1794261) (lf 918823943845543952) (lf 130849266024468)) (node (lf 16376070325) (lf 7986913395) (lf 1135006073083625524) (lf 10335174682))) (node (node (node (lf 42334217805837) (lf 13288128562) (lf 42334217805837) (lf 42334217805837)) (lf 1614019) (lf 3244303) (lf 693631310845132812)) (node (lf 3959676955) (lf 6107619411) (lf 3424599) (lf 8781532962685419290638)) (node (lf 12617908397) (lf 12987084340326780502048) (lf 819744752848519196) (lf 13153894420)) (node (lf 8120639513) (lf 139104933028021) (lf 981901277938794580) (lf 137449289236506))) (node (node (node (lf 113811198713999) (lf 1071984262045827122) (lf 113811198713999) (lf 113811198713999)) (lf 179226167328839) (lf 3195173) (lf 1071933684510507020)) (node (lf 10671579279) (lf 16443416787) (lf 3211631) (lf 9224480000436622770190)) (node (lf 855780697969049742) (lf 136904835899561) (lf 1134996726899245086) (lf 1108000964973576212)) (node (lf 67623924949035) (lf 136356019486902) (lf 270356) (lf 882796790993535014))) (node (node (node (lf 417813) (lf 9224317900536851087428) (lf 417813) (lf 417813)) (lf 8043708269824413548682) (lf 3457325) (lf 78068681179150)) (node (lf 819750800968704162) (lf 1794139) (lf 3244411) (lf 91262820859924)) (node (lf 11879653521) (lf 1957999) (lf 1135001675037114412) (lf 7453232287984164061210)) (node (lf 8389107757) (lf 114248139087094465260372026) (lf 909801896485748744) (lf 137450094542886)))) (node (node (node (node (lf 110512261177481) (lf 16375513130) (lf 110512261177481) (lf 110512261177481)) (lf 17114325179) (lf 3252619) (lf 9224011624975863758860)) (node (node (lf 1253401) (lf 9076897078030818508882) (lf 1253401) (lf 1253401)) (lf 130855776895174) (lf 3293511) (lf 1098956382188945422)) (node (lf 1044936280432255112) (lf 1745101) (lf 774708756306296856) (lf 108856349179924)) (node (lf 65425170161715) (lf 8255365235) (lf 954865386523361338) (lf 7305793443383040573466))) (node (node (node (lf 112709673787531) (lf 13556596786) (lf 112709673787531) (lf 112709673787531)) (lf 1613893) (lf 3424537) (lf 9224065668171392303116)) (node (lf 981871590655615114) (lf 117661972979906) (lf 3408225) (lf 8560199055398266290190)) (node (lf 34637770743847) (lf 1876163) (lf 954852741669879836) (lf 13288128532)) (node (lf 16711622839) (lf 1135043461982748852) (lf 1135026963804553306) (lf 344100))) (node (node (node (lf 927837191354310794) (lf 16509747250) (lf 927837191354310794) (lf 927837191354310794)) (lf 48933166964805) (lf 3326245) (lf 107761535320076)) (node (lf 270361) (lf 1761367) (lf 3457393) (lf 909811792090447892)) (node (lf 1071961176664227982) (lf 1080992018976014504) (lf 918826693899681832) (lf 16375513108)) (node (lf 138001394393243) (lf 113643749955258445950812216) (lf 1125984577896005658) (lf 1098969576328544294))) (node (node (node (lf 679987) (lf 9224281872839343685702) (lf 679987) (lf 679987)) (lf 1679437) (lf 3391797) (lf 945833992576466958)) (node (lf 1384489) (lf 67626072694811) (lf 3441021) (lf 945847186716147732)) (node (lf 3959873587) (lf 140203907735759) (lf 918829992434565166) (lf 84665751126042)) (node (lf 12685107357) (lf 1135045110511911098) (lf 1098953083653881864) (lf 111055640870954)))) (node (node (node (node (lf 10403029131) (lf 945863679390810162) (lf 10403029131) (lf 10403029131)) (lf 96718788214909369626001440) (lf 3482023) (lf 76968632680460)) (node (node (lf 84628054252200188107194376) (lf 9224480053213180903534) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5436448841) (lf 3244363) (lf 1044913185855258638)) (node (lf 1342130966965354539) (lf 1679517) (lf 918823944382414872) (lf 409620)) (node (lf 16577405111) (lf 8255332403) (lf 1135009371618508858) (lf 8781532969282489057306))) (node (node (node (lf 918828892453707914) (lf 1126010965704917042) (lf 918828892453707914) (lf 918828892453707914)) (lf 178126521466949) (lf 3473693) (lf 76969169731596)) (node (lf 85835946946058649289785356) (lf 64327135158341) (lf 3539297) (lf 9076707889463073259534)) (node (lf 61026049810447) (lf 16443580645) (lf 1134996726765027356) (lf 945866977925742612)) (node (lf 12416524441) (lf 69826975031351) (lf 7600878308063751618604) (lf 13153894436))) (node (node (node (lf 82209907429036952849072136) (lf 1126030756914511922) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 57729259986953) (lf 3309863) (lf 9002956940865608237068)) (node (lf 160531650773029) (lf 16577650899) (lf 3277173) (lf 1125984577425457172)) (node (lf 7583703085) (lf 7449960523) (lf 783720904101576748) (lf 1126030756914511892)) (node (lf 137451571470490) (lf 136905708339384) (lf 5682227753418909384712) (lf 107763280150566))) (node (node (node (lf 5704491029) (lf 130855440597066) (lf 5704491029) (lf 5704491029)) (lf 112713566560397) (lf 3440961) (lf 1098956382188765198)) (node (lf 57727112241189) (lf 14698569883) (lf 3383707) (lf 1107976775717404692)) (node (lf 1482805) (lf 1974385) (lf 918833290969448500) (lf 10335109146)) (node (lf 16980091061) (lf 16980599029) (lf 9127215112) (lf 137447141163050)))) (node (node (node (node (lf 13624369291) (lf 1107993268392067122) (lf 13624369291) (lf 13624369291)) (lf 1548473) (lf 3293449) (lf 945832893064839180)) (node (lf 50029859676187) (lf 50033618231379) (lf 3539279) (lf 1107963581577969678)) (node (lf 33538124898341) (lf 6376087631) (lf 756694358065217564) (lf 137447141163028)) (node (lf 3825655849) (lf 68727597867061) (lf 1080976071694614604) (lf 8781596019677272358938))) (node (node (node (lf 1216014783430770703) (lf 1098993765584617522) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1630279) (lf 3408159) (lf 909804095509250060)) (node (lf 103914386186381) (lf 64327135043605) (lf 3260771) (lf 9224416950041839468558)) (node (lf 131403519221903) (lf 66528037642281) (lf 837759151492251678) (lf 1126010965704917012)) (node (lf 34638576115755) (lf 140204444672183) (lf 909805195020738574) (lf 14093533220))) (node (node (node (lf 97316511015049) (lf 7748542345840383574084) (lf 97316511015049) (lf 97316511015049)) (lf 1486246156383649867) (lf 3195179) (lf 137448349712396)) (node (lf 30239724216359) (lf 8120901717) (lf 3424633) (lf 108856349065236)) (node (lf 11879702673) (lf 7181262891) (lf 927836092177694764) (lf 909811792090529818)) (node (lf 4094124061) (lf 69827377979483) (lf 78074452492296) (lf 115459861659686))) (node (node (node (lf 46732801187861) (lf 9224471026222716846154) (lf 46732801187861) (lf 46732801187861)) (lf 44535523139655) (lf 3547567) (lf 84671925010446)) (node (lf 128104984289447) (lf 138003407855819) (lf 756694357259911184) (lf 108856349114388)) (node (lf 64324987412501) (lf 111225898279995991730552880) (lf 963869287243235380) (lf 891797393312727066)) (node (lf 4228341807) (lf 115457138711704186097745982) (lf 9224317867551502254088) (lf 909835981346619434))))) (node (node (node (node (node (lf 22541666230281) (lf 1108000964973576234) (lf 22541666230281) (lf 22541666230281)) (lf 12819325111) (lf 1056893) (lf 78074720927756)) (node (node (lf 14362591384) (lf 135254024044626) (lf 14362591384) (lf 14362591384)) (lf 100949364644900102929465358) (lf 3162439) (lf 945833992576647182)) (node (lf 1044936280432255142) (lf 1794253) (lf 954852740864573456) (lf 135247849406484)) (node (lf 16376103093) (lf 8255348851) (lf 1144013272338382900) (lf 1098962979258777626))) (node (node (node (lf 1206988891270283277) (lf 1071965570347876402) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 1630403) (lf 3293455) (lf 693631311784656908)) (node (lf 6107160603) (lf 7718232147) (lf 3539291) (lf 9076680867865308987406)) (node (lf 11812577420) (lf 942187) (lf 837759151358033948) (lf 1071964470836232212)) (node (lf 12416639157) (lf 136905641205973) (lf 1135023665269669972) (lf 9224470999834437779482))) (node (node (node (lf 783713206245908618) (lf 1126027458379579442) (lf 783713206245908618) (lf 783713206245908618)) (lf 117661570228418) (lf 3227941) (lf 1098955282677383180)) (node (lf 104464276209806) (lf 134704470319301) (lf 3244399) (lf 84665214124052)) (node (lf 1071961176731410598) (lf 136905372803241) (lf 774711505823563816) (lf 1126015363751493652)) (node (lf 67623924949019) (lf 139654554370230) (lf 1056788) (lf 909818389160411174))) (node (node (node (lf 679957) (lf 130855037943876) (lf 679957) (lf 679957)) (lf 8634004080183119200394) (lf 3359023) (lf 882783596853755918)) (node (lf 95668787273890) (lf 67626341195859) (lf 3375485) (lf 882796790993436692)) (node (lf 16174686377) (lf 62129856929871) (lf 1144008874291871788) (lf 7748380193164053757978)) (node (lf 8389107741) (lf 140204713140411) (lf 945830694041583624) (lf 9224480013630762303526)))) (node (node (node (node (lf 92369178460297) (lf 16778215466) (lf 92369178460297) (lf 92369178460297)) (lf 17114325175) (lf 3318163) (lf 693631310173995020)) (node (node (lf 10330573015638421438472) (lf 9224471030620763357266) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 130855776862350) (lf 3342663) (lf 1125977980355821582)) (node (lf 32438747504683) (lf 2072789) (lf 810737553325326360) (lf 111055640870932)) (node (lf 65424633258023) (lf 7986896979) (lf 963872585778118714) (lf 7453367395972985421850))) (node (node (node (lf 774704907479523466) (lf 1071967769371164722) (lf 774704907479523466) (lf 774704907479523466)) (lf 46734412161093) (lf 3375389) (lf 76969169682444)) (node (lf 981886983818403978) (lf 119860996235458) (lf 3440993) (lf 111060204470286)) (node (lf 25841409253391) (lf 1876131) (lf 981874339434151964) (lf 1071965570347876372)) (node (lf 12416622761) (lf 1117027413064843444) (lf 1144034163059310682) (lf 107756703334436))) (node (node (node (lf 1187857) (lf 16778215474) (lf 1187857) (lf 1187857)) (lf 57729259987013) (lf 3162407) (lf 7748542315054057996300)) (node (lf 270353) (lf 65426781003847) (lf 3482023) (lf 945840589646282772)) (node (lf 3288719405) (lf 1117020815994978472) (lf 954855490918711336) (lf 16509747220)) (node (lf 138001528610971) (lf 113643749955257345633878072) (lf 137447141163041) (lf 1107976775717503014))) (node (node (node (lf 1946361877) (lf 115462009143366) (lf 1946361877) (lf 1946361877)) (lf 44535388921925) (lf 3391803) (lf 1044913185855012878)) (node (lf 26940786663461) (lf 67626072629275) (lf 3473789) (lf 11140382740)) (node (lf 7717969971) (lf 140203907735727) (lf 819754099167117364) (lf 882790193923702810)) (node (lf 16980091067) (lf 14020102025499227619388) (lf 909801896485928968) (lf 115454224252970)))) (node (node (node (node (lf 13624254603) (lf 13153894450) (lf 13624254603) (lf 13624254603)) (lf 1564861) (lf 3514795) (lf 76969169551372)) (node (node (lf 12349284488) (lf 9224480056511715786868) (lf 12349284488) (lf 12349284488)) (lf 7583965261) (lf 3293515) (lf 9529868302)) (node (lf 1342130966965370923) (lf 2072733) (lf 954852741401444376) (lf 130849266090004)) (node (lf 12819292327) (lf 7718199347) (lf 1144016570873266234) (lf 9224254827052323602458))) (node (node (node (lf 1171471) (lf 1044950569250865202) (lf 1171471) (lf 1171471)) (lf 1026932878649893058) (lf 3490077) (lf 9395585036)) (node (lf 10478020867438799962132) (lf 46734814781461) (lf 3162467) (lf 9224281842053018107918)) (node (lf 61026049777679) (lf 15638241477) (lf 1144003926019784732) (lf 13556596756)) (node (lf 16711622825) (lf 13798732086666477846614) (lf 7527109346167288709164) (lf 945866977925742628))) (node (node (node (lf 82209907429036952849055752) (lf 1108019656671526962) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128106595131529) (lf 3326247) (lf 9076743917160580661260)) (node (lf 160532187643941) (lf 135254360342726) (lf 3211639) (lf 91262015537172)) (node (lf 7583703057) (lf 7449960491) (lf 810742501865848876) (lf 1108019656671526932)) (node (lf 137451705688218) (lf 136905574121656) (lf 630578717978099720) (lf 9002893904764476096550))) (node (node (node (lf 5704687637) (lf 134153975529546) (lf 5704687637) (lf 5704687637)) (lf 13758980237) (lf 3473729) (lf 1107963581577723918)) (node (lf 57727112224777) (lf 16846119115) (lf 3506559) (lf 1125991174495322132)) (node (lf 33538661834789) (lf 13577380161132323209296) (lf 927840490224205876) (lf 1098962979258712090)) (node (lf 16980091053) (lf 16980549821) (lf 1098953083654127624) (lf 909834881834975274)))) (node (node (node (node (lf 1155085) (lf 1126007667169984562) (lf 1155085) (lf 1155085)) (lf 1548465) (lf 3293453) (lf 9395404812)) (node (lf 3959660571) (lf 5839167571) (lf 3391829) (lf 1125977980355887118)) (node (lf 24741897609229) (lf 6376087583) (lf 774708756574732316) (lf 891820483057057812)) (node (lf 3825639465) (lf 68727329169461) (lf 1117004868713644108) (lf 9224317877447106904090))) (node (node (node (lf 96216999387275) (lf 1108000964973576242) (lf 96216999387275) (lf 96216999387275)) (lf 1468220762757857351) (lf 3473695) (lf 945832893065084940)) (node (lf 10537361549) (lf 12544182333624451366932) (lf 3309923) (lf 137448483930126)) (node (lf 105015105872015) (lf 66527500509225) (lf 878304192522305566) (lf 1044950569250865172)) (node (lf 34638576050203) (lf 136905775308983) (lf 909805198712061966) (lf 1126015363751493668))) (node (node (node (lf 96766755192972) (lf 111063828348996) (lf 96766755192972) (lf 96766755192972)) (lf 1486246157188956235) (lf 3244331) (lf 693632409685622798)) (node (lf 161631296618535) (lf 5973385241) (lf 3449251) (lf 115454224138260)) (node (lf 11879686313) (lf 16846282987) (lf 954857689941966892) (lf 945840589646364698)) (node (lf 4094074909) (lf 69827377979451) (lf 747672307484491784) (lf 9002956955159259398182))) (node (node (node (lf 12282224793) (lf 9224480033421971603530) (lf 12282224793) (lf 12282224793)) (lf 61028197556295) (lf 3178821) (lf 9529753614)) (node (lf 101716168335497) (lf 120410684874907) (lf 774708755769425936) (lf 111055640805396)) (node (lf 64324987297813) (lf 13577380161131920359472) (lf 981883685752750132) (lf 909811792090644506)) (node (lf 4228341791) (lf 140204578889967) (lf 639588116256112652) (lf 1126008766681628714))))))
set_option maxRecDepth 524288 in
private def p14418 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2566159823481930c7c064495786020aba495c2cd1255255616182ae92a70b1c15641018202039a4a8c3290502248205ec101032603a2055c0bd015513561af84d481fb03f407340bf817e02b24a7c0670e152536213846091c3095c470494b884212124a4c0f301a922b64568944928f04d4089494584fe09124a1c06d00ce1b924a0c2e504c124fe09780e2927b01b449dc0670c2d24e64568242926f089419b8332926b12ec09788a9022524ce1278242882f04bc08943fd882e0ff2493c2550485244e033871692170f2c1d148bb850222ec12e48c9818a011a0e7c2eb119107360e681cf0445136e26d84e907dd09e613c823a920b019c36d490381ee035247fc14301cd229607580e9025603b408984f791a20352275c3f507d9138e20880d509c3044c26fc0ed0256039a26cc015044a000a26ac2251215105e20b84f6846f0974124826d046d134e0ba80d885e30a0412240c981920bc205ac0cb0169129e06584a6899f0b7c48144c981962292261c0cb09b112a600e892688fb0b7c489415188160542238c40711fd10a62048428880b102c48243cf88120f3a05cc0cb017102de06580b68177032c05d43fd880a0ff2029c0cf00a50f3620483cc80af033c02b437988160de21bbc40b06ed02560668094811f03340474091819a02421f7c40707dd0fce20383f287e3101c1f8437b88160dea21cc47d087111ae238846a884311c4210441f8952107a20ec4a9083911962678464894b137c252446f89d611ba25fc4c909a912be27184c2895713842694329897e0ca2192c4af064911e62558324842b11e410a491b844a22c2061c0c9018501560678054873f07841cf48f5881623d2470c22511c108de112823684cf08a4133423b844a08ea156c22b05590aae11582aa895b0d7412f42af84560aba135c22904d5039e06880e684cb08a41324269845209a2074c0d101d103ae06880ea81cb03440724441844a110223dc215064a12b423d48bd842a11f423d489f818a0122019c01300b200ca448c35906b6200227ac0191235131e26384f510b60e5c44844f587260e5441f42cf86b20b3c17488bc898f0e3c1c8838d10810536194889f098d05260a4821b0299119e27a846692630904457c4890889110e22180d4896f12dc194440f881e098417288af056124be1aa88c2925b0b9446148af859a22ba495c2e5056308ac15848b99172098247cc8f9048124a647b823091cf0314473445388a6038a213c4a9084d0ee61e583b8924f0bfc1354925848a248e244845c91d30364221c32911d2110a453c47f046913961ac82ef04c10f961f288a709c9248622f8244923f031404544bd897a0ca248ec8cd01c1246e062804c898b138c26248d591aa038a48cc8cd01c513062608328897312e41944917859a091248ac24f0461244e065807903460252488c16100bd05460a8837a91ff079c1f84441866e23fa20cc0cb03ba028c05b42f181860bc420c8440873f101c1cf83f2921f04b41be490380f2240a049c0cd0125243619a8332894f129c25983f2914b079c1f980b7096713c421bc4b3086d11de11388a486ff11dc1bf490b86720cca484c1c9022910c60658430920f0b7406581a500f210c604a8431016d240e066890288eb08540498475085b137c216449f8196027418f849f017124160a8837e91e7006c00144a783ce02ea214c39d11e5105620a842888331064253443b89ea10ea481c095086202ea26bc4e309ad240600b800291ff095c11b48ad915a0ca2463c329118e0972218c43109d610aa266c4150999116620c845891fb007400148fb848623e611988f7916a121a47ac15705360dfa479c1e107e523c626d84e989d613a2451c8a3022923be11a88ed890a113406c48eb889e0382241c4a9090511fe194847f11d3138425b48e7803202c2472c0150005106e270841a848f0b4c12348e38032000a450c17f01b11efe1a383d6848f089c12344dd83da081c111447388e6085225ac3291142044a11cc225047112c60688104895b106425a44138826137224fc325086213ac25640b591be02d215fc31b05b20a7419282bf095a13ac24f4417882e12c419247bb8f7e0bac3dd446d842a11b427584728c6b071c31a48e1866e08e21a5c34b07ad237e21b8215082e11e246cc35d0e052306460811488a30ca422880de89b3079c46c4453807a114c212c4d9084923761ff83c691b70d7c19948d9880e085405d8473094713ac218437d88160df423bc215099a133c23b449b89ea128a246c4f50935117e254848c881b103422f4463825e045a227c8cb089d1046208846291af0d7413088c1022d115e071841108ad235622b82450822123a211c4e30845230e4618328892b136424a444d8822113213ac22904ea08ea469c0d911a3232c22d48cf8262044a466c32908a3114427184b89197138422148c9881e097a463c89f092911a62648468918b0164009804a918712fc24b8260916f22dc11848c188c2125e2548496881f125c194840f097d22fe13f88bd84c222ee12288b98912124a45bc491116b138423f48b3816600aa458c013000522be1948245115b12e4244c4e30911117e22f811491570ca445081169153136422f48a7881a12ee25d8328914b0b4c15848a38652228622f889f89b212ea44ec0e31137117444cc4e308a1) (q (ReplayFast.packedGroup 6 0x251a3c7c12f089d037e09780de8ecf093c47d45b781f604ec07343f987f20c240a8453f842e060a0eec1e303ba16da289c22911f9144628885130005119629e853f00050f3e47883ce83e707cc0c1415585aa25ca0a8c2c5055d04860aa8465099a04840988150828305040cb40e9833203a23afc75f0ece0bac17688608ecf2194177885c8ebf1e5c3c882e90f1d1d763b387630ebe0ba43ae47678f760bbc17687b68ecb1d943f0876705de1f623b2c7d705da0ba43b247d78fb61daa3e9c7df0fa61f5c15c86e68fbf1f7c4b586ec8fbf0af415b87de835b269c46d88dd035a0cdc1eb49e186be278212fc27104bd082e10581d29433061c0e9820b0159285e11d8307055d282e03286e288af0344001440b8262115c4ed40cf8816033a250c80b094122561148a0a90a7225442943b7870a0eda253c407094d24261ad8908911f0e5c4474a1581a225c24cac35b132921b600e886c879300741e44a1380b20042501c22901a20d8c48649f1820603a2479c0d106d308a4479434d86d20d324e2c18f127d224e1ab89c4869b122444c8241069a037a436c36314050f261b189f0869f09241e4834e90070d8419947ff85d6200a3fec7fd10da0d743ff47fd86b60d643fe437586ba0d543f9434d81da0d321b4c37506d1128625088009123284c448880e90eb21d41ac8355112521d643c835310e9284e1ad835d10f128460e3880e941f04d408b43ef84e2047c1f747db85d61f6a4f2c16113c90ebe1e883af061e0eb21d7c3d1075d28361e883c0912b0e441ca88948d3f1a7c1c3869a87ab0ec41d581b307a9099e1b0826694170d8c1994a098e3a0e3438d475b87220e543ad4a078df20e44383483f907e0e1441e469d8d3a0e3434f4a058f12277e1c6878a90a7214c1c688548327064c4ef44a186ae21d221cc4390941202e1aa835d1015280e18182689403016401849ff866e1d224fec1ad07ad22e614088b905e1266613d804c918b266446249fb90860cd4425491784f6245a4fcc0f5137927de0bf884a93eb066445249f393e612da310c2b7056a1d32268c2b7056a188222cc1790c4103e607c845909a127ce45a8914911f0e2c1ca888e93e30c0c13548f784a223da440c1790e050dae41b8395110106a6136836b048103ae07581a901cd00be02c802e93df070c08a49b390920d5c3f848f791ee26ca086c0e701d606a408649ed84a2090235dc693072a1aea4f5c393072e1a7a4f4c2bd1109279e1ab880493cb07c409249e386aa22b24e9c24f06b611fa357c9d30d5d24e61ac893893b70d5c26049d993b2276c35849d986aa27624d8c193136203a2104c20901d527861ff83e893bf03fc07449dd80ca19aa4e7c9cf0cea05e434d45db890a08d2072c18901c90f0e03285da84cf0a24135830704cd0d160cc83ff01d20f0c1a281b707ad276e1ab868493b30d7434549d784a208ca4eac305061a09a2130c35d04c1274e1ae8688811b023400449d184a223ea4e7c17b02fe19924d2c1d7134927361ac86be93971afc1ac86ae9217071408a437f80ce19920d2c0cd0349033e067837e817f005405f43a1870a0e82264c3851215129e0f384a689670794259410b880e1322084c10b044204221e6c2e3079926961b189a484bb0d7412e44a9845612a23dfc1b70f7d084e1098400939306e41eb49c7833203aa0a2c159028911d6110821f0305069617181a508e90dfe0ab829b06fd271608f88e8896b0d5c25a49c3913205b407149c185aa0ac2417c28b105d136e16382ae894b136c1e74325864a129416849bf860e13aa4dec11f01a924e61278938804f032c0678026937704d41ab8368937306644da440d864e10324bdc1270ab523061ab8328905f0d8413543ef895a0d74460412983ce0fba093c127043e04a2413c35512f50f360d283cc90430d841458266832f065c0754283904e0a0c1428820904f20bc1408826936f084c063404582ba011402f49b5828603aa4d9c251046126c60da8084935f0ab418282b0935b040c07349ab82be07ac11149a9857a08ca4d3c3ff0781269617e8268877f0efc4b049a386be24324d0c2d505590d2e0db834a8967009405c84b307e1267e0dc8096933b0bf415741d7860e0c3415741d5838a0724364418783aa085c0eb4185830e08740c24923924609024cdc26d06d709ec133414d829a0daa206c40d01b1266613d8240932f105421a49958392045a4c9c1c51155227e00c889e93230e3419448c784e2231a4c7c01d05fe09a24c6c1171317253401e4989895612da21fc415087d261e0bf80d6930b047c4504983870a0ca2227c0f501aa113c06f43b787960eda4c0c357022523b6476823087730e141dc44f789ee045223fc47f046525fe1ae88c6896b04c425a4443823e110a494c24f125123de47b8240925324a4120497d8422031a1a0c3cb06810d36124834c92f709fc12e497989d211ca4bbc0a3005525d615982ac85570b3415982aa92e70c041584971845623924b7c22b11c5195630e82bd0ca925b6395806510451cfe032873e87430f2c1d0496b856a1bca11bc4bb0652125422f823692d30a0412e496785ca0ac4166894492c70b4c4b1496585660aba4b1c2f3056125860d683d2846f0a0411b495f80ca1872206c40d088d08de11b824092bb12ec19484950906097c4adc2e5055e) (ReplayFast.packedGroup 6 0x2bc3d2402f827207940668307000e01141978185075606cc094802f0306085c04783e107be150c2d781ff0136100405c83bb085e16a421d83210185023e0038045065e06141d581b3025200bc0c18217027207940ee80cd060e06c42c8853d07ba0c7c04e85970172100421783b30776126c2c7806f853a0b64168402f825204e40f2800103ba033418381b1015e075c0038045065e06141d581b303e2034423a8183042e031c037808f04ee00bc08280910856128c05c80bb031a0882048c14f07c214640488550831b028c0e381c90a3201e437c414f80021644288854b082611f2047c1e501a2000414d8433011e10b40028105031a053c288854b012301e416f81a301210a6e00080b90176053c110c0790a21023e0008433085a06340a7851100f20b7c047406f800207740668307036202bc0038045065e06141d581b30306085c063813903e2025c040802f031a001c022832f030a0eac0d98183042e11d4094813903ca101c00081dd019a0c1c0d880af03ae053c2c8858f07ba0bbc17682d90b2e01bc327414f829e18d2094c13903ca06141cc812909e210dc14d41f5839e18e2017c001005d04e6066830703ae077400381f1008a15942af81f5027106c600081b083eb001c0668045065e06141d581b3066207a64df81e9030504e600081390ab206c60f48a188273158428f80010376028c1f080af05421e7a066c1dd000e07c4022832f04760c6406681390ab615640fa8221036209c417b87f1101e20040e382f90ee90bde17b884f105a072417c878485ef07140e187a505f221e2110c2f705f607f419e81c30f2609c43cc41fd902e09c441641f583e2001c09c856503ba147c0f380cd0ab2000401a8185073206bc1ec812909e210dc11080b8839f053c32581c30c59053e0e481c50c4d04e606681f1000e00040ee8035008a0c6409c85350b421654012814e831b003c312414f835e088417d81a6827303340f8800103ba00d402281850732063429585990b1204e40d78191029e071408f87b2829f1fc40e38075021504e6066818d0b1207742958045000e06141cc800103e200d418c81f507b20bcc17b82fb0252139c23381a7013615044db803704420ea428280410ada043c0a781fd100220143f88139072e073a110c643038618da0c6c32f03e2001c00081dd006a011418c823b04420bcc17b818d0bed08860c2839903ca0fcc2788437008a001c0ee800103e200d41978319019a08ec1108383035e063417c81a7038e07243f841f583ca0cc41f581f507e613c421b8221074a14dc2cb8025035d0e960f283df0707149c2c68025053701d405d422183221974012852683eb16242d183df032306bc0c887c083e7047c3e040cd83d2001c022832f019a06120eec007008a0cbc0c283ab036607ca0d8c86b0ff2071440b41af8cba190c0e28636834f003c3b041a587ae1dca037c00106620b94135840305160db402f80c70b26140c29e829b0042127a030c0a30f4e1ddc0e28786800f06141848313008a0c5c0fa81f1074a0fd40038182801f18ac08f8774800f000401a833104d20abc10c8221033606bc0d881a703a602bc00385610a3216942cd852f00f2009430f4007800200d4068875d0eca001c28f85330a3a142429285270812054c07981fb03b60692003c32f04761d7c0038061000a003c03783830b3e14540ee85890146241a1c1c02504e2143403c873680df157c0128598801f0e0c007806f0a2d003e0008079056e14440518628800f03443b2875d001e001c27f85050a0e13e427e81e3004a03cc2674007865e08ec3af80d10eca1d741d48383094a163428b854f0146001c2ea44a580f20adc28580f30bb10ea601080230ab50e0e30d862305de183a0f8c18503e20c4c18b83a883e307c4022832f019b0eac0d98182808b03341c1801f024e01121d4c3a9024d104e1ec80d107c21d743b280f30a950f361ec83e103a6149a1b8c0d106e2051a1c1c311061a0e0c1d4c0010062279401a4383860a17dc0a88184819b0b240c24045819a0c4428f830d0ab6008c27f83050ac2000401a80d1070609c412d87d50ff215740228555025e1a8c0218539015a02743c94383866200044ea80ff105903360668184831b063408f833d900209c43fc418d8f6a09c43dc40cd86620c3c1868001062200d418289d5058a03340f484eb015e063419e85a10b5a165401280a30c550cf62fb80250b3616243ae83e10323047c407418d800202bc29785350a4e0f843a880630f4903361d48399061e0c440688183033606bc0d881a7067a14d4299851d0a12149420381e507e6054c06684ed09e622f420983cd032206343e5433d830606c40d78475058a0ea41cc830f061a00041888035060a078c28d85f7004a166c2cf84a50a9a0cec19e83830b39146e2d0851b004a01bc30f44a5830608640cd81b10a2a0b8c25283d907c2074c2c445f7927a194a07fc0650e6d021e062808681f703ec07f82228bdb17b42fb817f0bc517b60bd81790bd920be1638a16904301b43f643d78f3e07143c043a7825e26320cac3a713920f5c0ca80888fc3006c41741cf86aa073a0d5c0870356025a272c27f09c91f7e00d8820895b09c425647db893209723ecc0f301ad1f5e08f840c8f2f1e5c23147bb86ba044a3dbc4170f2f226c49f479186ae))) (q (q (ReplayFast.packedGroup 6 0x1e4c15e86d08047001c187857906120abc189800103de023c1fa8125006a155c08f861f0cb60ae43294021800e00041988021008a27541868305008206ec01185850a4615242ba857f03ce032c07780f101e603d404d809d030e023c04c80ad03d6030401a85571122047c32880b904b610d41d38577082a014c30380430a0102760038585080e034419883d907d20fc410684ef09e6133445e812d0ad2051c1b2836f06f2160204dc0070a46086c10f808f005f074404c809a804701040228305061a0cc400089d5004200bc07780f101ea034c04e85650a3e156c2b0840703c2032c05a820d0142087c04781d107b202641f884f109e610dc45e80b9025a008c2aa815d09fd02d62b085650662159c1f483dd030e213c04c817902f6042a050c1e1080e08340508365016a158c1b7836d0aaa1574097812d063a0a4c12d88bd093a0a1a05ac36503c20a5c1bc837d099604b4274855507e60dcc0bd855d04b620b2050c0d10702051c2b18555052e04c4487409d800207ac093803100c30584092402f8662154c28e81e1005e018403a81eb011e0f641f483f1041a13c40e88437013202e2047c001143101d600080350c85018600f811f024e151a020c045060a0084003800106620fb405780410a92154c28e854b0aa2028c1f0878b005f05e40bd802e8083000418280af06620fb4186800701de03c4020803500c2034c2b2851f0ab2158405a80a307c205e43c540618ae2155c08f81ae808303c40778305000e018402085850a4615c40f3808f037a01d2020c061061a0c1407780f1000202bc05a85950a4e16442c481e1008205ec36480a10a4d0106065840700020fcc253810b09e6007c011809d117a140c232812d122201042b540b580020c14057833107da076403a81c3038a1b5203ac001015e0cc41f680b300ea101c047852f07c20fc42e78978811f101c065847309d2128c23881c9016d01d629a85ad0196028c20c85c911bd018618280ef01e201d400080af06620fb44ea8007011e161429a85950b5a05e40bf80a30efe1e2c03082e9058a1e02047c0f101de000418280af061a001c20380910196079c04785710afe028c1f084710f1613cc0de88bc811f101c07a80f101de03440bc817f07e6139c27784f3091a133445e812d016616442c4856b011e05140ac8365006e0de42c983710b160c74149825b050d02ce0df81c10f1502460008305015e0cc44ea80070a46149c297817902fe0f8441a878b10b20bac162884080eb0cc41f6800703f2049c00f80750122101c05985230a4e14bc0f0817902fe0f842e7897907e502ce20380070196079c23984e909460fcc23880b902fe07242b84091800202bc00385850a6a16542d681df02f2032c05185c911be02e203ac001015e0cc41f6800700ea161429a85950b5a077c05180b50b9a07142e44075800202bc00384070986148c293852f03c20f841f884f3117a173c0e185ca808b001c0228075012215e40bd8714812301d438a8075008a001c19783b1004205ec2c285230a92101c0f3839b01de03c40798583012215bc1df8961077a15f42c382d900d2032c00380b7086210dc287821500fe081429d409181e203bc06581e7080e062c10a843700d202da03ac045000e05fc29180750af10116022800700ca0cbc1d8884a811f03440ac8146808b001c19783b10e9900be2a9851d005e129c04c81c3003e047c2a5854703d6074410d81228043001c010804502fe1614291809100c6023a048c399000e03442bc839b00f2160c287899f037227241e988e113421f4a047c0070b0a03440008331061a0c142bf80b301220c1418680070a4600040f58127003e023c056809b041502ce0688001006a155c08f86328137001c2ba858503ce0f6425984710aae13c40938437003e02e2022c02101a2011404d81790f95026e00385850a46079c1f984f1086e02e400f811f024e155a048c3ed0ae202bc1f0876a808b0084003832f01a2026402281790386148c2b880b3011e0ec43f1408f830e03440008331061a0c141f4820d03a207ac01a8632808b03443e5402181a21bba003c32f066201140038185075606cc06681e9004100be2a9810b0a390086066830703ba00bc047809b00420f842978091038e072405986f88123033418381dd005e00040d880af0272007c0d34021813607740668307027206c4017808f0176024400f8001015e075c29380210a06069c2c8800106620bbc17680b3013a11944db804304d61cd2048c001015e14dc2d7859701460f8404840bb811e077406683070362026c1ef83dd0b21026e09c802f000207740668307036202bc048809b0a4e02cc0f987088137007c0c8408f805e00040ee80cd060e06c40578139000e14d42ca85ad0146023c2d883e301231de408f8762811f001c02285a7019a0c1c2d6800103ba06c405781d70b2a14d405181a5053a16ac1978185075606cc1dd853f080100be00081dd019a0c1c0d880af0272075c0038045065e06141d5802f0a6a169c2ca85ad03c6028c05c81a5011e10bc173829d07c610ec2d585b10776100410981f901861512017c1dd019a0c1c0d88045012200bc2c685a501460f840474091800207740668307036202bc0eb85270a5e0f8404781f504ee02443ff88088123070c427408f8002077406683070362) (ReplayFast.packedGroup 6 0x40c0084043802603140218057844607340554043802604f402d8046807f11bc0e5402d80ae10fc0614017802e2692008c0e7044a095c220801108ae00fc016804282730a0412041298f220a144914125823e1eea091c131130104861c8838b1119042e12a8931120504260b7816b018d038607a80d1897212dc44c88cb01a20382083c06900da01943674105872a264a03ac07501f3019403486d081a305a406b407580ca018403c80750e6d02ee05d8328819b047c485408f8502103a03ac061020a033416a8973011e01d403280d10eb20e2c07c40d180c2023c032839506b20342082c061011e01941c880f991b20346197832d12ba09c4472861e819f006435740cd80ca1d3a065c3950716225a063c8eb01ad02ee22f8483048602e61668975046502d608f88a281670194036872a81470d7440240a180ca01b436f409d88be120c120899b0461025625c89f3091206a2049c1351155023e0478060812301940368734811f01e407f8065011e27fc370806500ea020403088d90e9a17142e3809b071612dc2078091119609ec13f867101ae1d2c27a814301ea1bba048c281096e0ca446188cb0956117c06b824105e2094c19f82bf0745023e032872481030194036874100ca1cb403fc2d3135d01ee4c483a280eb0cd4032874900c201d4169806500d21b4403283390e4a0184032833900ea0b3403d895700f2019439687370ea20e5449c407b85661c943b3872c80f30cac17f801d00bd01d64d7806180ca01b43a0405f93aa0aba029c0f911e9011610b821f0295010e0ae805e808301a403186e4806b0c9c45d403181c6226c3dd402f80d2018c36d40258bc6019c2f9400180021ecc00080650dc1003648287b0800f05fc30b4001801a000444087f08003001c0008579065e009440683b107ea0c4c1fb870307f208ec40282b70ff1009600380010af20cbc01282af142e0bcc17a81870ae200bc15e86c70e12071c37c402f8fd21fec0e3876e804b001c0008579100a0ae43814001800e0004186830f06220c142ba8523006200bc2ab8035004a18da018c57f0a46161400083310ae20fb405780a307c21de2011c0650e85008636981790f0d00360068311065e001c18b83b10136003418a830b06220abc197823b000e0c5c1d885790042028431089e88043218c43482b90e490036003832f0002008402080230086014c2bc807502be049c0928279043a07ac2588045060e15d40188061001a143c2b98079045e1c9203ac0070086014c2bc832f0082008c1d885850042155c08f807503ae01ec442865b0e9a0adc13c886880f715e4197839b0b060d2c11c80a1057a0ae44314075865e000411d80350c9a196c15e861e80a701040118007008616140f380010662275418683050aea15fc022802f0aae00d408f811b00ea194412d857700a610d421b84cd09e211c41ec82e907ba023c3298587042e0b0c201864d06ca0db4137837b0b01014e03480b8808b15fc2c28001066215c41f680af01460f843d2402f866207ac04783e9041a00ba021c0070082008c01080010662014c04d89d5061a0c141648043006a057c09281eb09d602bc03980448087010c0bc87250e6e187c08f827112f501860da8001006a00c40af800b0961010e321811f03fa25ea020c021000e148c02180410a6a01ec19d8347069214cc29482e100c101ee0108043008201ec182852f000e148c29a81e100fe059c0688107021208640cd81b7036a00141e685330a120fc417184ed085a024a03dc53502ce001c291832f01a20ec429687bf073e14cc27681a105ba10b4030833b020e04240da80050a1201ec04a407f82ce001c29180d1043a041c19d8347069214cc29482e100c214d41fb809a80c30684214839d079d010e0038523008214d40f0853100420344000833100a6275418683050a56010c2978297042e087c10e84b1020e110419d8061099613a41f883f307c205ec29381fd03d601d2030c0d106ee10141b281470a41014e19783b10135010e298852b052e001c29180410a6a0784010832f01a20004198809b07320ec41d683f3060a06dc277804307da0fa410689ab044600d428f815b023e1484090863280870c14198800113aa023c0578091008901060038523065e00041988309061e0c4c15782690a5e14b411d809d01360fdc04780af0ebe01140bc82b71071008600380d100020cc40108309061e0c4c15782690046148c28e852f013a034c0cf851f03ee023c05785270eca076407a8041008614c4067806109f5010e0fb8163024901060de80b280470cbc18783130476001c18482af0002014c2bc857f0046086c10f804307ea01040e883e7015a161c05080790a1e01fc040856f0afa0f1c1da829d110d028639286210e81010618480070afe0c3c2bc832f062608ec00080af0ae2028c02040438612001c2bf830f0af20cbc189823b0662000413482af011e02bc2b8875f0146010a029c309013a014c0f7808e80a702741848001015e014a04ec3f50137026c0bc89f681371c540bd874c80a70c3c189833100020c24134805280fb1c740bd875880a701140bc807d109e1e140e4858c808b1b4439b875105de07542c84023865e0c3c189823b000e0cc4000830904d20abc2bc857f004602bc2b880a300821d7c021c3d7056e1b42020c3f50f46)) (q (ReplayFast.packedGroup 6 0xc41ae812f02de05b4455420d8722201a0bbc11f04e203640158235046205ec0bb80b705b610e416041ef8d2e005c09b82bb105a078441c81ef12e60b4c412420380ce1c4a100c5ed01b107be14083d910721fc44b9812f06ba0b3417888b911aa122c21281ee83ff0dfc34941ef840200f20f2c82900ce1c3a0ebc2cd12ea275a0dfc05b0ce504de031813705d106ee0328662834f0e1440d413780d204da0cac22b037e0b544d08195134d06861668491055a22d44ac4137802e04dc1018281005e07f209bc1e500fe04da0b3c2710bb504de031870c814f0d7c15081a0814b0e3c1c48856805f04bc0178423007a029405388d6805f0d7422e8493005e118a054c35f052501ae1428137044500be0548260804f01ac1674017804e059c4d2801d002e1d82013c02f002f0a1c013801702cf059c060c839015f01943a040278512009c16e8167034e086c0dd816705ba009c05781a70182019430740c185fa047c03a82b1055e0b3416180c100b6048c3ca41bb82ce079a0d3c78105fa0abc161877a81830bf423b82af05861e32057c2dd004e07fc08382fd055e0b0c3b7402782ce02bc06083c910da09ec13681d7125204fc0d3873f05a204bc1e4827b10da09b40eb823d041a0a3c4af811f00ca1d0c0bd88ed01b209341258445089612242118899083e091401e89c5004e0c842e98324834f09b411682d90c7e0a3c08f883d0e2205a40bf88ee827f08743f740c185ba059c0608111034e1e6c03a81bb027e19f20ddc35700b61e8209fc7b702de24d2088c2dd0f09030616e8774815f059c09f83c910da0c0c00e827b03ae07bc0618315015e02b40dd80c10d7204bc4c5811083df07bc43681d7043b019438041ef90da075c41c413f85ee059c16e82f3043a07bc09f86290f3a047c10f816b0969087616e821d05e50bde0b382dd0ee604fc3b842f385ba059c3c0813f0ef90bb603687ea851f0d8c1148252841b0f2400e830306c608344f0828e85d7019c03686f882cf01b414482dd02cd012e095804a85d301a433242e780c61c4a171c0630c2d048e142892502450b8614281370b650b7e03480630cc90b7603480630e29079603581e485b320dc31f869305921fba168c0650cd9087e1ab811f043e0362167c06910450b2608f878e858b09fc4974217940a085c1ca87a8818f05ac0b780c685470d54151414d826209fc2058329029a117c1da8944836b0e440c781b48403080406442bf823e12d2120c2510481020e04189ae8003089414b800085771e1415cc0650da103f609d80fc856b24ac13042a384fe0ca4461845f12cd090612088f909160acc24a8941055d0a86112829f867208e214ec22500050a6e14f824284670a6c11987a685370e1c1c5878a85330e541c587a684670e543c3415b854608ca000c00102b50a5e00084d4832300040c84293800224da0d0c00103410a260008512850f00041b44279800222c213bc001134509ae000897084cf00044b7425b8002136212bc00111c5094e000890c848f0004472423b8002246a11cc001066508be16a89ae844713141a6422184fe0b3a01fc2c7007d087e46888ce843b0194365402182f6008210dc0650cbd08661388914840f081c3b640d381a605ca10bc39113bd0856138895c811b03cc48e4089811203b4046418781ae111422488cb091212bc26b84bf030d084e3bf80650d99083e0cc89f0836700040d941ab87fe06aa106c31304d101be18d806e80070004001402380da008a105c0650db1082613f88c6840f01943634205823e190a069c0d31239080e031870e83ff1db40fec0630df107e6459871c83ef1e2c0fac0630e39076e0ed81f514221dd20fac1c503861e920edc7f1109e07243c241ab878227f41e3405b8002016a045c1ab0115030e329811f0f7900fe19c83d50612136a018c35d025e00c449f879708a6076c22a81ff092e098418f80c3019210f4036803e83e7007417c826a835b0e5c0d641f180c61c420f7c267003a079c144824683d7000444a41e983c6079e3cd81e580c61d020f1c06700da01ac36441e180ce1c520eec11f089a138a0eac7df060e1f820a6c3550299068e0d188af124d074615988fa839b01d4321418d850a24940c641cb803a26920e3c95309b60b3417288b883830e4425b41bf8002236a0dec2bb049a08ca0dcc44b08c226f426f8124836f01d44fd41b5919a24fa0d9c229120106c64a6803a835f21440bf8716835b0e241c9885883530f4450683c5041e100a0d2c1990115068e07b80d6834308940d6419b866a0eba0b4c39902d1065e1aa88be820b0d6c08241918452200a067c01d019d06361ab8a0e81970e440654121872e04820c3c385077213241e5834107420edc1a1829904060b6c12284b706ce0c8c1ed83fc8307276c208879082fb19fc303811f0d110216005808482d3053c15c82bd102905860b487028297018c38d400782c2052c003862e82d31b8408f861e82cf019c36441638dc201943d94161829605f40bd8610812b093c04a415f80c6189a0aec339105d056e1a288da82b3081c104414f8e221c6415a870a829718c422c8646828f0ba41f24145849e26a2063c0f5018d04fe17e84768173093c05c8932827b252c11a41038112267c1e240e7827e065a04bc097010902ae27a8917123d016e11588da8023) (ReplayFast.packedGroup 6 0x96408680490161056608687b282970214086814b01f60aec17782c5051d052e005810d04ce07da0a3c391072a2042058c019018a02c4026414180fe05da09fc22b04a504ee0328750821b03e407dc267001503ae31e811f09c2110a073c0690f4502be128897301f6255a042c8f3105a23cc07f4057860a015c4194043842e07d41c6804280af0c141ca887e808f01a4103404382961e22005c00b008602bc41c4043801602bc0f0400d863221ca005c1ef107207bc40280471372003402381ef00ae0d740058065010a030c03480430575021647f80ed01aa232c0e08744808f07bc41c81ef043a02140f7800d11e6011a070c1dd04e21f6a04bc1dd02cd015e4798090808f1284023800b0ca603e402b8096810b07bc41c81ef001a23cc43784a1010a20144398317001612ec19488a9092a117c070888310c60aec13f8827041227bc4f6826d02d2194a070c32908be220c431827f041227b432980570bf50216070803706560212058c27b125a02c205ec205114902b648982a70552065a045c2b70e1d015e2db8019018a064c0738056810f0d743dc4043828603ac0a08042810b1d040bc80d9119612dc4f3888280bb1c0c1ab874a80930b7418987ec808f047c4fa400b8016079c0f1800b854a01744b681e311e6012402e800b12d9009e0bf889280170174176805d004e02140058046810b23cc02e87fd06660214033872f0e621c3439483fb038a051a042c33d00bb01740f381e300bb23cc02e80499372012202ec05d010a23cc005813f1042019c382870904421c1a042c08511e60124023405d80ba26e402e80870017050c4d6800a810f0174042c9b9008d017604288f310ea00640628049098e011c14e818700ba021c17282c5062a0cc40e2808a810f031400c88e7015a07b40ac405d8032061c062805d098e02f404389f1025602c4172808b020a0b1441d408b858a222a042c8f30116012600c80c5012e06640748085051a0122045c10d003223cc263829d00ce01b4198808b0e35017609d805c82b305640e9410d821a083c04b410d91e6019c036871b0e2e022e38e82210e1d021e4d68047818a022a005c14311fe043400c80c5008e0b5c0058086821b23fc0a18019021a05944644341872e0e4c42a433f872e0e4c3fa433d80ce1cca19dc11f12110cae1958804866f0d6c3f94333871e0e4c43843319076215438b87f31032211415b89d284cb223c4208387107902c605884dd0159022e16b808a812f03140cc89b1012d08d61158278809f0944027421185fe27020d2c2510175011616a89c701d20694108804483a308d4122826d04f60992081c2d5138e25f40d240fb859a0742001c22b0005011602280fa8113066404480e88143066416a8102801b0284006432f85fe136a196c2851375000e00d8002809f0274194404b809e012a057c06d00fe02ba195c0c304761ae2192c07f10710c8e033871c864305c40b78796861701943764183823e060a08ac11f02290c1e00983070616280218ec12f13290c661aa8882862f20e4070c391110d029605280e0862b22ac461812b13310c4e1ae835b10690c4603a805a861f0b9412f430d88221eea184c0650e11031e0638832860b0e341c8883486071f1c03286ea829b0534387409386a6071404942fd86b60ab217dc35d0ff10be6032866685ef1a741c883950d890b6e1ca838b0d85032e06582da816b071405a42f58d02019433041a7834e2072179c35d0fe10bae10a85fe85d30e441c586c085bb0d741ac87f485b70b6c1c3838510b50b6e42b838d10b10b66427838710950b4e3e280650dcd055e1c883950fcd014e0ab8052829f08b40a740a5872e0292167c4f7023e0732160c39113b5054617a8150855b077426042a5844e095a12ec8b704b9017602e8046854309e431d41f183de07c415d429385760a3e0318716830306042e185c108d9056e240815b09710a1e00c829c81eb03d42214169823200cc2fd414f829e05a415b883c8213244c41d40318062055413380c081a30424068423180ca1cd2060c1ef0181088e0f78838843f12e44e188aa83df01b40f041bf8972230c24482a5048906d6175813e830f1cd4032882882ab0b7415d414d8c7a261441841379306117c4f640e1824220fa013c0270575031e1c5887a806307bc00b81370576055401881b5029a01b40dd818706ba019433780c701c1061e2de85bf0d561ab4180897301ea136c16689cf0d66061c16a86b4829b00c40f78137057601b4032814d0cda25cc16a8676829b005c0aa803103de01b40328137057606d410f8391002e19ac1ae8337029a06fc35c421f8d0a1abc19b8687043e25cc02d838b059a22b4345421f8d0e1a34163895682ef019437e415583de005c09b82bb0062087c4ee81b502aa01b43508973059a05dc1c882d50d4d05de03686a106ba0ca403a845f00b625143524155836a087c00b8137057607bc01889dd02aa01b413586b882ab01b40bb8391044618140aa860a8447047c0b8816b081905de1ae806d00ca0ca403a817708be18144b9805b059a251430441b5836a07bc01880650cda258c334417786ba13041948421089a120c0bb41b580da07ba018c21f002e07bc07f81ef026e0f6401881ef06ba06d40328137057601844b9896305aa1cc210fc1ef02db019438140318502)))) (q (q (ReplayFast.packedGroup 6 0x8406c400d8102008c026806d001a028c1b2806500ea08dc1ca80fd052e1d1a006c04d004601b412c823d0522041c1408259001a01d412d823702de05ac0b88015024e16d420681990085008e083806d051208c200ac0c31009002600a86970012013400a815500460a0411185f5102e0bcc06480af109e264404c4023802a05540118061002a20b402783990046002400a804d02aa08a400e83610112205c0388839109e0e4c04a81b7047102261148277079221b413d8088809f008c00a8155009e018604e882c809f01340aa80150012008c030808b105a0d84041801d01ca01c4027408b905a01341e4886d04f609b447b881680c317c404e80248047002400a804d02aa008c2fa882d05fe0ac41668061048a090c14282511031018624388b502d2205a011c009002a013401185f500c2022c0508285019b0d0441d40a184a227b42448839064e056a045c81f07262052030c5f501420334142883b10320944194847f08be0a6a011c023001200540aa85f5009a08f403080d7102620a4128808b11f1035e11e8061140621b4044c84304da24a440b4023801200540aa804d011217d416c80d7004503960d6826481af0a1442440cd804617d2050c84f06a60cda044c089039617c40578812811308f403085f51072008c1c4884a804726cc194845f13da205a004c00902ba008a03cc203106d01c60a587f080c309ec1e482828013008c00480890012018400a802305ba023c026400980c2008c00a8155009a25cc1668281044a17d403c80a9048e0bc4421848704aa03dc08581a308360024038816080f325cc03c884b070a0266050884c80f30dd404c406182aa00540118061105a007417f836104e609a2030c06105b226cc12d84bb098222a422687f1040a1e440d780d880c3072c4164051823e18f2011c223002b01840118155009a00540408051139a0f0c35181a507220e5406b4051878602bc17c4015802a05740284061802a01440aa8023009a2774115801d134a01e419782ff04720abc15882b3059a1774030810d05f101861ca89d10d5101460408023802a05540268061004605b40ac835d011e01d4028805b00ca02843ad405180ca0d740288973059a25441c88171031a0332028c0a10eb60a8c3aa85eb0e4e0d640d24023802a01840aa804d00a20574011806501ca1cf41ca835b0bf2069442f40e58bca02bc3904023803a269417f809d05620b34032809300450336050875281270e54049874a804701943aa80a10eb6008a028c01500c20554026806500ea033402880cd045608e438486fb0bc20d441ca81a4819b0cbc37f40c984a2117c24181d7047d027603c819080a3072c3fb80af0bdd00560288015013a055402689dd01620e2c0dd806500ea032406640d781421b12066c35d071605ec25b84bd119611a406b80ed0cf20714082817302560392064c97300b60b344f1874a8163019433a4051809a014400a816d02ca0d741c5808e81330b344a840898142032a037c3950eb1014604e80fe80731ce4011c2851242230200ac081009a0054032806d00720a04011817b0e020d7439185e704a204dc12e826f00a2112c06b80ed01d21d12028c25108be10742418497047e06f44eb8261059a0c6c0378089093617442e98478807301b4032809d0e690056026809d02aa0264112807d00ca01b40118735002a0d74140817b0162059c01c844b1306036406b811f01da03a432b4039884e125c130861d00a2033401c40b182f602c422580c301b102c61ec8281084e125c13080390ca601442fd4039807600e409980c8813b055402680b100c20bfc0e5801d02da05941c580650e4a27043a8874f0bd20d6c1288983021a02720b4c2ff12ca275a0b3c5d90bfa03361ad80cc81630554058806082cb01943a6415986ba071a0a5c35b109d050e142813503621e42090c3850e3504361a881a482030d8411c40fd872e0e2c447812100022222066c0cd023e234a07dc339058e09d2058c2ff12a902161ad83950169020e4a78814810301b4168407d80da087200ac01508ad013602680811049013603f8081107202040f0404985862672021c397041900fe1ae809703ba0acc24c830f055d009e005822f0027002c03f810d104a04343f8800b045609e40138327021a004c042804311fe016c07680fb05761ecc01f82cf039a047c0dc841f092e205c138897704bd00fe14b803e8087002c013810d010a058c424822b04f2190c193804304fe038440b404382ba00fe42683851095009e08687f1001608ac13c810d002602141ae802711fe016c07687b308860732013c085001608ac13c810d02c600fc1ae8026807f0d74260844d02ba081442588a10e29009e32188490412205a009c10d002603ec0214013821a004c005807f1049004e0428259021a0124005822b02c6004c47f80ed04f21fc422186428027058c009808504b20434024800b045603ec15d827909820ca42088483092e01f4013804d09ca211c40f82190c95009e01f802680fb1fd427287f2804f0aec013885506761912013c2bb09ca192c42c8893004e01f2026c8450c8a086440c4013821a002c03f8825010a096408680490016052c0a189b511fe03b40ac80b10576213c17780fd0026230c13d8083009903f63f881c9040a13da058c14b136a050c08080fd010a) (q (ReplayFast.packedGroup 6 0xbda024c0310c96185c1c686490422057a01ec163008a001c001801a807700c411782168037021c04a87150076047c00d844b088e120c24b88a900ba105c348403b8c7a17fc0978097040a0c32014c36b0726211a00dc11f006227e406c8175003609c403380770279006e02b819b1055001e0b18045007600a40d98006802b17fc1028934800f006c00a811f039a001a00ac4b7119624d400a4007896e232c19484830c8e185c0038987028a0af44d4807b01da0d3c320401b8006006c00782bf021100ee014816300620394065803b0e3a0e1c38c4029905a01140b18029007a061411680490596053c0f48247013615ea024c0450052058c01e822b04d60aec0178279001100f625b88cb029a012c25c8899097622a4194842708be04bc49a8281009204e4231893f01be049408e811b007a0c7c126824b03f606742dd85b908f5012e25b88cb0652107c3218067005500be140802e805302740b1401b803612ec4548329083e0a2c3ef826d114e01cc08f80290096044a039c4d10ca9015615882af059a0acc0e8402b896e232c25d88a90652107c08f8443118e09c4014802b022a252406c80ef04fa015404f81df132e02da033c11f04e200ac03980d8808b205c412804501321c52022c08d008a20b438a8067011e20e2022c08d0106058c055808702c6036c04e8045065e03ec26d836105260814093826302920b82055c1630062022c04681630062027416381c7060a2684419409d80620b62046c697010702740468082810f021c41c408d850e07a2043c031010d013e07984b9011a1144244804e814b12e448e8489113203b40718a1302560924462409d813a08bc11580a5034e206c260844d05421ebc4c2870a814b08bc11581630062032c052828704f20aec171811f01ea00e4220826d0652228c20f81c903f102960b1823b0062032c260844d014a047c4a48200814b175c00387d8809f062402740a3866a0402050c03102c502760ae88168133018c1448784812f0a042478499056a0bc201dc063042208ca016c35d0976125445484b91132108c244812f126a24fc231804912a20a044b4813901be062c0e1831b007600f414a8153005902561338110812709ec44f4043870e010a045c0871071022632583930c7d021e1c9832281030b540d44071872a0c22037c64b0bfe0c74313406185aa06aa02ec27112b612b2011c07100d2008a02dc2470425014e35e81c50d29013e09580aa809b0b6c34f4027804e0002009c0130001002e005800080930a04461404584560a7a021c359011d00fe1c2808e800300040b1400d810e1eb2000c00d00021a5a004c2df0cf500060048049001a0004021804501f2285402683950d1e1adc01f860c809b272c02682150c0d013635b868505fa180a022c9cb0d521a0c1ca80f9142a0112021c009001a010c1ca86be808b02d430040098012003434b400980920c440248009008a0034000804901f21a8c4ab82b3039628544ec804d0d12025c303404d93b21ac434286b50c0607741604049801a07fc006808080730b9c3c1400d8002002402680c1001a205c3f88049007220b414080e10c86285408840498fe2001406d81b30c860814024884906c2013c038884f03ba123c24280b9108604fc16c82fc809f072c08840498f22050c094845d08b6093c26288cb065a036406a819f00a500360608009009a00341ca806900ca01d40b58171057628540278a1500b601244b987d7059a063432c404f901e1f5c32e404980b60114503400d818201340008043001a01a4032807505762854024805b1122013c140870301c2187a027c8010ca20bf443c404989420122006c00d0ff2013c03480750576016c50a886b016a1932027c7f910ce01a415d8a1503061932024c74b0e6e082430f404380ea06440d980650e060174156861e801b0bec42f4001801a000434b4021823e003e49d863e80030084007800d009e010c1938001052e131c024825b033202f2027c021001e0034026804f0087057402182d8809f0a2441c80ad1059012619f87ee80430aec007800d0042018c0ae871902060482000c0e500020292007c00f001a0134024804f0072023c416404f84b600e4027801185020042027c4bb115203ac3f640498512003e010800f05760034026803900c6023c387403985e620b2007c00d004206cc0248071009e003c01c876c809f003403881fd040a00e60ed88a2804300340f84011837e20e2006c00d002200840ae803880870b0c4ab4039845e0ba2010c011001a00840218a1504b21abc01c404380220034112815d0042285414484570c061acc342817b023e033c474403982ba05f425b88cb002900860088069043500564e780d8802300340268011002a00841c5815d00ca01d402d806e8043096403a805b112208da00ac04d0022003400a8391071601a415d815d00ca01bc4b982d50ead00564058075046d0046010800d0012004400a8069057628540ae803907220e2c1ca80c7032a21f201cc06500ea016c44886ff0e7605ec474811f0ca10056144803900920054034829880730ce40c84015809201a400a844d0982008e3ba835b0f490086026800d00420e2c011828902ba21da011c04d001a00840ae838b01cd008607c828900ca008437f80930e7900864b982cd00721bfa00ac1b3001e) (ReplayFast.packedGroup 5 0x19401e803f015e1b9a01fc1cb06060a1c01f403b8076058a01ec1050275005608f8014805b01fc14e871e8047008c24484a9131e0bfc13d826d048a0aac016400982ba002417a803d0086005a01ac033034200d2003c38d000d00e601c8002808b082c3d5404180ca184a01ec0a902ba002417a803f007a019403087ce807f057417a8009007a1bd416a89c10dca029c172838b058a1bc201dc0f3006d0036140803a80070034001403d801a00fa01dc00d048100e6006821e806f00340684033801a25a2017c00d118d00b600688a680570034260401f801a12ea00ac00d0225002e006811680131f3403286f2800b091c002822b0016250c0044005801a007c002801501f1007e115800303690016015801f000a003400180a1045600b4190803c805b0034001822b044e08a404880b300ca01b4016866c805708ac0da4029801a2462012c00d0651008e00684b88037006c026402181621a6a00dc00101420bd200bc7d100ca1bda006c01b0042005c018800c8043224414480228037009c3e1801b06ba0c0a00dc7c306b601044a187e50fba072c3b44015818a0c1c05f400f801e01f400a808f00ca011c1438662802b0044038400f801e0046018820a801f0d64184400786b6001c260818f038a104423580d31215002618587c8800f0d6c001c1e1064a20940228163000e0e640048003002200540d9800f023e24d40ff40158732004411482790732004400782bf03aa0422008c01503ca00440ff4015802a07a400d811900420164019826d03ca024c4bf4021809e009200dc4b7119612ec454894901aa044c06e80a50049005601084b7119612ec4548329083e035406c8113114603c4077812d03b2079400780670301000e02281630012001c00d8003036608ac25d88a9006202ec127801500de047c15f8115126a1a640518052802b007417f805f002a08141b082bf126a1a62001c003003708ac0228163001212ec4548031003600a434b808f106a0c7402d4029805224d4047805080530bac348401b845601140b1800904f200dc13382bb00c6081425d88a90062228c48481cf005620d2004c1630062022c00d81b3005200e415d8063001200bc38740398456091c00d4029846a006e00381630062011400d80390112047c01d803d0592105c22e80290452028c19a806b019900f64f586ba8077006c0f480310112047c263803b0226113c03c845b1196134c0cd403b826203341b0828b03e500e60038163008a00f4025801b009208a40188009059200ec01c806301460204504404b82c60114003801b007a012408f8031003a0bfc02f82b106c20b344e088530246))) (q (q (ReplayFast.packedGroup 3 0x13d4331400d8012009c505400980ca01d4013800b002a099c17a813500120bfc0f589c102ae1bc41b0898f04e6008c37340098016009c00a826705ea04d4181801705ea019437885df001a00243734017804e005403286d704ce0bd4181801b0042021400b803f05a500861408271006a25fa00dc005002a009c0204015801608ac0a88257025e058c00d8021006e00ac0bd80dd089a11ac06c810f02e5002e00a806502c600c40058709072a00a40c7822f0e0d002e01c817102de227400540158076009c03286d70dc601942ef8065000a184c08f801508b622a446580d902d6007a01dc03b004e0194371803b004e) (ReplayFast.packedGroup 2 0x2c00086690dd204bc01e400b80fe270417f872905ca006411a861907de00b2004c141000b00240228009001a019400286fb0512003c37f4005801200340088005003a0bfc4e08147004a117c2418054800b003401b80f300120044005812b00ca178438486ff000a0e5430a801f04e200bc24a803304f6)) (q (ReplayFast.packedGroup 1 0x8bc009400580021fc2001c003000301a415c806500fe001400486dd0002004c39886e90062001c399400180fe001403286dd001227041808733038a) (ReplayFast.packedGroup 0 0x182001400180010f96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14418 : (runProg 6 (evenMask 217) (s14418,get4 s14418 0) p14418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h82 h85 h89 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14418 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1578 32),(R (R Z3260 u111 111) u128 128),Z6891⟩,⟨⟨(R u75 Z545 75),Z7822,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1990,Z3633,(R Z7096 u89 89)⟩,⟨Z1024,Z2340,Z3998,(R (R Z7231 u74 74) u85 85)⟩,⟨Z1330,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4454,(R Z7437 u89 89)⟩⟩,⟨⟨⟨Z261,(R Z7697 u89 89),Z261,Z261⟩,(R u96 Z1652 96),Z3380,(R Z6914 u74 74)⟩,⟨(R u9 Z625 9),(R u9 Z2090 9),Z3715,Z7130⟩,⟨(R Z1119 u54 54),(R u48 Z2408 48),Z4134,(R Z7249 u74 74)⟩,⟨(R u32 Z1426 32),(R Z2968 u50 50),Z4614,(R (R Z7479 u54 54) u118 118)⟩⟩,⟨⟨⟨Z334,(R Z7717 u89 89),Z334,Z334⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3467,(R Z6986 u89 89)⟩,⟨Z724,(R Z2159 u46 46),Z3774,Z7170⟩,⟨Z1192,(R (R Z2650 u50 50) u51 51),Z4218,(R (R (R Z7273 u54 54) u74 74) u118 118)⟩,⟨Z1481,(R (R Z3046 u115 115) u121 121),(R (R Z6189 u74 74) u89 89),(R (R (R Z7560 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z7747,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z1897 u5 5) u33 33),Z3524,(R Z7040 u74 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2259 48),Z3866,(R (R (R (R Z7210 u54 54) u74 74) u82 82) u118 118)⟩,⟨(R u96 Z1241 96),(R u113 Z2719 113),Z4350,(R (R (R Z7406 u54 54) u82 82) u118 118)⟩,⟨(R u32 Z1532 32),Z3115,(R (R Z6752 u74 74) u85 85),Z7617⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7672 u85 85),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1600 96),(R u48 (R u32 Z3283 32) 48),Z6897⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z7827,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,Z2015,Z3644,(R (R (R Z7113 u54 54) u85 85) u118 118)⟩,⟨(R Z1038 u82 82),(R u112 (R u110 Z2377 110) 112),Z4050,(R (R Z7237 u74 74) u85 85)⟩,⟨Z1360,(R u49 Z2901 49),Z4518,(R Z7442 u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7705 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u113 (R u65 Z1704 65) 113),Z3395,Z6939⟩,⟨(R u9 Z637 9),(R u9 Z2102 9),Z3756,Z7136⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4150,(R Z7257 u74 74)⟩,⟨(R u96 Z1444 96),Z2988,Z4674,Z7488⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z7723 u54 54) u89 89) u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1818,Z3493,(R Z6990 u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u110 Z2179 110),Z3823,(R (R Z7191 u74 74) u89 89)⟩,⟨(R Z1197 u85 85),Z2673,Z4262,(R (R (R Z7278 u54 54) u74 74) u118 118)⟩,⟨Z1486,Z3052,(R Z6307 u89 89),(R Z7581 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7760 u54 54) u118 118),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1922,Z3559,(R Z7044 u74 74)⟩,⟨(R (R Z986 u67 67) u115 115),Z2312,Z3874,(R Z7218 u74 74)⟩,⟨(R u9 Z1257 9),(R Z2810 u51 51),Z4370,(R (R Z7418 u54 54) u118 118)⟩,⟨(R u96 Z1546 96),(R Z3152 u121 121),(R (R (R Z6759 u54 54) u74 74) u118 118),(R (R Z7633 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7687 u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1606 96),Z3328,(R (R Z6903 u74 74) u82 82)⟩,⟨⟨(R Z588 u11 11),Z7832,(R Z588 u11 11),(R Z588 u11 11)⟩,(R Z2029 u111 111),Z3661,(R Z7120 u89 89)⟩,⟨(R (R Z1063 u5 5) u17 17),(R u112 (R u110 Z2387 110) 112),Z4078,(R (R Z7241 u74 74) u89 89)⟩,⟨Z1378,(R u49 Z2908 49),Z4534,Z7446⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7709 u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3452,(R Z6956 u82 82)⟩,⟨(R Z670 u73 73),(R (R Z2135 u73 73) u121 121),Z3762,Z7148⟩,⟨Z1161,(R u113 Z2517 113),Z4174,(R Z7263 u74 74)⟩,⟨(R u96 Z1451 96),(R Z2997 u121 121),Z4730,(R (R Z7515 u82 82) u89 89)⟩⟩,⟨⟨⟨Z354,(R Z7727 u89 89),Z354,Z354⟩,Z1822,Z3500,(R (R Z7011 u54 54) u118 118)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2212 u11 11),Z3832,(R (R (R Z7197 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1210 32),Z2681,Z4294,(R (R (R Z7286 u54 54) u74 74) u118 118)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3080,Z6645,(R Z7587 u89 89)⟩⟩,⟨⟨⟨(R u9 Z462 9),Z7796,(R u9 Z462 9),(R u9 Z462 9)⟩,Z1931,Z3613,(R (R (R Z7048 u54 54) u74 74) u118 118)⟩,⟨Z991,(R Z2318 u46 46),Z3878,(R Z7223 u74 74)⟩,⟨(R u9 Z1273 9),Z2823,Z4426,(R Z7425 u85 85)⟩,⟨(R u96 Z1556 96),(R (R Z3182 u46 46) u54 54),(R Z6831 u89 89),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),(R Z7693 u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1644 96),Z3339,(R Z6908 u74 74)⟩,⟨Z618,(R u48 Z2047 48),Z3670,(R Z7124 u89 89)⟩,⟨Z1095,(R u110 Z2399 110),Z4102,(R (R Z7245 u74 74) u89 89)⟩,⟨(R u75 Z1406 75),Z2946,Z4594,(R (R Z7463 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z7713 u54 54) u89 89) u118 118),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R Z1762 u66 66),Z3458,(R Z6981 u85 85)⟩,⟨(R Z695 u46 46),Z2146,Z3767,(R (R Z7153 u54 54) u118 118)⟩,⟨Z1172,(R u113 Z2556 113),Z4194,(R Z7268 u74 74)⟩,⟨(R u96 Z1458 96),(R Z3023 u51 51),(R Z6057 u89 89),(R (R (R Z7541 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨Z380,(R Z7731 u89 89),Z380,Z380⟩,Z1871,Z3515,(R (R Z7027 u54 54) u118 118)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2243 48),Z3854,(R (R (R Z7203 u74 74) u82 82) u85 85)⟩,⟨(R u96 Z1229 96),(R u49 Z2698 49),Z4326,(R Z7291 u74 74)⟩,⟨(R u32 Z1520 32),Z3105,Z6724,Z7605⟩⟩,⟨⟨⟨Z472,(R (R Z7811 u54 54) u118 118),Z472,Z472⟩,(R u110 Z1968 110),Z3618,(R Z7052 u74 74)⟩,⟨Z1014,(R u110 Z2330 110),Z3974,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨Z1315,(R Z2862 u54 54),Z4442,(R Z7433 u85 85)⟩,⟨Z1572,(R (R Z3206 u118 118) u128 128),(R (R Z6858 u54 54) u118 118),(R (R (R Z7647 u54 54) u85 85) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R Z7666 u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R u32 Z1579 32),(R (R Z3261 u111 111) u128 128),Z6893⟩,⟨⟨(R u75 Z557 75),(R (R Z7823 u54 54) u118 118),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1993,Z3639,(R Z7108 u85 85)⟩,⟨Z1025,Z2341,Z4006,(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z2892 u104 104) u118 118) u128 128),Z4458,(R Z7438 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7698 u89 89),Z262,Z262⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3384,(R Z6916 u74 74)⟩,⟨Z628,(R u9 Z2093 9),Z3716,(R (R Z7132 u54 54) u118 118)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2409 48),Z4138,(R Z7250 u74 74)⟩,⟨(R u32 Z1430 32),(R Z2970 u50 50),Z4618,(R (R Z7480 u54 54) u118 118)⟩⟩,⟨⟨⟨Z335,(R (R (R Z7718 u54 54) u89 89) u118 118),Z335,Z335⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3488,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨(R Z747 u11 11),(R u110 Z2167 110),Z3794,Z7171⟩,⟨Z1193,(R (R Z2652 u50 50) u51 51),Z4234,(R Z7275 u74 74)⟩,⟨Z1483,(R (R Z3047 u115 115) u121 121),(R (R Z6191 u74 74) u89 89),(R (R (R Z7573 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7749 u54 54) u118 118),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1911,Z3525,(R (R Z7041 u74 74) u85 85)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2261 48),Z3868,(R (R Z7215 u74 74) u85 85)⟩,⟨(R u96 Z1242 96),(R u113 Z2724 113),Z4354,(R Z7410 u82 82)⟩,⟨(R u32 Z1533 32),Z3121,(R (R Z6753 u74 74) u89 89),(R (R Z7624 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R Z7678 u54 54) u85 85) u118 118),Z184,Z184⟩,(R u96 Z1601 96),(R u48 (R u32 Z3284 32) 48),Z6899⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7829,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z2019,Z3645,(R Z7114 u85 85)⟩,⟨(R Z1039 u82 82),(R u112 (R u110 Z2378 110) 112),Z4058,(R (R Z7238 u74 74) u89 89)⟩,⟨Z1371,(R u49 Z2902 49),Z4522,(R Z7443 u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7706 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u113 (R u65 Z1705 65) 113),Z3433,(R (R Z6941 u54 54) u118 118)⟩,⟨(R Z665 u73 73),(R Z2130 u121 121),Z3758,Z7145⟩,⟨Z1148,(R u113 Z2507 113),Z4154,(R Z7258 u74 74)⟩,⟨(R u96 Z1445 96),(R Z2993 u121 121),Z4686,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R (R Z7724 u54 54) u89 89) u118 118),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1819,Z3495,(R Z6991 u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2186 u74 74) u108 108),Z3827,(R Z7193 u74 74)⟩,⟨(R Z1198 u85 85),Z2674,Z4270,(R (R (R Z7283 u54 54) u74 74) u118 118)⟩,⟨Z1489,Z3054,Z6345,(R (R (R Z7583 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7762 u54 54) u118 118),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1923,Z3561,(R Z7045 u74 74)⟩,⟨(R (R Z988 u67 67) u115 115),Z2313,Z3875,(R Z7219 u74 74)⟩,⟨(R u9 Z1264 9),(R Z2813 u51 51),Z4378,Z7422⟩,⟨(R u96 Z1547 96),(R Z3153 u121 121),(R Z6760 u74 74),(R (R Z7634 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R Z7689 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1608 96),Z3333,(R Z6904 u74 74)⟩,⟨⟨(R Z590 u11 11),(R (R Z7845 u54 54) u118 118),(R Z590 u11 11),(R Z590 u11 11)⟩,(R u48 Z2032 48),Z3663,(R Z7121 u89 89)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 (R u110 Z2388 110) 112),Z4080,(R (R Z7242 u74 74) u89 89)⟩,⟨(R u75 Z1394 75),(R u49 Z2910 49),Z4538,(R (R Z7448 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7710 u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3454,(R (R Z6966 u54 54) u118 118)⟩,⟨Z676,Z2136,Z3763,Z7149⟩,⟨Z1162,(R (R (R u113 Z2521 113) u115 115) u121 121),Z4178,(R Z7264 u74 74)⟩,⟨(R u96 Z1452 96),Z2999,Z5423,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118)⟩⟩,⟨⟨⟨Z374,(R Z7728 u89 89),Z374,Z374⟩,Z1824,Z3501,(R (R Z7017 u54 54) u118 118)⟩,⟨Z894,(R u75 Z2230 75),Z3842,(R Z7199 u74 74)⟩,⟨(R u32 Z1212 32),(R u49 Z2692 49),Z4306,(R Z7288 u74 74)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z3101 u108 108) u128 128),Z6647,Z7590⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z7798 u54 54) u118 118),(R u9 Z465 9),(R u9 Z465 9)⟩,(R u110 Z1955 110),Z3615,(R Z7049 u74 74)⟩,⟨Z992,(R u110 Z2327 110),Z3879,(R Z7224 u74 74)⟩,⟨(R Z1276 u17 17),Z2833,Z4430,(R Z7427 u85 85)⟩,⟨(R u96 Z1557 96),(R (R Z3184 u46 46) u54 54),(R Z6832 u89 89),(R (R Z7639 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),(R Z7694 u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1645 96),Z3351,(R Z6909 u74 74)⟩,⟨Z621,(R u48 Z2050 48),Z3680,(R Z7125 u89 89)⟩,⟨Z1096,(R u48 Z2402 48),Z4114,(R (R Z7246 u74 74) u89 89)⟩,⟨Z1413,Z2958,Z4602,(R (R Z7469 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7714 u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R Z1763 u66 66),Z3460,(R Z6982 u89 89)⟩,⟨(R Z697 u46 46),Z2150,Z3769,Z7157⟩,⟨Z1180,Z2628,Z4202,(R Z7269 u74 74)⟩,⟨Z1466,Z3031,(R Z6059 u89 89),(R Z7545 u82 82)⟩⟩,⟨⟨⟨Z382,(R Z7732 u89 89),Z382,Z382⟩,Z1873,Z3517,(R (R Z7028 u54 54) u118 118)⟩,⟨Z936,(R u48 Z2253 48),Z3859,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩,⟨(R u96 Z1232 96),(R u49 Z2699 49),Z4334,(R Z7292 u74 74)⟩,⟨(R u32 Z1521 32),Z3107,(R Z6731 u74 74),Z7611⟩⟩,⟨⟨⟨Z475,Z7815,Z475,Z475⟩,Z1977,Z3619,(R Z7071 u89 89)⟩,⟨Z1021,(R u110 Z2331 110),Z3978,(R (R Z7228 u74 74) u85 85)⟩,⟨Z1316,(R Z2864 u54 54),Z4444,(R Z7434 u89 89)⟩,⟨(R u32 Z1573 32),Z3222,(R (R Z6864 u54 54) u118 118),(R Z7651 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R (R (R Z7668 u54 54) u85 85) u118 118),Z141,Z141⟩,(R u32 Z1582 32),(R u48 (R u32 Z3274 32) 48),Z6894⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z7824 u54 54) u118 118),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z1996,Z3641,(R Z7110 u85 85)⟩,⟨(R Z1036 u82 82),(R u112 (R u110 Z2375 110) 112),Z4014,(R (R Z7234 u74 74) u85 85)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u49 Z2895 49),Z4462,(R (R (R Z7439 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7700 u54 54) u89 89) u118 118),Z267,Z267⟩,(R u113 (R u65 Z1695 65) 113),Z3385,(R Z6932 u82 82)⟩,⟨(R u9 Z630 9),(R u9 Z2096 9),Z3719,Z7133⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u48 (R Z2471 u46 46) 48),Z4142,(R (R (R Z7252 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1432 32),Z2985,Z4654,(R (R Z7482 u54 54) u118 118)⟩⟩,⟨⟨⟨Z336,(R Z7719 u89 89),Z336,Z336⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3489,(R Z6988 u89 89)⟩,⟨(R u75 Z761 75),(R u110 Z2168 110),Z3820,Z7172⟩,⟨(R Z1195 u85 85),Z2669,Z4246,(R Z7276 u74 74)⟩,⟨Z1484,(R (R Z3049 u115 115) u121 121),(R (R (R Z6213 u54 54) u74 74) u118 118),(R Z7578 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z7753,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1919,Z3531,(R (R Z7042 u74 74) u89 89)⟩,⟨(R Z984 u115 115),Z2295,Z3869,(R (R Z7216 u74 74) u89 89)⟩,⟨(R u96 Z1244 96),Z2787,Z4362,Z7415⟩,⟨(R u32 Z1534 32),Z3131,(R Z6756 u74 74),(R (R Z7626 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R (R Z7679 u54 54) u85 85) u118 118),Z186,Z186⟩,(R u96 Z1602 96),Z3322,Z6900⟩,⟨⟨Z565,Z7830,Z565,Z565⟩,(R (R Z2024 u104 104) u111 111),Z3649,(R Z7115 u85 85)⟩,⟨(R Z1041 u82 82),(R u112 (R u110 Z2385 110) 112),Z4062,(R (R Z7239 u74 74) u89 89)⟩,⟨Z1373,(R u49 Z2904 49),Z4526,Z7444⟩⟩,⟨⟨⟨Z277,(R (R (R Z7707 u54 54) u89 89) u118 118),Z277,Z277⟩,Z1712,Z3434,Z6945⟩,⟨(R Z666 u73 73),(R (R Z2133 u73 73) u121 121),Z3759,Z7146⟩,⟨Z1159,(R u113 Z2509 113),Z4162,(R (R (R Z7260 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1446 96),(R Z2994 u121 121),Z4702,(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R (R Z7725 u54 54) u89 89) u118 118),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1820,Z3496,(R (R Z6996 u54 54) u118 118)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2189,Z3829,(R Z7194 u74 74)⟩,⟨(R Z1200 u85 85),(R Z2677 u115 115),Z4278,(R (R (R Z7284 u54 54) u74 74) u118 118)⟩,⟨Z1502,Z3075,Z6347,(R Z7585 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z7775,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,Z1924,Z3564,(R Z7046 u74 74)⟩,⟨Z989,Z2314,Z3876,(R Z7220 u74 74)⟩,⟨(R u9 Z1266 9),Z2821,Z4386,(R (R Z7423 u85 85) u89 89)⟩,⟨(R u96 Z1548 96),(R Z3156 u121 121),(R Z6761 u74 74),(R (R Z7635 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),(R Z7690 u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1642 32),Z3335,(R (R Z6905 u74 74) u85 85)⟩,⟨⟨Z591,Z7851,Z591,Z591⟩,(R u48 Z2041 48),Z3665,(R Z7122 u89 89)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 (R u110 Z2389 110) 112),Z4086,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118)⟩,⟨(R u75 Z1396 75),(R u49 Z2911 49),Z4546,Z7449⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7711 u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3455,(R (R Z6971 u85 85) u89 89)⟩,⟨Z692,Z2144,Z3764,Z7150⟩,⟨Z1164,(R u113 Z2550 113),Z4182,(R Z7265 u74 74)⟩,⟨(R u96 Z1456 96),Z3018,Z5446,(R (R (R Z7526 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨Z378,(R Z7729 u89 89),Z378,Z378⟩,Z1828,Z3505,Z7019⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u75 Z2231 75),Z3847,(R Z7201 u74 74)⟩,⟨(R u32 Z1216 32),(R u49 Z2693 49),Z4314,(R Z7289 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z3103 u108 108) u128 128),Z6716,(R (R Z7592 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u9 Z466 9),(R (R Z7808 u54 54) u118 118),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1957,Z3616,(R Z7050 u74 74)⟩,⟨Z993,(R u110 Z2328 110),Z3881,(R Z7225 u74 74)⟩,⟨Z1307,Z2840,Z4434,(R (R (R Z7429 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1558 96),(R u110 Z3190 110),(R (R (R Z6834 u54 54) u89 89) u118 118),(R (R Z7642 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),(R Z7695 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1648 96),Z3357,(R Z6910 u74 74)⟩,⟨Z622,Z2084,Z3688,(R Z7126 u89 89)⟩,⟨Z1100,(R u48 Z2403 48),Z4126,(R (R Z7247 u74 74) u89 89)⟩,⟨(R u32 Z1418 32),Z2959,Z4606,Z7470⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7715 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1765,Z3462,(R Z6984 u89 89)⟩,⟨Z705,Z2156,Z3771,Z7162⟩,⟨Z1184,Z2646,Z4210,(R Z7271 u74 74)⟩,⟨Z1477,Z3032,Z6137,(R (R (R Z7547 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨Z385,Z7741,Z385,Z385⟩,(R (R Z1894 u5 5) u33 33),Z3519,(R (R Z7030 u54 54) u118 118)⟩,⟨Z941,(R u48 Z2254 48),Z3860,(R (R Z7206 u74 74) u82 82)⟩,⟨(R u96 Z1235 96),(R u49 Z2700 49),Z4338,(R Z7403 u82 82)⟩,⟨(R u32 Z1522 32),Z3108,(R (R Z6743 u54 54) u118 118),(R (R Z7613 u54 54) u118 118)⟩⟩,⟨⟨⟨Z478,Z7816,Z478,Z478⟩,Z1978,Z3620,(R (R Z7077 u54 54) u118 118)⟩,⟨Z1022,Z2338,Z3986,(R (R Z7229 u74 74) u85 85)⟩,⟨Z1317,Z2865,Z4446,(R Z7435 u89 89)⟩,⟨(R u32 Z1574 32),Z3235,Z6868,(R Z7652 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z7671 u85 85),Z158,Z158⟩,(R u96 Z1599 96),(R u48 (R u32 Z3280 32) 48),(R (R Z6896 u54 54) u118 118)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z7825 u54 54) u118 118),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z2001,Z3642,(R Z7111 u85 85)⟩,⟨(R Z1037 u82 82),(R u112 (R u110 Z2376 110) 112),Z4022,(R (R Z7236 u74 74) u85 85)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R u49 Z2898 49),Z4466,(R Z7441 u89 89)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z7701 u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u113 (R u65 Z1701 65) 113),Z3388,(R Z6935 u89 89)⟩,⟨(R u9 Z631 9),(R u9 Z2099 9),Z3741,Z7135⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u49 Z2499 49),Z4146,(R Z7253 u74 74)⟩,⟨(R u96 Z1440 96),Z2986,Z4666,Z7487⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z7722 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1817 u67 67) u115 115),Z3491,(R Z6989 u89 89)⟩,⟨(R (R Z774 u80 80) u111 111),Z2170,Z3821,(R (R Z7190 u74 74) u85 85)⟩,⟨(R Z1196 u85 85),Z2672,Z4254,(R Z7277 u74 74)⟩,⟨Z1485,(R (R Z3051 u115 115) u121 121),(R (R (R Z6215 u54 54) u74 74) u118 118),(R Z7580 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7759 u54 54) u118 118),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1920,Z3536,(R Z7043 u74 74)⟩,⟨(R (R Z985 u67 67) u115 115),Z2307,Z3873,(R Z7217 u74 74)⟩,⟨(R u96 Z1245 96),Z2790,Z4366,Z7416⟩,⟨(R u32 Z1535 32),Z3135,(R Z6757 u74 74),Z7632⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7681 u54 54) u85 85) u118 118),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1605 96),Z3326,(R Z6902 u74 74)⟩,⟨⟨(R Z587 u11 11),Z7831,(R Z587 u11 11),(R Z587 u11 11)⟩,(R (R Z2028 u104 104) u111 111),Z3651,(R Z7117 u85 85)⟩,⟨Z1044,(R u112 (R u110 Z2386 110) 112),Z4070,(R (R Z7240 u74 74) u89 89)⟩,⟨Z1375,(R u49 Z2907 49),Z4530,Z7445⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7708 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1723,Z3451,(R (R Z6948 u82 82) u89 89)⟩,⟨(R Z669 u73 73),(R (R Z2134 u73 73) u121 121),Z3760,(R (R Z7147 u54 54) u118 118)⟩,⟨Z1160,(R u113 Z2510 113),Z4170,(R Z7261 u74 74)⟩,⟨(R u96 Z1450 96),(R Z2996 u121 121),Z4706,(R (R Z7512 u82 82) u89 89)⟩⟩,⟨⟨⟨Z353,(R (R (R Z7726 u54 54) u89 89) u118 118),Z353,Z353⟩,Z1821,Z3498,Z7009⟩,⟨(R u48 (R u32 Z797 32) 48),Z2203,Z3830,(R Z7195 u74 74)⟩,⟨(R u32 Z1203 32),(R Z2678 u115 115),Z4286,(R (R (R Z7285 u54 54) u74 74) u118 118)⟩,⟨Z1508,Z3078,(R Z6529 u89 89),(R Z7586 u89 89)⟩⟩,⟨⟨⟨(R u9 Z460 9),(R (R Z7777 u54 54) u118 118),(R u9 Z460 9),(R u9 Z460 9)⟩,Z1925,Z3591,(R Z7047 u74 74)⟩,⟨Z990,Z2315,Z3877,(R (R (R Z7222 u54 54) u74 74) u118 118)⟩,⟨(R u9 Z1270 9),Z2822,Z4422,(R Z7424 u85 85)⟩,⟨(R u96 Z1549 96),(R Z3181 u46 46),(R Z6821 u85 85),(R (R Z7636 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1643 96),Z3337,(R (R Z6906 u74 74) u89 89)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z7852,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R u48 Z2044 48),Z3668,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 (R u110 Z2390 110) 112),Z4094,(R (R Z7244 u74 74) u89 89)⟩,⟨(R u75 Z1403 75),(R u49 Z2913 49),Z4550,Z7452⟩⟩,⟨⟨⟨Z300,(R Z7712 u89 89),Z300,Z300⟩,(R Z1761 u66 66),Z3456,(R (R (R Z6977 u54 54) u85 85) u118 118)⟩,⟨(R Z694 u46 46),Z2145,Z3765,Z7151⟩,⟨Z1167,(R u113 Z2551 113),Z4186,(R (R (R Z7267 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1457 96),(R Z3020 u51 51),Z5455,(R Z7539 u82 82)⟩⟩,⟨⟨⟨Z379,(R Z7730 u89 89),Z379,Z379⟩,Z1860,Z3506,Z7020⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z2236 u108 108) u111 111),Z3852,(R (R Z7202 u74 74) u82 82)⟩,⟨(R u32 Z1221 32),(R u49 Z2694 49),Z4318,(R Z7290 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z3104 u108 108) u128 128),(R Z6720 u89 89),Z7594⟩⟩,⟨⟨⟨(R u9 Z469 9),(R (R Z7809 u54 54) u118 118),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u110 Z1959 110),Z3617,(R Z7051 u74 74)⟩,⟨Z1005,(R u110 Z2329 110),Z3885,(R Z7226 u74 74)⟩,⟨Z1312,(R Z2861 u54 54),Z4438,(R Z7431 u85 85)⟩,⟨(R u96 Z1560 96),(R u110 Z3203 110),(R Z6836 u89 89),(R Z7644 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z7696 u89 89),Z247,Z247⟩,(R u96 Z1649 96),Z3378,(R (R (R Z6912 u54 54) u74 74) u118 118)⟩,⟨(R u9 Z624 9),(R u9 Z2087 9),Z3708,(R Z7127 u89 89)⟩,⟨Z1101,(R u48 Z2405 48),Z4130,(R Z7248 u74 74)⟩,⟨(R u32 Z1424 32),Z2965,Z4610,Z7473⟩⟩,⟨⟨⟨Z329,(R Z7716 u89 89),Z329,Z329⟩,(R (R Z1787 u3 3) u33 33),Z3464,(R Z6985 u89 89)⟩,⟨(R u110 Z706 110),(R Z2158 u46 46),Z3773,(R (R Z7166 u54 54) u118 118)⟩,⟨Z1191,Z2648,Z4212,(R Z7272 u74 74)⟩,⟨Z1480,Z3035,Z6139,(R Z7551 u82 82)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7743 u54 54) u118 118),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R Z1896 u5 5) u33 33),Z3521,(R Z7038 u74 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2255 48),Z3861,(R (R Z7208 u74 74) u82 82)⟩,⟨(R u96 Z1238 96),(R u113 Z2718 113),Z4342,(R Z7404 u82 82)⟩,⟨(R u32 Z1531 32),Z3109,(R Z6751 u74 74),Z7615⟩⟩,⟨⟨⟨(R u75 Z544 75),Z7817,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1989,Z3632,(R (R (R Z7090 u54 54) u82 82) u118 118)⟩,⟨Z1023,Z2339,Z3990,(R (R Z7230 u74 74) u85 85)⟩,⟨Z1327,(R Z2866 u54 54),Z4450,(R Z7436 u89 89)⟩,⟨(R u32 Z1575 32),Z3248,(R Z6890 u89 89),(R Z7659 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14418 ok14418)
