import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 103365905588364) (lf 9372026932528314974224) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300615) (lf 1098966829160628236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 1107963581577969678) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 918828892453732493) (lf 981874338628845584) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103366442524820) (lf 7896134290838605381660) (lf 103366442524820) (lf 103366442524820)) (node (lf 134704738771155) (lf 141304022384690) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323383) (lf 135249863294996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86321931657363) (lf 963862690173468712) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 9371765739143089799212) (lf 8389107765) (lf 8389107765)) (node (lf 8255152219) (lf 9076464691784659927048) (lf 8255152219) (lf 8255152219)) (node (lf 115457138711701987074490430) (lf 1107976775717503014) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14966579343) (lf 918844286085726280) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 9150548933142830039098) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 8781397853597086302220) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9076870049835984470086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 8043744270026546003992) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 747686058761961492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762097385646) (lf 9530343438) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198697611) (lf 963859940656201752) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577388711) (lf 7527046288075924013086) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 1157559258209747018) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 111055640870948) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282224787) (lf 1080958479508570156) (lf 12282224787) (lf 12282224787)) (node (lf 4228341807) (lf 9372080991117006307372) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 945830694041829384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 9076870032243798425638) (lf 1056889) (lf 1056889))) (node (node (lf 3557105701) (lf 981897979403911246) (lf 3557105701) (lf 3557105701)) (node (lf 12101460473106039095304) (lf 9298140910026889052236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826977) (lf 7748542315054057996300) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 9224480033421971603530) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92369178460297) (lf 3244411) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288670225) (lf 9371657643955939688476) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 111061479538724) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 81371108507668) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 954852741669879836) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 7896044219945569435678) (lf 16711622839) (lf 16711622839)) (node (lf 16577650899) (lf 16510099574) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140411) (lf 945866977925742628) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14563877013) (lf 819754099167117364) (lf 14563877013) (lf 14563877013)) (node (lf 12819226783) (lf 9371873826633658515502) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 137448081276936) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 1126010965704917042) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583082487970) (lf 1080983768276009050) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 113813212455051) (lf 9372063014101892137072) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990819) (lf 1107962482066817036) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 135256305746036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797112474236461060) (lf 3506559) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1378133375436881971) (lf 9371756723147742019612) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846519826) (lf 11141390374) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1117027414004367540) (lf 7748524305053594992660) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 417811) (lf 954852741804097566) (lf 417811) (lf 417811)) (node (lf 8254873651) (lf 9298140884738121613342) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 5460866824533992112136) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 16509747236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878293) (lf 963870386754863158) (lf 4093878293) (lf 4093878293)) (node (lf 1548473) (lf 9371846809433940754486) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 81373255860236) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 1126035154961088562) (lf 3522833) (lf 3522833))) (node (node (lf 828759099802173576) (lf 6862900443329807499280) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738507) (lf 1157503178955145228) (lf 14832738507) (lf 14832738507)) (node (lf 8389533805) (lf 1098956382188896270) (lf 8389533805) (lf 8389533805)) (lf 3342667)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 12617883788) (lf 8043483061248158040088) (lf 12617883788) (lf 12617883788)) (node (lf 114912858267791) (lf 88520215789582) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 8781541969884674048014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43433863553039) (lf 1144003925214478352) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036538004) (lf 8855401011470265925660) (lf 134153036538004) (lf 134153036538004)) (node (lf 121510330785941) (lf 141300532609094) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372063017957968363702) (lf 9224480003735157653524) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136348821) (lf 1134999476013858856) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 8855274919476792344620) (lf 12685107381) (lf 12685107381)) (node (lf 8255168603) (lf 909801896485879816) (lf 8255168603) (lf 8255168603)) (node (lf 140204578824383) (lf 7748542329347709157414) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270367) (lf 1080973872671359048) (lf 270367) (lf 270367)) (node (lf 12027664488512367419398) (lf 9150566947541339553850) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1056863) (lf 945832893065084940) (lf 1056863) (lf 1056863)) (node (lf 3473695) (lf 8781596046065551425610) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 6641539521041959993372) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 945844442366623764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 137448483930126) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837190414786698) (lf 1134996726496591896) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655849) (lf 8043564129339985739806) (lf 3825655849) (lf 3825655849)) (node (lf 12617996333166656897094) (lf 17248698450) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1153058410180837560) (lf 130849266090020) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100066162573458) (lf 810743601377476654) (lf 100066162573458) (lf 100066162573458)) (node (lf 4228309023) (lf 7527109347266800336942) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820241098) (lf 1125974681821003784) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105593) (lf 13288128562) (lf 2105593) (lf 2105593))) (node (node (lf 3557072901) (lf 1144027565989544014) (lf 3557072901) (lf 3557072901)) (node (lf 114912455614601) (lf 9371909873022863589454) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 9224281840953506480140) (lf 1810593) (lf 1810593)) (node (lf 3522863) (lf 135254024044626) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 6862963500321660567580) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 7248052257) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 1125981278890655764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114910844559503) (lf 1116982328255512604) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416524441) (lf 9297996769550045495326) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 17249026170) (lf 16577650887) (lf 16577650887)) (node (lf 140204578660539) (lf 1098989367538040868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3959676957) (lf 927840490224205876) (lf 3959676957) (lf 3959676957)) (node (lf 516153) (lf 8855419035764380090414) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 639588115316588556) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 1098993765584617522) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 1117024659922944112) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 17247862817) (lf 120410416439435) (lf 120410416439435)) (node (lf 958501) (lf 666610812592488462) (lf 958501) (lf 958501)) (node (lf 3506497) (lf 9224480053213180903534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112709673787531) (lf 734173610343907344) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 7527109337371195686940) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157560355305472038) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511255) (lf 9224263830953043476500) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161191059) (lf 1116982328389730334) (lf 14161191059) (lf 14161191059)) (node (lf 137451705696443) (lf 8043564134837543878696) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 630578721870413832) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 135247849947172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 747674506507878412) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 9002920943954426413126) (lf 3408153) (lf 3408153))) (node (node (lf 19998818348) (lf 6862963493724590800912) (lf 19998818348) (lf 19998818348)) (node (lf 14832738445) (lf 88520081571852) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930605) (lf 7453232281387094294542) (lf 68727060930605) (lf 68727060930605)) (lf 3539279)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 8043492068447412797464) (lf 4228243495) (lf 4228243495)) (node (lf 113813078204559) (lf 945844441963970574) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 111060204470286) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 783715955561054232) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 9298140883638609985564) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443449557) (lf 1157562556476244038) (lf 16443449557) (lf 16443449557)) (node (lf 9372058511608756486326) (lf 945847186716147748) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087519248530) (lf 819749701120606252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 8043699245025388494892) (lf 12685058221) (lf 12685058221)) (node (lf 8255135819) (lf 1071931485487136776) (lf 8255135819) (lf 8255135819)) (node (lf 9445881521099734106334) (lf 115459861659686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319071) (lf 927853684363739212) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 9372026955618059157562) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056857) (lf 1098955282677383180) (lf 1056857) (lf 1056857)) (node (lf 3260711) (lf 134153975529546) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 7526983236581629083676) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 1071945231933227028) (lf 5436465225) (lf 5436465225)) (node (lf 140753663541424) (lf 9224443971639603740686) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 8043591150937750011934) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 1157560358258262098) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 909835981346619428) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117659959279762) (lf 918829992434565166) (lf 117659959279762) (lf 117659959279762)) (node (lf 8523341855) (lf 9297996778346138517550) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 909801898767892488) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 1107994367903711282) (lf 3219847) (lf 3219847))) (node (node (lf 10846928735012546469894) (lf 1117009266760155220) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 972891882211819656) (lf 9372026966613175435342) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 9002956940865608237068) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 9224471030620763357266) (lf 3309875) (lf 3309875)))) (node (node (node (lf 111060205011083) (lf 3473789) (lf 111060205011083) (lf 111060205011083)) (node (lf 11879686289) (lf 6862972507520915324956) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 135247849357345) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 891794094777843732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6493974569610265067656) (lf 774708756708950046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 137449758998636) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501002938) (lf 115455969345572) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3959676947) (lf 1080962877555081268) (lf 3959676947) (lf 3959676947)) (node (lf 1056825) (lf 9372026949020989390894) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 78074720927756) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 16375513138) (lf 3244301) (lf 3244301))) (node (node (lf 10920724719606218145828) (lf 1144050655733727352) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1053955576194228362) (lf 725160912994074632) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16577781959) (lf 747675606019506190) (lf 16577781959) (lf 16577781959)) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 810737552788455440) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 8043618171436002656284) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1318962) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 8781559987581718446100) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 783718705078321192) (lf 46731190542357) (lf 46731190542357)) (node (lf 16778772667) (lf 7896134297435675148328) (lf 16778772667) (lf 16778772667)) (node (lf 16711885001) (lf 6124958618387998687240) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 1108019656671526948) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224588) (lf 927843788759089210) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 8855355991966666555450) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 945832893064970252) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 9076743949046417866822) (lf 3522841) (lf 3522841))) (node (node (lf 3288703013) (lf 7600842263873569800208) (lf 3288703013) (lf 3288703013)) (node (lf 61028197556295) (lf 891789700690919436) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315497005) (lf 9002758783581515202574) (lf 7315497005) (lf 7315497005)) (lf 3293523)))) (node (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 8043591147639215128600) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491847) (lf 141296774512654) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017742) (lf 115458251046926) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124972175) (lf 900809545872900120) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728486) (lf 7895963155152276619294) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832803989) (lf 111061479817290) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710125068344) (lf 1098969576328445988) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14429659283) (lf 927836092177694764) (lf 14429659283) (lf 14429659283)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 91268592222216) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881518900173848766) (lf 130853024677926) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 1117004868713644108) (lf 1368227) (lf 1368227)) (node (lf 126457663258823) (lf 8043708269816829296716) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827037) (lf 7748524300655548481548) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 1098989367538319434) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703087) (lf 8043492070646436053020) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 1125988427461771284) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 891794094777729044) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898505) (lf 837759151358033948) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 7379535385880762466334) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 17248927854) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702428837122097210) (lf 1071965570347876388) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10330573028833030774792) (lf 1080959579020197934) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 7896134300734210031662) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9127690248) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 111057922768946) (lf 3285391) (lf 3285391))) (node (node (lf 1324087980348203014) (lf 1080981569252753494) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 181425459003467) (lf 9371927891819419615318) (lf 181425459003467) (lf 181425459003467)) (node (lf 1990887) (lf 134149814779916) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 16509747308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 6862999529118679597084) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 1157533967026012198) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 81371108622356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1204243) (lf 837759151492251678) (lf 1204243) (lf 1204243)) (node (lf 4228341811) (lf 8043735266125826129950) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 1157562559160598638) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 1126015363751493668) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834273298) (lf 837769597188259894) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 1564857) (lf 9372026952319524274228) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 9076437672385918910476) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 137447141638194) (lf 3408145) (lf 3408145))) (node (node (lf 828759099802173576) (lf 6641530507245635469328) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551710733) (lf 17248092168) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 945833992576598030) (lf 16846282987) (lf 16846282987)) (lf 3195211))) (node (node (node (lf 774704907479523466) (lf 918823943845543952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93091568025198314593337380) (lf 9371783744745506291740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711230546) (lf 141303619682354) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775440087) (lf 945837292856688660) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801187861) (lf 900812295390167080) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 8043564137036567134252) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 666607514997129224) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 945847186716246054) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6375596047) (lf 1080966176089964602) (lf 6375596047) (lf 6375596047)) (node (lf 14228750536) (lf 9298086856935755857978) (lf 14228750536) (lf 14228750536)) (node (lf 17114587351) (lf 1098955282677268492) (lf 17114587351) (lf 17114587351)) (node (lf 3326235) (lf 135253218738246) (lf 3326235) (lf 3326235))) (node (node (lf 7315234853) (lf 8043618164838932889616) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 17248124940) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 9529868302) (lf 69826572574767) (lf 69826572574767)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 12617908397) (lf 5829873772398985314328) (lf 12617908397) (lf 12617908397)) (node (lf 131405666967755) (lf 1157559254048997388) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740299874350) (lf 7748524301755060109326) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 8855364982673246896156) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530389) (lf 1157536168196784198) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310192311) (lf 137448886583316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339658901) (lf 981877088682983464) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009373) (lf 7527109346167288709164) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 747672307484622856) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578889967) (lf 7453376409769309945894) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14966841503) (lf 927851485340483656) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 9298122885732774887482) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 9002758782482003574796) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 9224480031222948347974) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 9372026936926361485336) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 88520618557460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 130851414065166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113811198828687) (lf 981874339165716504) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 8043555122140730982430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 1157560357721391178) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284696) (lf 115454224252964) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429708435) (lf 1116987276527599660) (lf 14429708435) (lf 14429708435)) (node (lf 4228341791) (lf 6863008546213539004462) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867210) (lf 9127215112) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056881) (lf 9224443984833743274022) (lf 1056881) (lf 1056881))) (node (node (lf 2751766533) (lf 1080977171206242382) (lf 2751766533) (lf 2751766533)) (node (lf 14027399367) (lf 9372026965513663807564) (lf 14027399367) (lf 14027399367)) (node (lf 1810649) (lf 111060070252556) (lf 1810649) (lf 1810649)) (node (lf 3326251) (lf 14093746258) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109961364504713) (lf 3277179) (lf 109961364504713) (lf 109961364504713)) (node (lf 7583703081) (lf 6641584557038233780252) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 1318948) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1071938082556903444) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 963859940924637212) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 8043618172535514284062) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 16509837430) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 13556596772) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14563877001) (lf 837768497676632116) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 8043744282121173909550) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1071931485487726600) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 14093533234) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981128999074) (lf 1117012565295038554) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129207314784459) (lf 9372081028500401651824) (lf 129207314784459) (lf 129207314784459)) (node (lf 133056612319394) (lf 1125976880844734476) (lf 133056612319394) (lf 133056612319394)) (node (lf 3408193) (lf 137455463252086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1378131176279400466) (lf 6863008536317934354460) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 108861583835156) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 679955) (lf 963859941058854942) (lf 679955) (lf 679955)) (node (lf 8254873651) (lf 9371927861033094037534) (lf 8254873651) (lf 8254873651)) (node (lf 14564384981) (lf 630578717038575624) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 16778215460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6241361941) (lf 981884785264377910) (lf 6241361941) (lf 6241361941)) (node (lf 1548465) (lf 9371864823832450269238) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 666609717912698892) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 7748542346939895201862) (lf 3277077) (lf 3277077))) (node (node (lf 101166882300040) (lf 7379409277394614468624) (lf 101166882300040) (lf 101166882300040)) (node (lf 13758980237) (lf 725160913262510092) (lf 13758980237) (lf 13758980237)) (node (lf 7584194637) (lf 1107963581577854990) (lf 7584194637) (lf 7584194637)) (lf 3490125)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 103365905588364) (lf 6641539518842936737816) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967695) (lf 1157516373229092878) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 9076689875064563744782) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863667727) (lf 734172511369134104) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925844) (lf 9371909845535072895004) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16443416787) (lf 1157555959406379078) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968232630) (lf 91262820859940) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 810733705035423890) (lf 1144006675268616232) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 945830694041714696) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310388959) (lf 111061815083046) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 270365) (lf 1117002669690388552) (lf 270365) (lf 270365)) (node (lf 1468216364308684806) (lf 9298140900131284402234) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778273) (lf 9395650572) (lf 778273) (lf 778273)) (node (lf 3490079) (lf 9076743951245441122378) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3211639) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176731410574) (lf 6715326497336932417564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092016033906830) (lf 10805739540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 1071934784022609934) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837191354318991) (lf 1144003925751349272) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 8855220868584682405918) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822162) (lf 141301337915474) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 134148203626532) (lf 2056315) (lf 2056315))) (node (node (lf 117658348617874) (lf 819750800632234030) (lf 117658348617874) (lf 117658348617874)) (node (lf 8523341879) (lf 7600896323561772761134) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331868874) (lf 108860778528776) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105585) (lf 108858899480626) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 963886879429279828) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 9298140911126400680014) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 115458116829196) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 137453047332946) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 7527046286976412385308) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 17247862820) (lf 16174948557) (lf 16174948557)) (node (lf 8389566517) (lf 7305658332095684329492) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697043081) (lf 1134996726765027356) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 9371783745845017919518) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 141303216980076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 1107996566926999588) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6107160605) (lf 954862087988478004) (lf 6107160605) (lf 6107160605)) (node (lf 516145) (lf 9298140893534214635566) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 6124958620587021942796) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 1126015363751493682) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 1135039058432458864) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 137449759055994) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577847527) (lf 666610813532012558) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 95118293049483) (lf 756694357259911184) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661834789) (lf 7600896313666168111132) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771796639890) (lf 1125991177113255974) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511223) (lf 7748542319452104507412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1728659) (lf 1134996726899245086) (lf 1728659) (lf 1728659)) (node (lf 137451705696443) (lf 7822230227550390878248) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 9076428662987640897544) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975676) (lf 137447141638180) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413179532) (lf 1144014371850010678) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1515681) (lf 9372062982216054931510) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 76969169682444) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 9224281872839343685702) (lf 3424537) (lf 3424537))) (node (node (lf 19998916652) (lf 9371720687753653223440) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769868) (lf 76974471282700) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 7748380186566983991310) (lf 62129722466349) (lf 62129722466349)) (lf 3195219)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 6641584554839210524696) (lf 3154436111) (lf 3154436111)) (node (lf 131406606491851) (lf 10805690382) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773452463) (lf 909805197302775822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 810737553325326360) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170161715) (lf 9371927859933582409756) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564368533) (lf 945866983227408458) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 11140382756) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273109) (lf 837764099630121004) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058205) (lf 8855355984270085161004) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1098953083654012936) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099734106302) (lf 8781596026274342125606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319069) (lf 963882481382768716) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 9298276008120105762874) (lf 127008023060679) (lf 127008023060679)) (node (lf 729121) (lf 1107962482066341900) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 135253487173706) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 7600770212876601507868) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 1098966829697499156) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731607728) (lf 9224480000436622770190) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 26939175854093) (lf 783715955829489692) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 6863008537417445982238) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1157562557281550418) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 945864778902454308) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 927837191689322542) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9371783754641110941742) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 9076707886164538376200) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 1126008766681628722) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348211239) (lf 1135023665269669972) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 9224317869750525509644) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 9224480037820018114642) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7600842270470639566876) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 137449758998564) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 909808493555761172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252850316) (lf 783715955963707422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124083) (lf 8043708244528061857822) (lf 4094124083) (lf 4094124083)) (node (lf 8120901719) (lf 141304022384748) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 1071972167417741348) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6107160595) (lf 1116991674574110772) (lf 6107160595) (lf 6107160595)) (node (lf 401441) (lf 9372062977818008420398) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 639588120148426764) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 16509747250) (lf 3211535) (lf 3211535))) (node (node (lf 10920724719606218145800) (lf 1144052854756982908) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173263995018) (lf 88519813136392) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16577781927) (lf 78068681310222) (lf 16577781927) (lf 16577781927)) (lf 3293511))) (node (node (node (lf 112710479126669) (lf 819744752043212816) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 8855274910680699322396) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369429) (lf 2105394) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537855774774) (lf 9076707892761608142868) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801155093) (lf 810740302842593320) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 9372026945722454507560) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 78074452492296) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 1126034055449444388) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8117414157133615890572) (lf 954865386523361338) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105505) (lf 9298077849736501100602) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 9395535884) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 9224317901636362715206) (lf 3244315) (lf 3244315))) (node (node (lf 7315267629) (lf 8855220860888101011472) (lf 7315267629) (lf 7315267629)) (node (lf 43435743043599) (lf 1157533965281181708) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 891790796242960398) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 9371765728147973521432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 1157555955648282638) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762366017710) (lf 8781596013080202592270) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113811198713999) (lf 918823944382414872) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 8043537107742221467678) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206549) (lf 141300801044554) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554777) (lf 1107976775717404708) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282224793) (lf 954857689941966892) (lf 12282224793) (lf 12282224793)) (node (lf 16980091037) (lf 8855419034664868462636) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 8781397851398063046664) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105473) (lf 135251071254566) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 1135019267223158860) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200129735) (lf 8855365009061525962828) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827033) (lf 108861046964236) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 1126010965705195594) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 8855148809891132719132) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 91270269943844) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 909808493555646484) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 900809546141335580) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 7527109338470707314718) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 16375881844) (lf 14967038163) (lf 14967038163)) (node (lf 1702429936633724986) (lf 1098987168514752548) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107194376) (lf 1116988376039227438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 8043708253324154880046) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 130851011411976) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1071967769371164722) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 1117010366271782998) (lf 100617059377319) (lf 100617059377319)) (node (lf 181425459019851) (lf 9372026971011221946454) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 16778215532) (lf 3506487) (lf 3506487)))) (node (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (node (lf 8855234388183685070992) (lf 7379508363183486566428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157846528083) (lf 1157536166049300518) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664330421) (lf 1071938082557018132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 172051) (lf 900809546275553310) (lf 172051) (lf 172051)) (node (lf 516155) (lf 8043744273325080887326) (lf 516155) (lf 516155)) (node (lf 5973385241) (lf 1108019659557224564) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 884772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834289682) (lf 900819991971561526) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 1564849) (lf 7896044233139708969014) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 666609713080860684) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 1108016358136594482) (lf 3440913) (lf 3440913))) (node (node (lf 101166882300070) (lf 6862891436130552741904) (lf 101166882300070) (lf 101166882300070)) (node (lf 12249124504285802504204) (lf 1071945231127920648) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040943819) (lf 9529753614) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 918820095555379338) (lf 927831143100301328) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93091568025198314593222676) (lf 8043699236229295472668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 135247849472033) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 9002956945263654748180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801122309) (lf 918826693899681832) (lf 46732801122309) (lf 46732801122309)) (node (lf 8389107771) (lf 8855220876281263800364) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978131) (lf 7453151213295266594824) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711704186634747966) (lf 11140481062) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6375858207) (lf 1116994973108994106) (lf 6375858207) (lf 6375858207)) (node (lf 1671368) (lf 9371873833230728282170) (lf 1671368) (lf 1671368)) (node (lf 14967038111) (lf 1107962482066227212) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 137452242026566) (lf 3391773) (lf 3391773))) (node (node (lf 7315234829) (lf 7600959357463881646096) (lf 7315234829) (lf 7315234829)) (node (lf 100948774286038799349235726) (lf 76973061971980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 78072573739022) (lf 62129856700463) (lf 62129856700463)) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 11812577420) (lf 6641530511643681980440) (lf 11812577420) (lf 11812577420)) (node (lf 114912858300559) (lf 1157560353560641548) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 108861181181966) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603766799) (lf 1116982327450206224) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 7896161312436369653788) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804051) (lf 13288874054) (lf 14832804051) (lf 14832804051)) (node (lf 135805189939383) (lf 1098959680724369428) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117108525703317) (lf 1080956280485314600) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107757) (lf 7600896322462261133356) (lf 8389107757) (lf 8389107757)) (node (lf 6376087635) (lf 74770146426888) (lf 6376087635) (lf 6376087635)) (node (lf 140204578889951) (lf 108862791794726) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 999903581619609742) (lf 963880282359513160) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834057990151) (lf 9371909862027747311674) (lf 47834057990151) (lf 47834057990151)) (node (lf 778329) (lf 891789696731332620) (lf 778329) (lf 778329)) (node (lf 3408159) (lf 115462277578826) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 855780697969049742) (lf 6346391615862070296604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781587041621250719886) (lf 891801246838079508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323242032) (lf 134149948997646) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 783713206245908618) (lf 1080953530968047640) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 7379481342685233922078) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 1157562556744679498) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812229816) (lf 409636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905043) (lf 1135001675037114412) (lf 14429905043) (lf 14429905043)) (node (lf 8523341883) (lf 7896026214343152943150) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 1098953083654127624) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105599) (lf 909835981346619442) (lf 2105599) (lf 2105599))) (node (node (lf 3557138469) (lf 1117005968225271886) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 9372081008709192351820) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 909804097791148044) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 130855977467986) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109962438246537) (lf 3309947) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703057) (lf 6862945485923151052828) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 1056804) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 1098959680723779604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 981874339434151964) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 8855274911780210950174) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 17248993398) (lf 14967038151) (lf 14967038151)) (node (lf 140204578857179) (lf 111057922768932) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14564139161) (lf 900818892459933748) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 9150548926545760272430) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 9003083039456151584776) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 115455969345586) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652258) (lf 1135026963804553306) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 88520216551438) (lf 120410282221707) (lf 120410282221707)) (node (lf 958573) (lf 9224443970540092112908) (lf 958573) (lf 958573)) (node (lf 3440961) (lf 1126034055449444460) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797121271134789636) (lf 734170311808974864) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1378133375302656018) (lf 7822239228152575868956) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 133605361377491) (lf 141298385125414) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982617780) (lf 891794097328144404) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5570453523) (lf 981874339568369694) (lf 5570453523) (lf 5570453523)) (node (lf 1007675) (lf 9372026940224896368670) (lf 1007675) (lf 1007675)) (node (lf 14564384969) (lf 7453115184498247565320) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 130849266565156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4093878285) (lf 1080963977066709046) (lf 4093878285) (lf 4093878285)) (node (lf 1548449) (lf 9371900852629469298742) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 9076464693983683182604) (lf 8523604055) (lf 8523604055)) (node (lf 3293461) (lf 111063962566726) (lf 3293461) (lf 3293461))) (node (node (lf 3959808045) (lf 8043492064049366286352) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849485) (lf 666609719321985036) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1125977980355772430) (lf 7584194605) (lf 7584194605)) (lf 3359055)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 6862900447727854010392) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1157533965415399438) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485263) (lf 9224263827654508593166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593105863934074886) (lf 756694357796782104) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1499191) (lf 8855419025868775440412) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 1098987171535028294) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 891803990382395428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848893111279762) (lf 783720904101576748) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107357) (lf 9371783753541599313964) (lf 12685107357) (lf 12685107357)) (node (lf 6107586635) (lf 9127100424) (lf 6107586635) (lf 6107586635)) (node (lf 140204310388927) (lf 8781559997477323096102) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270361) (lf 1135017068199903304) (lf 270361) (lf 270361)) (node (lf 1468220762355195910) (lf 9371927876426256826426) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 761945) (lf 76973062111244) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 13556875338) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 17248190484) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 9003083042754686468110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927837191354310794) (lf 734173611149213724) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 6862999530218191224862) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822150) (lf 1071972170840522834) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979483) (lf 135247849472036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959230610) (lf 837765199141748782) (lf 117659959230610) (lf 117659959230610)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 891787500258377736) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1071965570347876402) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 981901277938794580) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 9371927887421373104206) (lf 14027399305) (lf 14027399305)) (node (lf 2105561) (lf 945832894810177548) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 9003083080138081812562) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 141303216980004) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 91269397528596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559501) (lf 1144003926019784732) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622809) (lf 7600959365160463040542) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 141303619682412) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134042) (lf 1126010965704917028) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 6107144211) (lf 963869287243235380) (lf 6107144211) (lf 6107144211)) (node (lf 516129) (lf 9371927869829187059758) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 639588116256112652) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 884786) (lf 3383707) (lf 3383707))) (node (node (lf 22542605918217) (lf 1144046257687216240) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 1157502079175065608) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040911047) (lf 666610817424326670) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 112710479093899) (lf 774708755769425936) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834773) (lf 7822257242551085383708) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970819895442) (lf 1157562554328760358) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528440148023) (lf 111060607123476) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1220629) (lf 1220629)) (node (lf 137451705696443) (lf 9371765736944066543656) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 5460875831733246869512) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 1108016358136594468) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 990879889489035404) (lf 900822190994817082) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105529) (lf 9372080996614564446262) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 891789696731217932) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 115462009143366) (lf 3473689) (lf 3473689))) (node (node (lf 19998916654) (lf 6862972500923845558288) (lf 19998916654) (lf 19998916654)) (node (lf 1695823) (lf 141296639705100) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 91268994875406) (lf 8389501005) (lf 8389501005)) (lf 3227987)))) (node (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 7822176175558769311768) (lf 7449468967) (lf 7449468967)) (node (lf 122609439694991) (lf 17248141326) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 8781559984283183562766) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113809185431691) (lf 819744752580083736) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633258023) (lf 9372026939125384740892) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 13557309514) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950812216) (lf 91266713174052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671562899) (lf 900814494413422636) (lf 10671562899) (lf 10671562899)) (node (lf 16980091061) (lf 8855364991469339918380) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 1107960283042971656) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 9224317884044176670758) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 981896879892283468) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 9372080998813587701818) (lf 127008023109831) (lf 127008023109831)) (node (lf 663585) (lf 1125976880844259340) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 137452510462026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 7822131141761518780444) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 1157559254585868308) (lf 5436465169) (lf 5436465169)) (node (lf 140753663295664) (lf 747678904554389524) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 44531361898509) (lf 810737553593761820) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 8043600158137004769310) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 2105452) (lf 14564384967) (lf 14564384967)) (node (lf 1702429936701104218) (lf 13288128548) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10330573015638421438472) (lf 963865988708352046) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819325103) (lf 7600959373956556062766) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9224281838754483224584) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 945866977925742642) (lf 3252619) (lf 3252619))) (node (node (lf 1324083581899038726) (lf 1144030864524427348) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 50033081294923) (lf 9372026969911710318676) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 9396125708) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 15972810860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 8855220867485170778140) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 141304022384676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028053) (lf 945837291111596052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 810737553727979550) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254890043) (lf 8855364983772758523934) (lf 8254890043) (lf 8254890043)) (node (lf 5973401625) (lf 1157559260625666158) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 1098993765584617508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389983) (lf 1135006073083625524) (lf 6107389983) (lf 6107389983)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 8781289767206029213708) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 16778215474) (lf 3293455) (lf 3293455))) (node (node (lf 10920724719606218129416) (lf 7895891089861657165840) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1053962173398212746) (lf 945844441561317384) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15503777959) (lf 891790796242845710) (lf 15503777959) (lf 15503777959)) (lf 3342663))) (node (node (node (lf 112711552868493) (lf 837759150552727568) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 9150422815860589019164) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 17247862834) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204444672215) (lf 9224281845351552991252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004465157) (lf 819747502097350696) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094124085) (lf 6862972516317008347180) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 666607514057605128) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 1126035154961088548) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1302559) (lf 963872585778118714) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 8043708259921224646714) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 76973061996556) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 13288439878) (lf 3277083) (lf 3277083))) (node (node (lf 4094009381) (lf 9371765723749927010320) (lf 4094009381) (lf 4094009381)) (node (lf 52232104534031) (lf 945844441829752844) (lf 52232104534031) (lf 52232104534031)) (node (lf 1957999) (lf 909805195020877838) (lf 1957999) (lf 1957999)) (lf 3391829)))) (node (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 8043618169236979400728) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1157560353694859278) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 9076743918260092289038) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96217938911371) (lf 927831143637172248) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 6420241643651337650206) (lf 12819292327) (lf 12819292327)) (node (lf 16443416725) (lf 1071967769371164705) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554745) (lf 1125991174495322148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429708441) (lf 963864889196724268) (lf 14429708441) (lf 14429708441)) (node (lf 1564735) (lf 9298140892434703007788) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 891787497708077064) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 1071947978162143270) (lf 1056895) (lf 1056895))) (node (node (lf 24741763391493) (lf 1144026466477916236) (lf 24741763391493) (lf 24741763391493)) (node (lf 126458200178887) (lf 9298086866831360507980) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827025) (lf 891789699281633292) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 9076870052035007725642) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 9150296715071022415900) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 141298384551972) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 945837291111481364) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072136) (lf 918823944650850332) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 7600896314765679738910) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 17248977012) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140459) (lf 1107994367903711268) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10268876937) (lf 1135002774548742190) (lf 10268876937) (lf 10268876937)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 134149546344456) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1098989367538040882) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 1135024764781297750) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416455883) (lf 9298239996915272777818) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 1071933684510982156) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 134156391448686) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42334217674757) (lf 3441023) (lf 42334217674757) (lf 42334217674757)) (node (lf 32439284441139) (lf 7822230220953321111580) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046546) (lf 945847192018108454) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1135043461982863572) (lf 1107966880112853012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3422724115) (lf 918823944785068062) (lf 3422724115) (lf 3422724115)) (node (lf 8254906427) (lf 8855419026968287068190) (lf 8254906427) (lf 8254906427)) (node (lf 8120901705) (lf 1157562559563251828) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084797) (lf 15972810788) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 918834390481076278) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 8043618185729653817398) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 7453151215494289850380) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 1126030756914511922) (lf 3457297) (lf 3457297))) (node (node (lf 96768366002312) (lf 8043483056850111528976) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027432139) (lf 1098966828892192776) (lf 14027432139) (lf 14027432139)) (node (lf 16846250187) (lf 78072573624334) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 918828891648401546) (lf 954852740864573456) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025301) (lf 8855355975473992138780) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711230484) (lf 141303753916466) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310421719) (lf 9932996628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83418980732527781374738436) (lf 927833893154439208) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074925) (lf 9297942734051098345516) (lf 4094074925) (lf 4094074925)) (node (lf 6241869907) (lf 81372987424776) (lf 6241869907) (lf 6241869907)) (node (lf 115457138711704186634616894) (lf 91266713272358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10551960982613844549646) (lf 1135009371618508858) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1736904) (lf 8043735281518988918842) (lf 1736904) (lf 1736904)) (node (lf 17114587343) (lf 1125976880844144652) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 1071965570348187718) (lf 3440925) (lf 3440925))) (node (node (lf 59926403915789) (lf 8043699229632225706000) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 141296640294924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 1071934784022134798) (lf 69826438094895) (lf 69826438094895)) (lf 3424599))))) (node (node (node (node (node (lf 141838207991812) (lf 3408225) (lf 141838207991812) (lf 141838207991812)) (node (lf 103365905588364) (lf 6862891440528599253016) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 1157562552583929868) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 891790798793261070) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789811215) (lf 1134996725959720976) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152768102548) (lf 8043735265026314502172) (lf 134152768102548) (lf 134152768102548)) (node (lf 134705007206611) (lf 17248600134) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 1125981278891245588) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 117110136316053) (lf 1116985077504344104) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 6376087627) (lf 891787497707962376) (lf 6376087627) (lf 6376087627)) (node (lf 140204578824415) (lf 8781541983078813581350) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1318945) (lf 981894680869027912) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 8855419042361449857082) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 909804095509250060) (lf 778321) (lf 778321)) (node (lf 3440927) (lf 945866979670638666) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176731410598) (lf 6420178592157042720796) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297806) (lf 909815645347594260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 135249460641806) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927828394321764490) (lf 1116982327987077144) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655861) (lf 7600842271570151194654) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 14094180434) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 7248166948) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429905055) (lf 1144008874291871788) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 9150404811357684154414) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051466) (lf 1107960283043086344) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105597) (lf 945864778902454322) (lf 2105597) (lf 2105597))) (node (node (lf 3020201989) (lf 1135020366734786638) (lf 3020201989) (lf 3020201989)) (node (lf 13490512009) (lf 8855401038958056620110) (lf 13490512009) (lf 13490512009)) (node (lf 2105565) (lf 9076707888363561631756) (lf 2105565) (lf 2105565)) (node (lf 3457327) (lf 134154512400466) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109962438312073) (lf 3342715) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702701) (lf 8043537106642709839900) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 2105380) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 1107966880112738324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 1080953531236483100) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 16577716439) (lf 16778535034) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791643) (lf 1071967769371164708) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 7969822190145161560200) (lf 918833290969448500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516157) (lf 9371909855430677545006) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 5460875833932270125068) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 1071972167417741362) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 1144034163059310682) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 88520619204628) (lf 129207314800843) (lf 129207314800843)) (node (lf 892965) (lf 9224470992137856385036) (lf 892965) (lf 892965)) (node (lf 3473729) (lf 9076897093423981297774) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95117487743115) (lf 734172510832263184) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436873746) (lf 9371765730346996776988) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089990970954121427) (lf 1157555957258895398) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543))) (node (node (lf 1220755) (lf 1080953531370700830) (lf 1220755) (lf 1220755)) (node (lf 12752224443) (lf 7600842277067709333544) (lf 12752224443) (lf 12752224443)) (node (lf 16711885015) (lf 76974940848136) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 134148204101668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 1116992774085738550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 9371927874227233570870) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 9224038646573628030988) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 909835983628353606) (lf 3375385) (lf 3375385))) (node (node (lf 163831125229612) (lf 7895963147455695224848) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432077) (lf 76968230133772) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930637) (lf 747675606824828942) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)))) (node (node (node (node (lf 10872832138) (lf 3514795) (lf 10872832138) (lf 10872832138)) (node (lf 3288719399) (lf 7895918115857467949080) (lf 3288719399) (lf 3288719399)) (node (lf 131405532717255) (lf 1157536164438687758) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485231) (lf 7748542316153569624078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598982) (lf 774708756306296856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772796967) (lf 9150566931048665137180) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 1157559257941311558) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957162926262) (lf 909818389160312868) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 954862087250813074) (lf 810742501865848876) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091067) (lf 7600977387255553949740) (lf 16980091067) (lf 16980091067)) (node (lf 8255135827) (lf 74774038741000) (lf 8255135827) (lf 8255135827)) (node (lf 140204310257855) (lf 9224281855247157641254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270353) (lf 1144024267454660680) (lf 270353) (lf 270353)) (node (lf 1468220762757849094) (lf 9298239979323086733370) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1056861) (lf 1071933684510507020) (lf 1056861) (lf 1056861)) (node (lf 3211559) (lf 130855440597066) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293829) (lf 3375481) (lf 22541129293829) (lf 22541129293829)) (node (lf 1071961176664227982) (lf 7379409283991684235292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 88520619032596) (lf 5436465229) (lf 5436465229)) (node (lf 140753663541456) (lf 9076870019049658892302) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1187857) (lf 756694358065217564) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 7822230222052832739358) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1157555960211685458) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 137447141163044) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117659959279768) (lf 900815593925050414) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341871) (lf 8855274920576303972398) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 111059801817096) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 1098987168514752562) (lf 3195139) (lf 3195139))) (node (node (lf 30239321546759) (lf 1080980469741125716) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564270217) (lf 9298239990318203011150) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 8781596011980690964492) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 9076870056433054236754) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 9371720694350722990108) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 134151224066084) (lf 16174948553) (lf 16174948553)) (node (lf 7852433461) (lf 9002758786880050085908) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 756694358199435294) (lf 114910844559497) (lf 114910844559497)) (node (lf 9150418326558640242840) (lf 8855355976573503766558) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 141303753916524) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 14093533220) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6107389981) (lf 981883685752750132) (lf 6107389981) (lf 6107389981)) (node (lf 1056831) (lf 9298239972726016966702) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 7305550241306580729868) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 15972810802) (lf 3178765) (lf 3178765))) (node (node (lf 26940786647049) (lf 1135043456478969976) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 725157614459142152) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911015) (lf 9002677718788222386190) (lf 16040911015) (lf 16040911015)) (lf 3211591))) (node (node (node (lf 112711552835723) (lf 783715955024183312) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325524299827) (lf 7896044218846057807900) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089990970954113170) (lf 141300800766002) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69826975031351) (lf 909808495837659156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 774711505823563816) (lf 29139004497941) (lf 29139004497941)) (node (lf 16778756283) (lf 8043618178033072422952) (lf 16778756283) (lf 16778756283)) (node (lf 14564368537) (lf 639585916293333000) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 1126030756914511908) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 990895282853224596) (lf 918836589504331834) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1450145) (lf 8043699252721969889338) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 909804095509135372) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 9002956972751445442630) (lf 3490073) (lf 3490073))) (node (node (lf 1417261) (lf 7379481334988652527632) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 1157516373094875148) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 747675610717143054) (lf 8389500973) (lf 8389500973)) (lf 3277139)))) (node (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 7600842268271616311320) (lf 7449468943) (lf 7449468943)) (node (lf 131405532717199) (lf 88520216379406) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 9224281842053018107918) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938927759) (lf 837759151089598488) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728498) (lf 9372080982320913285148) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443482325) (lf 17248632906) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259286072) (lf 1071947978161569828) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12282175635) (lf 918828892922937388) (lf 12282175635) (lf 12282175635)) (node (lf 12684992669) (lf 9298086849239174463532) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 1125974681820889096) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099197104318) (lf 11140956198) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 1080976071694614604) (lf 1319057) (lf 1319057)) (node (lf 117661570236615) (lf 9372026963314640552008) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 7453376395475658784780) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 1071967769371443274) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 7895918118056491204636) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 1107974028952256532) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 81367216193556) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 819744752848519196) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 9371765731446508404766) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 15973228654) (lf 16577667287) (lf 16577667287)) (node (lf 1702429936701104186) (lf 108858899480612) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10330573028833030774804) (lf 981880387217866798) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 9298077843139431333934) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9224317867551502254088) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 13556596786) (lf 3260675) (lf 3260675))) (node (node (lf 1324087979945549830) (lf 981902377450422358) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 181424653697099) (lf 9298140915524447191126) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925351) (lf 130851279847436) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 16375513196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9371729701549977747484) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 141298384650278) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 9932521492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 819744752982736926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341811) (lf 9371873817837565493278) (lf 4228341811) (lf 4228341811)) (node (lf 5973385289) (lf 1157560360137310318) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 1108000964973576228) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1270064574955225106) (lf 1144013272338382900) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 1564861) (lf 8043618184630142189620) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 9002650696090946486284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375377) (lf 134148204101682) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824393) (lf 5829873768000938803216) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 10805641224) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 909805195020763150) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539273))) (node (node (node (lf 112711552966797) (lf 900809545336029200) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 9297996768450533867548) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 141303216980018) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 115458653700116) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190509573) (lf 837761900606865448) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124077) (lf 7600842279266732589100) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 6124985639985762959368) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243663423) (lf 891803990382493734) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 4228112399) (lf 981886984287633466) (lf 4228112399) (lf 4228112399)) (node (lf 14295867593) (lf 8855364999165921312826) (lf 14295867593) (lf 14295867593)) (node (lf 14967038159) (lf 1071933684510392332) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 130855172161606) (lf 3293467) (lf 3293467))) (node (node (lf 3020201997) (lf 7527109330774125920272) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 1157540562351046668) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 945833992576712718) (lf 69826572574799) (lf 69826572574799)) (lf 3424597)))) (node (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746023) (lf 7896134288639582126104) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491791) (lf 1157562552718147598) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762365821102) (lf 9224317870850037137422) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124955787) (lf 954852741401444376) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 6862963501421172195358) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406036) (lf 1157555959674814538) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775325369) (lf 108856349179940) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429905049) (lf 981879287706239020) (lf 14429905049) (lf 14429905049)) (node (lf 4228341815) (lf 9372026947921477763116) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 909801896485994504) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 1107976775717978150) (lf 1056893) (lf 1056893))) (node (node (lf 3020234789) (lf 963883580894396494) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 9224263826554996965388) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 9224444004624952574026) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 9297870667660967264284) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 108862456250404) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 9932406804) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849055752) (lf 927831143905607708) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 14430134471) (lf 16509747233) (lf 14430134471) (lf 14430134471)) (node (lf 140204713140443) (lf 1126008766681628708) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12416393365) (lf 1144009973803499566) (lf 12416393365) (lf 12416393365)) (node (lf 17114325175) (lf 9298086850338686091310) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 135249057988616) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 1107996566926999602) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 1144031964036055126) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 9372026973210245202010) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925283) (lf 1098955282677858316) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289668611578937106450) (lf 8043591149838238384156) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1522266157712302098) (lf 1157540564095877158) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135043461982863540) (lf 1125981278890770452) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570207763) (lf 927831144039825438) (lf 5570207763) (lf 5570207763)) (node (lf 483379) (lf 9150566932148176764958) (lf 483379) (lf 483379)) (node (lf 5973286937) (lf 1157562559697469558) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 16375513124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946329101) (lf 927841589735833654) (lf 1946329101) (lf 1946329101)) (node (lf 2105535) (lf 9297996782744185028662) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 7748299120674179547148) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 1126034055449444402) (lf 3490065) (lf 3490065))) (node (node (lf 101166412513416) (lf 9371648630159615164432) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912724082829) (lf 1107974028146950152) (lf 114912724082829) (lf 114912724082829)) (node (lf 137454927306954) (lf 1071934784022020110) (lf 137454927306954) (lf 137454927306954)) (lf 3293515))) (node (node (node (lf 918828892453707914) (lf 963859940119330832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460757) (lf 9298077833243826683932) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368595) (lf 137447141163041) (lf 14564368595) (lf 14564368595)) (node (lf 140204310323415) (lf 134150351650836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 83418980840616371454885892) (lf 954855490918711336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094074909) (lf 9371729710346070769708) (lf 4094074909) (lf 4094074909)) (node (lf 6241869899) (lf 9002677715489687502856) (lf 6241869899) (lf 6241869899)) (node (lf 115457138711704186097745982) (lf 1071947978161668134) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12819095695) (lf 1144016570873266234) (lf 12819095695) (lf 12819095695)) (node (lf 1736908) (lf 8043744288718243676218) (lf 1736908) (lf 1736908)) (node (lf 14966972575) (lf 747674511205515276) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 1098987168515063878) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307602444) (lf 8855364976076177129488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 1157555955514064908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 1098956382189010958) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p34268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a486a833121921c02870cfe70fd9437e395872506e20d7c87085b70b76173c30f822518ca1cc486f903aa1c31cac39286190c4216fc2ec90e0991f411c1c647958f2a323c1c650df99a6169c2cf837306e20d9c1af90dea1c3334c2d3859f06e60dc41b3835f01d6003c7fc8c8907e6306486fc04b01262ff4103817105da149c28882e514e227e402a8b06a1bb142c22f50db8e4a15f42da50d98a9205c286bc3370309293686b82fb05ee293286bca49060a29da86ac72109a615942cb50d3a1561f12406c80d02cd1a3e2cf87250d1d43461af859f0309433e271837ca19b165c86486fca197165c83790c990ae201285dc1930a9242ea863c24903760782862c30d2187064c0b750c1966a148a7e5c36906b23f2a85fc6390b8542f63e7838ca17715c42da50b189d6127a619c4430ae242e485885b5077a13ac1bf4bed8e562fb2617cc2f0b8a30ca31ac72b0c6942e62a1854506fd42de3e18354a163110c85885b4966b11a423586410a4d2b361de83ea954b2b34044808715492b365668085166942d6277837ca15342a41aa50b383320762858c3a508451a3e21184290bb6186a345c68b0b721a3a857c63d0d0d42b6170826690231d2c40850ab8e8a20ca406c5970ef6213440347e38a9e1e962a9837e80ef064c2a9807702e11d2642687f487b71d24406859683ff0c1429e85f303fe0f6c3d2880f0fc542a63e0885790b2215a853ced90a1a3b323dac84d0f69429627886a6a147056c850c7ed0ee720b43b94bed889e18d25f4cbed17d20dd284fc24f0622080284ec35b18ab0d5c1014c5398a631541ba47b7906a1eda84dc63d0b8542661888282a12b13bc84a50978baa170a84ac4f306f9424e2a886eea1230ccc173507f8bb241fa847cef30b8a3baa846c7752117205c3cf508987ae0ee27fec3b71ffa07aa843c5d90b9e170a842c7db0fd9420e001815b0d721ddc840c803108941fe2e685c2a0fb1c742b28700a0f7172c2e150798e06172c3485077897a11ba83ac5d90b8541960749064a0e7173476e50718e3a15a4380506f8e3a1c02836c71f0a820d540b387c320d721343bd50698e4618a4833c355104620943e35065891a11b2831c7ed108320b442047f990b21fe23f2c8590fc941867fe83b8a0bf01341f1807aa0bb3ffc3cd505b8b961a322c7c7b50f6e1d0c3a287c30efa0d542c7816697671cac3938725176617e45d750398a1e40e27fbc63f1fed4116822838a8fa7200c3e95059842607b2801c0db002e40bc00390030ee5415e09e810ca05f036c81750558b8a32f2829c17502b51d063a087a2a0a31e84827c0070e7b1cf439d504d87763ff40f64cd599aa0e2a820c795071e323e3a087d48e63323c2ec87270e4a0d9c1af87310c7a40623a9c83f0ea5403680681b8a06312fc0984731991e176439587270e4a40c482086190c3e16e42e6820d0d9e0b4464380270e620a54662473183721e3c39887ab01c2099a820c35f191e1764393872506ce410417386d2a08b1f4c4018792a0830fb48188c8f09f2410428f840f077a03846438027208a32c482690498e621f3c824504d8fd6117c825c47106fd411601385d90e561c9c3928295208a1cc43d5826705a21b3c2dc861b041a06e43c9873d0fa641261c59047873e0dea822c0270f9e0e3c821c4a7195141061af8c8f0bb21c9c39285a70b3e0d9c2918641203140fe3e787310fb20eea818cc8f0bb240c281ed037071d40ee075800ea073129c1c78fd1206f1f3c41f87ea8fb720b43ed5035852a099a818d01b0c7240c2819c3e306fd40c663c85c518e940be0af8158a05b0a542539016a057191c322902984ca405422f502790061fc2812c8170fdd323e64790238c7232f42e28cb4a04308540f4501f874e0e6280ec0e7001d323e647901b8e4e1c94808501985ce1b3a80bc46104ce40563f888030f61404e0118219037140467f286cea01f036c0af801701fd40363c787310f56099a805cfd50f5520f613982648e9f20f43a75009902e1eba803c3b9200b001c3ed9003905a1cca800c04b01513ffe7ea81b496a719bc5a94b4f9fde0eea57ec72b0e4e2d3c57e4ffd8f423fbe40187de994303041d84c8f8e4e1c942de85dd1fca1b4465085a70b3e148c27c85b7191e332c7fe83bb0fbe1cf43d08fef05be31d27fec3ed07e23fe46444ffb87760e3c66acfe90fb1323e65085a70b3e148c0d5835f06e2089c2de87290e4e323c2e28ff319a93fd616f8266991f169c2cf852309f216fc2de85b70e521c9c39282151fea1cc43c787cf10263fec3448ffd1ffe3fcc6474fff804e0fc40dc8603071e19bc6624ffd8b4e167c29185b10b3e03ac25f839d0262109c04f800e9ff716f42db81ab06da0d7c7fb82a29ff312fc1ce4ff78e521c9426086869feb1e6c3ec81e907722d3e39587270bd617cc5a74ca18b4e167c29185bd19361ca439385c519423fce245865c95fb2bf42f38afa9fcb0d7c1b382e69fbb3f7466a4c8f9fca323a7f8c15f00c931360fc8c4c9fdf3f4c6654fed8096003a7f5c7a103d93fa641f87ce9fcf20b43ce4caf993e14346574fe58b8a32227f1c1fb07b22c427f0c5bd1fbf12fc2374fdd8b8a332a7edc5eb0be62ef27ecc1b91faf1e6c7eac83f0f1d3f4e10a81ec9fa3038c2304fcf804e06e27e6ccaf042a317a7e5c1990449) (ReplayFast.packedGroup 6 0x31e2605c35502721f143fac8350ed51d363ae872b0e4a27343a68121001d1d36037875d0e4a1cac4e6874d001d1dee54a854101de2f643bd81368f731f141aa474d8e4a1ca43958bc10e9a19b40918bba8ebb0dcc3ae474d976a06ac39287290e562f040808a23057213843938bc30e36169c1b9836706be039c3fa816f0c862a5434a8541060e20bc418874d0e861ee442582990dc20c7c35582eb17212ed63958725139a1ca45e08bb5001e302c5728121024601bc5dd868b0cda31a463e873121be337c1718b9098171c9439589cd176a003c0808a230fea190c3948bc10572138438d8c0b0e8620c434c4c0b8e4e1c943958bc306ce27345da800f0b4e0dcc073816f152a0c1c2a0810114461fd432180eb0e36167c42586e102961aac2928bbe976b1cac392837306e20d7c0258c0b044a43445a88ae5010a2804034806710662c048158c648feb1c9c392872b17861ca45e085ad0b4e0dcc1b6836701ce03ac142849f02de2d645da87f50c8e30d2869c36d06ce0a0a605c7270e4a1cac5e185a70b3e0d9c1af804b009a302c39882ed0a4e307c5c886b1177d40ae395872506e20d7c0418213044a2d42666d0d306a91a3e39587250b621a3c30f4cb1831a04ec05f87bd8ed620d43ad41018202333208ac7270e4a1cac5e18729178219143238bb5020e2d62080c72b0e4a1c9c5e1872917821c6c06c81150202046408b80eb15ca2a545dd806f0d16134c33682ad065232c463e814b029240ac5c8869521be20ec14c874b0f7933363958725139a003c0258ccd21f62a5287ec21718cd43e6392872b21f1216642c87b8a1f71c94395837321a22b9487cc36706be052487bc2e7172104062d3837306ce04040b74ccd8e4e1c943958bc30e522f042d3837306ce01b4035816f1066298458f81050be62ed43228ccca1eb17cc66650f185721a5409d90ef90721dbe407876ea1db013c00750e98e561c942e782210c35300e6438c9707e232e25ecc30702cd2e9632390e89747165c05d874710152db63c188048ebb012c86847478e8e1d725b5c81d0f0721643c1482b907e20aa5b4c0e50e521c9c39286370d0e1a2432f84a1051a09a45b3c45d202a098a5b2c7290e4a13243434b638f2240241314b21827a039c0964b018e561c9c3928b0116422f0a5b0c50b202d2d56084865c964317ac5904b018e561c942f385f3163d298624e837e94370a8434549f58e961d82426c29120d120ce392872b17461c9c5d288238bc232d23bdc77b109a1da2410c747104502060ae81ef0bd201540408bfc8feb03cc0788a6080df1c943958b690fea2d8421d872916d61c9c5b68833160217a438d823f0c5620843a2876b16ce33343238b5500de286c15c818d09ba0db41b3828b01da04da419c7250e562da43938b6d21de1c943948b6b00de286c15c818d0fea2d8426e872b16d220cc533807513ea091487890ec94cf0dc41b3820a8f331d2c3cc48338e4a01bc50d87f516c200a40198ff313e901be5ec87250e522dac1b8836716ca43d40378107020a2d5453382b31066082a037c7250e562da43938b6d16ce43d466685e716c62d945ec896b0b5a169c24f80eb001e01bc60150f596ce2f64392872916d61c9c5b6836d06ce191c5aa810705092d96392872b16d21c9c5b28b6c9067014c392872b16d21ca45b587f516c213743938b6d0e36439c41985e713ea01d45b14b678e4a1cac5b4872716da1ca465a85e716c62f641b68367093a122c87a83e316ce18e4140865ea1eb1c9461685a706e60d9c5fc817302be299a5ecc7f506f92d965808aed8bd232d255bc5fb19951fd6392872b16d21c9c5b690ef06ee1c943958b690e522dac87a8aed056e2f64014872716da1c6c2d6837306da2d9432284d90a721a6441887430fea32d42f48b011fe627d40188a1b028e03b423e48338e4e1c945b685410e562da421f8245031e1ca45b5871b06e61a6441987450eb6202405d859702f2020c8688ab6a1eb2f6401490f386e20db40f150f18eb61d143b5813897b332d487990f117b143ce392872b16d21c9c5b685e716c617a4580872916d625ac2d6837306e20db41b382b921ea286c0a3820b01ce01bc0074bd997b21c943948b6b16ca13643938b6d0c8a1c6c34c88330e8a1d6c3958b69196a179c5b185e916020dc41b390f3041643b6029807513ea063c87650f5856e0ae4576803f143543ce121824515da00f44fa50f18e4a1cac5b4872716da0ddc877cb630bce32d2876c43f017d43ae122843f0c5543a618086e4a1cf0c1c2a086990dca439641890e3909a212a7f9c5b106e60dc403a80d699bb191426c85390d3211ec3a4883098f318ec7f947718e961dc25b3cc9719921c942d3859f0a4232a42858b66989733741708c788c432ff40fb8c4a8c3f18842db861e98071c941b385a706e605cc5338c0302be30d286fc36706be1cc417550c999960854632501785c22f2607290168e03326c66590df0b4e167c6558bc921921c0286ac4610fdf001c3f788170e6d432639587270e4a169c2cf85d90c3216e429186cc97931cac393872509f2142c66985d90c3216e436647398b961862380ccd30a421c0239ac5cd07391c063558bc90e561ca4392871b06ce0d7c17682e501c607b45c68b89170e2dbc3ce879f0ad210cc29e87350e721fb43ba8fd102b6)) (q (ReplayFast.packedGroup 6 0x3f8e1d985a70b3e149c2d883eb180e334c7f181fb1606055455050fb8766169c2cf852706ce0dcc0b885b107d61cac39390f521f60b9428890ff970e29c45c5808113f143ee1d985a70b3e149c39390f98a2243de58386af163943d660383d919a52b562db87270b721c941b3835f20320ecc6168ad4981b16e42db87270e4a0d9c1af901914ce012c60683b315ab169c2cf836706be0bb42938c1f15aa0b942888b74a1e741840f550d38766169c2cf852707720edc640902ba056419e2fe85fb016540ae39587430bee2cbc0a78a549903144466c4c7985ca3362606c3b306e20d9c616804b040d2ebe1d8837a95af021c0448aa895ab1c941b8835f1836307c1f88511181a17542e8822d183a1bcc05985fb16991d7660385b10b4e0fac66983d90eb92a9e395872515ae2b542fc8aa6973b1ab45ce49ff97422e7c2f48b108ebb20cc3958727173601a62fb8b0f0bd22e72033c75d0e561c9c59e8ad5175e02144ff806900ce2e6c2f98b14985b16dc2d8859f17d2173421149fb954a27ea5f4c72b0e4a0dc41af861f0c32173c1124bd9831603c415a813a8ca319442e148198c020edc7f7881896a715cc38c4b458af2132a593cb2716a62d125e6c45304b203525e1c4490a8a16d2314c7230c512f0622880d2977708e43134173832605ca5dac251040d2ec618386e2972f16642ce83ea972b13942bb84430b692e460c4842f01162db62cb8b6d02f92d6626a813696a3062c181805502cd2c7e1b28363089a01cc06b4af38e3e14e432686e495cb09cc13b8e5095c701341e74acb997208546314a978b62169c1b88367040e0fac3104a95842241a23cac795036d2a4e24f837c8faf31cc393872506ce0d7c17382df17291d863b087cd0fad29e6413875f901e1d7a52bc245087e02ea527c1f9188d28062a08bd914021b92520c4bf0255288e1d3837a9403214c3c0c80f0f0127ae31b85c293bf1754631484b8ef62a4c53c815514811dee3bd8acb02962e323e2c0b30e4e1c9454b8a9314f21ac42f38cd28f1b0b9416f8c808e971d2c3c6462190662c0431047c3856e419c3154797874e01123bdc14f02922b8a3a1c7250e86295a3a6c2e503d51d162e686188e871c945a6814f16651c6e1728b328c431c941b8836717fa081c08cc11913be017c4f5411980ae0164527410198c6331414a8c7281671cac39285a706e60d9c08080b302e22a5208ac3070a821b8487286948173213c3a287f708f902d61b38371040220cc580862081670404395872506e20db41b3835f04162c7c05980b503f22fa205ac0b30e4a1cac080836706e2082c05a40b38e4a1cac059874310961c9c5e183070a821ca45e0871b174a1b945ac864321a502de02f8bfc816b07ec58f40b38e4a1cac0c581010e522f042d8837306e21da40598a2309c20ae409c802901ae2804018877a81670404392872b0b620dcc1b880b31402035c09e80b681671c94394872b17821d345dd84d301662d6440387850e4e2f0c2a0818b02021c6c3cb811506920adc1568af300de1f1408d813d15ca159c2cb817d017202d45e6411590621c9439580b316b21ca45e0874d1776134c3cb87c30e4e2f0c183818b0e360d9c1af83550232045434a866d00de046c572832321ed04663e1818b0e4e1c943958bc3060e1c6c418879706aa201c3e2837306da16b40a380af0e4a1ca43958bc109a6273438d8367008a2d440078119050a190c34a4b518e4a1ca43958bc109a61c9c5e1854103161c6c2d8859f17222b942b3832d0b2e2d4421c843510662ec405083c1074e108a5c8c72b0e4a167c1b9811b00de0c7c1938b9116a2027486b47c586e60db42d6814700521c94394872b1782134c40387590e4e2f0c2a0818b0e3600fc5cb843d0b2e02f42b3808321a22b923cbc72b0e4a0db41b3824115e60a0409e90f28e9b1c9439587c30e4e2f0c183818b02021ca45e0871b0b620dcc1b8811d023e2b9403782ad06520d543a6813d01ae2804120877ba1e62bca3a6c101016f30b40af8bf881671f0c3c287690e4e1c943958bc3060e062c080872917821c6c2d8837306e20acc0b78a230e9a16142698bbb023a047c572806f06520d540be808301a6280405b872b0e4a0d2c059817d023a2b9205bc7250e561ca45e0874d09ba2e5c2698bbb0b0a1da40b78a2305661f0c3c2872717860c1c0c581010e36047408f8ae500de0ca41aa817d048202dc579803f17991d36392872b0e522f0415987271786191c418871b0d31046639287290e562f0408c8117177619b4037416f8566062c27080ef026d040639387250e562f0c3948bc100a60404511818d09c20ae43a68b590ef6169c1b9836702de1c9439589cd203a1c9c392872b17861ca45e0874d16b2191c035806d163e20cc53090f48ed720943cb474d976a1c943958af306da0d9c14080ed0e4a1cac3a68ae50e522f040808a23057213840c689cd0e4e2f0c38d836706be039c09b800f0ed61d1417387c517220bec1918355048208ec5008067163d2ed6392872b0e9a2b945da87291782040451182b909c206343938bc30e360db463c80ed2056426458f830501ce04dc094876b03761d145a887c5065a08cc1aa502b98f22984392872b02022734073800f00da12740864c798e4a1cac3a68ae50b4e0dcc1b3816f21f22a5261ac7290e4e) (ReplayFast.packedGroup 6 0x167c293836706be0bb40f78cc905ca07ac3d088030fbe01a4869807706e501a605b872b0e4e1c941da8b8d170e2e2c2fe85e71995019e64b85a706ce0d7c17685cd185a083439587250c3e0fb4033806901020f5c2cf85270e4e33243c68ffd0a222e1c5768b8a86e71c9c4198b730d5a2dba040c0510b6216b41bd8ca100f901a6106872b0e4a187c1f681ef01020f5c3c68068810307bc106872b0e4a187c1f685cd0b9e1e340408c9703d61e8440187df016f14441dd4081992231b401381eb20921e6a033c20d0e561c9430f8067185901a67fe8c9680cf169c1b3837302e2167c293835f05da1cac39385b106e2081c1f5806700d2079404080b70d5a0f145c78b730bd6326a05bc72b14e22e1c5b785eb016d0f163938ab70d5a2dca040cc0703f6334a034c5b10b4e0fac2cf85270e4e01a45838b0b16062adc3568ca480d316c42d383eb06ce0dcc0b8859f0a4e01a44fe82e5194901a6588814f1495019e2d885a707d60d9c1b981710b3e149c1af82ed0e4a2a5c41987c501321dea028c5b90b6e1cac393872506e616c42d3859f06e20d9c1af8069010629ec11580510d9e1b3486b8067009a0f241e280d302e2081c310808114f632e2033c067192d024e39287d7169a1ac4599405186e201a4041835f14f608ac395872706e616c42d3859f06ce0bb45418051009a034c0b8874308520f041e485d50c42024c53382170f1a27b23a1c5a706ce0dcc026817101060dc42d880d306be0bb4868822b0e561c9c4f483c513e6085c5538743016a27c45298b2b13ee015460349f38b4e0d9c1b9817118f21d745248a9f02962c1a4f4c5a706ce0dcc0b8808306e216c4069835f05da4344115872b0e4e18840498081842e02d44f48b3d167e27c40408a5293d317dc4f98087155502d657d85f715ed024e2d3836706e605c463c8bff0eba2c0c524805713d10146541836706be0bb41b88069010629ec11580670126327c65280511936085c05a82e515fa01b45944a8380d2020c1b88367153a2a0c0494a9d86ce0dc45418a9c82331c9c66c8c7902312a9e3a1872b205617dc5a44a9d86ce0d7c176837100d2020c53d822b00ce327c028806b01692a0e026820694f701a404185b90b6e1cac393872506e616c42d3837106ce0d7c2e78c2d17d2185402683c10792034c0b886cd040e0bb43108a6714f6084c54189ed965e2944598808113d92a0e0348083185a1c9c2db8be907921c942dc86cd0f1929ee5f781fb18c9299e1b9808321a2299c1098af9153a055457a4a678e4e299c63649f783ca1abc59f406786e201a4041835f076630b411589f70b7216dc393872500a229ec39886cf0d9a0b4427c8a8307761f7c40187a103d607b410b8ccb0bca019a541c3f707e6319c2ea8c8a94f70dc4041835f04560ecc2d3859f06ce0bb42938a7b15062cac5ba821719012a0e1d985a70b3e149c1b9808321a20fdc6408ac301162cb253dc3b30b4e167c29383730106434463c821707ee2a9c0aa8b3a94d316c42cf85cf0baa1082034ca69009e01a44fb8c9694d301a44fb85b90b6e1c9c39283730b62169c1b8836706be303c02683c10792034c5f081710d9a081c60c8c1f05da18840fd8a6785ca43dc3568b0a93ef16c42d3859f0766024c0258095013e02844fb842107220fac1bd49f78b7216dc39387250b9e299c4fb87310d9e1b345f78c6505a213e452ac3d903f643ca4fbc3b30b4e0d9c1b98171152e16c41f5872b0e4e167c1af82ed0a4e295453d8a83156e27dc5348b7101022dca55bc51121e92a0e395872721fd29ee52a85b10766169c1f5872703ca27f459b86af1fc529561d985a70b3e149c3938a5521f243d252ac3b30b4e167c29385b107d644047f149fd85ca43d2049c5b10b3e30b42134069812601a40278c96816b329417285a70b3e149c39380b50de6328c2e98c5b042a046659686ad166102d639280b30e8617ec5bd4069812616e42db872b0e4e1c941b985b10b4e0dc41b3835f17d208ac60d8c0f009a034c5f08171016a30640fd811913fa1b341e2862100d22c4a4fec72506ce0d7c60f82ed05ca2bd458685fd16090466395872502322bf42fe85f9162902d61b3804d06e2081a049c5b90b6e1cac39387250b62169c1d98c0d15aa012c1f58a7b01261b3c36682d109f202d441983b90fbe200c3d081eb03da1d742fe85f917351d765ff81fb199502d62d3836706e605c41b8835f13fa02d41068227209a17541f88bf307b2322205ac72b13fa0ecc3ae80b51506413457e85f717fa017c52a4a838e5617f42fc8bb3150617cc05b40b58b62169c1f580b48ebb1cac0f587a110061f7c1dd875d0bee17f457d49fd97fe0f64665475d8e4a02cc5808ab715fd024e53d85a706ce0dcc02581710b620ecc1f5859f06be0bb42938ba1173232043ae902b012602744fe475d8e4e16c41d985a707d620cc5ce875c973320cc3958b9f16de2e642fb8c7897430ecc2d3859f0a4e0d9c1b981710e561c9487a82e50a222dd45c38a71171a2c1c2fb805f17fd29ee02585b70e561c9c2dc87250b9e187c1068093013a27f439886cf0d9a2fbc63282d109f20f6483081ec93fb0ecc2d3836706e605c454b85b107d61c9c2cf835f05da149c87d8fe3220227f435686b316e527f63958727173e29ec5d0808113f9440658186b31621))) (q (q (ReplayFast.packedGroup 6 0x2f3203bc31700ed1f7e1338b0d03d51f2e1aa859710221f2a0d9c1b30f5e3b0a3e0c5c71f0d1ebe2e38f8c836706cc3c7cf4d0b8e3a9239dc7c106a906ce0d987df1f460a54072873b1f6a1fc441f878f03721ebc0118e208fe31e6c3d581e9034a098a3d7c1b91f9e007c7ba8b051a711cee7da821301ca388414a8b2705be099c3d887af1006205c39d87f10f3e2adc0f58471034e001c013801f06fa3dd41d38d3896530d543e687ca964f1284253879d1ee91f7e14a8ee51da203943ef8b2585be2c8e13381ed161b422c3d747df842637743ef850d052a0b7c5e447df8942129c75b879d8b9a10741ce47978096030403e41b3852a171c76780e50f3a2c040fd8d730f2e200c3c987b10366079481a479781ca14343ef41b383723f3c0d98023003e3ad40e38ddb1a1a03043cb479d81ca1e7441687ad16170b7c81a4b058b9a107480f4b0185be07aa3efc7f10fbe2bf61dc8afb88be10ae1eb904a800b129c285842b000a0eec57cd08508c110ae253850b1ff51096072902c845f10ac2ce8424845308a41ad822e95ef18ec2e14aed85c61aea3cac0270f292ade072845c953b0a8434448438c6e3f723e7c6410b851d560128ffa8e6f1aec84087de81271cdc0034081810201a4393872501251c06287845e8233143c230406f90061d52033c50f1fa1014603380830b62167c1b8836706be01442e785d5085208ac3e782e9023201442e78067042e32e2028c05100ce020c1b8836d06be08943e7806f0b9a174425f8aed0e0101be1b3835f05d2019c0378aed0b3e16c4041842906e2089408cc78d153a2caa037c37106be019c04182250e561c941b685cb0c3e04646318ab7190e040415183ed0c2a1284037411986e20d7c0338083044a1cac39285cb0c3e30b46348c7d1fca210c1098cdf05c20462399c733000d2b561f183d0952f30d465e47ff8fce20943ff484380a216e42db87270e4a147c36643c9902e210a028c06701060dc41af83c90b9a17542e8822d00a212845768a9700de331254bc3c90ba217541b6835f05451c063808cc480a3019c1e485d50b9a2bb402885b90b6e1c9c39285a70b3e2a5c1ca8c6319722bdc1fb8c9707aa437c56a4af78ba233142e68cb90baa318c033808306be0dc4116872515ed2a5e03380830baa0d7c1b885cd045a17443928b4718c632e454b8cc495ef2d0454bc6f30e623322380c2a300dd0f261e485d3154e167c2d385b70b62019c04183c90b9e10a402885ad0ba6132c1b8835f04561c0454b83d50e4a16e43938fe515ab1b3c29247018b9e1c0465c4a9d990e0fe465c43c98b7216dc393872506ce0d7c80c836706be0ba403383c90b962bb40418371045a167c2d8842900a216dc2d3878d0a4a2cac1ea8a968793175c1af836d054616b42cf84cb00ce020c2dc85b70e4e1c941b88225185a2fa47f286cf07922a7456a821300de04641708c7c87931c942dc85b70e4e3f94367835f06da0a8c2d6859f09961ca439285a70b3e1e342928b8517022d6c1e4866b19bd2a766488a9d19bd2b5656a8c68954f321c8218cc4952f2a9c54b8c8a95eb1cac3938b3d0bd22cfa576c21321f92b5662c84a718bd2ade1098c6285db0d7c1b382ec95570e3c7f4879a954f0fdc1fc8c82953b129c6594a9787e6327a541c5a70b3e149a53dc6f314d3143c5c64a678e561c9c0598bbd0d5e2e1a529c027208a3f3a1e4c7270e4a0f240348b850d5a2e0a4fed005077527de3eb89f38bc202ca4efc0b7192d0f26393872507922dfa39ec0070e7a1e4a30ac0270c291c0639587250e022ce2411c1f703d5019e03387cf8e4a16e42db872720211e8e35d906308c10dce833872b0e4a2ddc2fc8b7a80cf019c1b985d31992331465c86f30e3702cc41187d68d171e8c35d87bf108d0dce1b3835f05da019c39587290e4a0dc4113871b0ba2332465c8acb18c6321c17281ed13be009c5998b2f0f360a342fb883f0d161f3c1b9471b86e20d7c033822706ce0bb4664872519722b2c66286f30e3527b61c787c5800e1f3c41f872e82330d7c1b682a30e561c9c3928b3316622cbc59186ad165a0ef459485e70231019e03387c5182927a641f90bc93bf3324643802705ca3f640f647c58b6e014420b87c507a9204e17084a717911f162d3859f0a4a01442dd903a8ef71c9c3928b41167e1abc356904c8c071bcc30147438b76003a037c7290e4a01ba380cba90bf22e9a037cb2700de19ac3348b2480df1c943948b2700de19b45a34621907e204a30ad04103710f265db86af17710dce250838e82333194667829518e901a635986b10fad019e0338068812702045d686af175501a666480690b4e167c293836706be0bb41b883730baa1744113809302320f163798cc486e7332403485a70b3e149c1b3835f05da16c421082e518060202034c5cf0b9617340348ca518b6328c64182e5004e07b43cd883f0f1e06e414a8c6e80d3169c2cf8527199217d41b3835f05da1cac39382e503da1e8440187df0a222cb482683b9170e2e2c30a83d70bce1c02033c36706be0bb403380690b4e167c2938ca5193e0b9410a906718b629a4040406980ce169c2cf852706ce0d7c17685b100d233241728373042a419c04089df08410dce3958727199632045838b870bd22e2a040c7270e4a2dd45bd86ad16f101a6033820d0b4e) (ReplayFast.packedGroup 6 0x1b9c32e481b9886311c1f68409076e41843ee80d920123fd475246659bb63fb46b946019e2e171c0d985f10cca3a4c10a8ddb01d6310c6238ff71fc617143208fdd1fda3f946b987e103f6327a2f8c3d71fee0dfa2f2c5e50bc617c430081e90e82206a0d9cbc1036619045dd8199210d41b68048092a0c31904236846b095e3372825c4070c412d3636a86cf067e2d32824c6d70d9a411618786eea0870c543774fd985821a920d9cbbb0366171c76985d90b9e06640d98fd8a0570fcc5c0501f83d6322658682649777171c5dd8c89203e3c5a7f1c641001a3f8a80fc6411d6a3fdc815901f09f241061dc903b87ae0dfa80fd011203e1f42816d009161540ae3ee901fa0122c2c752501188ce12841be839f18d13fee0708b989fc70df41bf846d08d613947f14ff78b8a122c76f4f178b8e3c5a5c0cb8107152c2e0708b0a9fcb11b41bc84f921113f8e28d8bc29777171c5dd8c889fc3122c1be4bbb9e2e17148398edd0e6219042ec85c3001a3f741cc839b06f60df42038419095e152c2458bba9fbb19041d283a31dbe310c2458cdd08d93f6685f8f8d8b8a3b5278bc1b31d9d337e27c84a11901337628a851b0b69336600685c299a71b5437783570e31322e245837e990319042374bb7818601e240cc1fb1ad519961fb82170bc9116e22286328367171c0d988191752171c5db81b310320f5c2e28edf1d6a0dec1bf839f08e212746408e3f0fa2037c64541b38cca2ea433281b3176e171c1ec83d70baa116c5118d73041a085c0e081c51bb60af40f1804b04aa093c03e4665836617545db85c70cce12841ce839b07da110c1d28cd3076e1f7480485c50bca311c6218edf041a085c0e081c51bb60af4146841b0d4e3a942da80e504c61b9c24b82690cc9334e0d983d70baa12841ce83ed06fe14340718471198b0eec659d08508bd2ede5db81b2994b176485f4ca386361b525d6c50d17591b4e03787a083731fbc22e41b3836632242e38bc103721b4a650c24b044d06e60dc8819894e3ad22f2c3b710321f842f28c9f8e8207a2648c3a706f906e60dc86d3842a116c5d4462187460e6222dc3d70be2178c0f4879b0f421884813845b0c011b4636985bd0da106e610a81b9192207b464dc2df1d4932463d08fef0bff14341dc41b9842a0f5c2f885e3144607a4686879b003e3f5431081b90cde17fa647c21703d1322e812845c9913171c7494c8388820dea640c3f1070d31f614a8b2298f31e2c1aa4c6f87da05d40564c6d8426008c0dc4c69804e0e32633c7e70b2d31962e28e9898bf0df41bd84e30a9616d262dc4e70d49316609e8046985b09cc1314c1f8546306e15f812a836706cc5c14c1988ba303e1cf8c0788e20df25d5c0271756301a606c017209d301e2868b6507721fac1eb8fe9191d06ce2fa83b308ae06ca5ffc21303d1116e1da837f08e2116a55bc37b06fe0e7c238838d206e2ada5fec50d07752fce00e904e97df413c3d8826297d3004c39f4be18bb2173c0cc90be97b3155418d8172906320c487186e0979b0fa41bf4bb7976e2f062e38edc977b111412b86349777313c2da4bb78bb2173c0cc85c7176d2ee614681c4976f17142e186391dbd2ece1dd8bb189420fb41ce4bad87762eae8428b64975314345b2908507712e9e11081c0974b0c643774ba181ca11dc13a8b66973f14345b282df0fda2f247f3828d03da08340e24b9d8c721b9c36a4b9b803a02c400887330ea2018a5b7c0e516dd2e6616f87de97230cb45c84b8587b621825c1cb5b1d252e061db8b7b873e0f5c1bd4b7793d21cba5bac3a700852dbe28682df0776099c3d987e096cb14347e84b5b8b8e3c5a5acc03b01a928061eb8a60906b151429247c384861f0a406c18b1019045638f8114905b062c50048258e3e439a40bc72121e1163e0c5858e901f062c836480b8e3e3372404c4db17b1201e3918bba900706345ac47cd8e3e2ec23dfc72117491a6639086988d2f1c8434b41678316059a37ec71d0df91bfe38e86fe8df31c7437c46fb8e3a1bea34ac7210d291b7e38f86de817f063c05f40bb831e02ea312c7230c4918ae391862a8277063409d4135831a04d209bc18d026d04e60c681388dc31c7c37046e58e3e1b92371c71f0dc5189e39186268f531f343d4478b901e1e2a39fc7bf0e7d1ece3df87b28ef31efc3bc477790061dda3b2c8030ec91f9e41287e68f4f20943d347fd906a1ff23fbc8350fed1dd640b87748ec7205c3b14751905a1d422cbc80b0b2d201640485968f93201c2cb47c7900a165a1aac7c906a91cb63e38354800f1cb4003473f8e7e001a397c72f000d2d4e39580510e4a186205ec18f017905f60c4817c969b1c945a94b498e5242925a3c19717812bce1808af294af063c52b4b418e4643aa347c0510d1d2cee0288b649673064c86c4b378322435a593c72721252c16161909881af065c06b40d1832e034206ac19701a9034e0cb80d282db064c0b6416b832605aa0b8c19302e120fe0288ff68c671cac31946318e5618c2317c72b0c5d051e0ca8146838306640e046ef8e4e1bba354c7290d51070e0cc81c2838b06640e247198e4a1c62353c7290d4d1a9639486a48d471ca4351481181d63f820c2c19103091c5e39287168e2b1c9438a47138e4a1c4a388c7250e211bb639386ec8dd71c9c37547f1832e)) (q (ReplayFast.packedGroup 6 0x8547e68b6918ad040620883d481030404393872506ce0d7c4fb89df15ea32d40408c970b4e167c1b8836d06ce0d7c00785b10096081c36583d914460dfc2d6852317ea14343b045ad810201442d6836d097e3fe4246809f028e04aa365c08100a22bd400785b11532170c1b883670096081c8848cb513be20cc7fc8811013e1b2c525483381022bd400785b115322cec565837106ce012c1038cb513be20cc64b872b0b4e167c2918761195e2a7c0fd8a96953f2a845894a998e4e1c942d3859f06ce0d7c54c45b1959616c254bcc97196a06cc6024a8383f607a22d8c08100a216c42cf84271ff20d7c39387250b4e0d9c54b49df95ea1c9c392836706be2a0c54f89f713bd2a8e48489050bd223ba54fc0810b62325c65a80510b3e109c551839d099206cc60e4a838b62169c1f58081150643e42e08a9e954702042d88c97196a01442cf842715460e7426481b319ad2bd639387250b4e167c1b3835f01d62a5a578c56d06624332567c3310dfd2a8e1fb8af4954317dc2fc8664953f16c42cf8fed1596109a53fc56d06621f2a53ec28d09422e82525c72b0e4e292c53e911116e129f6395872714fe17a4567814914f9292e5818a4b02922a82512ca251546053c54f4acb81021c9c39285a70b3e0d9c1af90f91533190454bc2e70a461b42527c4630a4527de2df85c1203104060808cc893bf16c42d38fed07d520ce88a88328ec31cac393876116222c742f38b1a8ec307bc39587271fb61d8241bc2b909c21a5c3bdc6290e63208441b4101996a415461a81008a430f144fb41019952325c2858cb50b4e1aac2cf85210e4e0d9c1af82eb18e60b8c39840b590823f9c0f585f30d710206028872b0e521c9404081ab190e32d40138101041a2b2c30d861f0b7a0fb405a87d91fd20e3c2508687154e171454b40b58e5604041068725010206ac565861f07da02d44ef4101816a332404081ab192e16c42cf837106be0404210822718061dea080c081190e009c64b8a4f0f361e840808fe91fde16f45a983ed1701293e05a8a1b199104060d580510e521c943cd8fd51f9e0a34344810094370b940f6473197161784533468f8c5229e405e40b58e6202060408c63149e16c42cf8421084643a42ec8cc9192e06641f680b50d1e3ff41708c728d1f32d464b83d91fda2fe205ac5b10b3e108421190e90bb2332411080d900a2071414690eb18e5020664b8c630332293c54c868f001202045418cb915e202d410681e90cca1e6c1eb8fe906f60e7c50d40b58b6216b41b380a9016a2ed40608ff3175d2bc665c8cb506e20d7c60a822b042e2cf2541c5d916a502066648a8305da0202347ca99149e066465a8c970e561c9c2d885a706e20d9c1018b17162a179c587866507d6083458c8fed0d1e32e254ccc87192e1cac3928c0307e6187c1108c1493cf2a64578808713cd2cfe246837e967b1cac3938b3f0cca179c59e511b89920a8a88ccb8b02922a424ffc51105ca41323b0c72b0e4e27fa1d0c7610741445e8558804953b014439487251539293e5278cb4a22b02cc2f387d6a2271bcc3d146d38da6023a595c37316552b560268ad4a22317ac2f48b72a21f00cc6584af58b620dc41af822b0b3e109c887821715e944361cf910ca21f0f5c10b8664a21b0fcc0128cd599aa0eda87cc0510bb243e4028872b0e4a176430c80510e561c941b8835f083a1764885c2250c3544262d38367009605c2883c1db0089286e64387290e4a0dc41af8227070e003c25080eb14362a9a4efc9df199140a607290288ccb19941db510580a21cac392837106be089c11284170c31440e028872b0e4a103c30c468b8d1607b2880c3c90f3d43fe10c8023036943f6482890b0bf223c287dc93f0bee24e287cc1990b852cbe3938a670bf22cbc59650f7a1c61f2287acb4114f2295a597c5f9165d2d2e5a787a0965f1abc5a54b2b96561cac3928b330bee2cba1e2c3c5199102d639587250169419e7f381ec95ff208442f40b5963202d457f4b19a0ce1cac3928b150bf22c62878c7e710bd43ae17087dea1cf185c38c50df85821a9a86cc16d02e20c4c08750d78b46166c27784e92181434e2a7830d02e143462a18526a17b028c8524ad1849a18ca53fcad1029229fa854c229045609240e150a58682061284cc03f0592051a849c3a506f91f163e2838a98fb038463e508b8676422615f82a2a10f02b405390858496035a5dcc20d177117961f885e498fb0b7c63e50818baa0712839c3f7042e1792621c0e518854186370902ba1c642da7fbd05103d53f9619b82e69fc70b7c7a74fdd86120b9a78bc35b05cd2fde2e6839897eb2fdc5fa8374993f18e464dc65b0da931a682881e8988f007c8274c43852a098a61ec44b0c6930ee1d381e0981b036c6064be9804a40aa5d5c4a717552f062538c689777037c40d4b49888a0e6240dc01f17d1180685486fe8be3187412c80a8836718042e381b30be22d242f24665993e1f822f8cf1701d606cc2e38f170c02085410b85f10b8a19940fd881b16930fc475a481b99363ff2332c81b0332199240dcdd1187a30ec6b48e991fda122c7f146018c02175478b81b3103617941f68ff8903718042ea8f170b8e06cc333820d042e07040e2828d057a17c42e286411fee376c6238c431dbe206c1cc839d074a0e8c5a484b90b6a) (q (ReplayFast.packedGroup 6 0x64c42582ed203629c45c58307158615b4198819713f21c742d9836f0bea18cc5c385f9048a10fc831836ca0f71e0c0be5063832a28740cb89f903222b0c0c3836f06ba089c115808320462d740dd8aef00620ad4830c0bd20ab1d1c3965023855631e663c817c85db06440c986b30d5e0bb280dc19103261ab4059c0b31591406610a8c7c9ffb0f8c56a83d316a60bbc1bd4ff385c6144405b86f30e6d3f6e65a80270faa0e2a7e6c35f08bd37d606d80e31c792e761a18613045a174c38c472b8a8a2e722a4c5490e5533763b9815699af0b1408384ef028d31ee63d827318a1333e02380d499970b1c32c86a89993038439f4cc58922125c1444cbd81ca435265cc73514262fda65ac0270e7d32be1508ad099570e6c221839c99530c6412382008da71b4c0f641198232143c8514c9987a611041ea4c97874e0e6a643c7ad0fda099422f826908e2044263bc205122d31d62c0871498e70f8c1e74c638bba4122408c4410c820f0c3208c81102211b262fc5db07a9315e06f850b189b117c83186b898971534620c55106fd30d61b5819106ba0654094911b025530ce3818738983b065c0c880a6982f065c0ca8040982b065c0c88c058822029a601cc090b8e305a520c191032a03ac5204bf99882171c64c4bc38fea1ee25dec3070dc12ed68368266949f0b0c15d81c28413150c2b78a4e840b08141b18208975b00941f989ec974f011c02084e508a20a225d0c245087e18a25cac3410b02182438c4b93857213843dec1390f7a02f25c7c4e509952e06042832d02f92de615e90c696e70ae434a470181c61c025b8c3e306f52da627584e307352d7e19f85790d061c625a9c04f08220f425a4caeb169218ca305c24d0c162bac41f4b3d8b9e2e9a59dc5db082e0f42599c29d03891bae22880d48a8f1bac37785990a8e1c6436b4b2f965e2ccc1fb83f91e492cce79d83f31e592cc61a2858103091e362e7878c965f37f46f983f11be92cae31a861a963b15cc3648714963713c458cc4ed06f92a761a18a9c962f1b4436b86390ddd2c5619f8714962718643118b11849a18d2587c4e5219d2c26178857706fa138c1444a138ade284a581c50b19892bd687b86e095d7113c3194ad18b9e08840e24acb8a161182553c441084d2a8601c8146953f15f438b4a9d8afa439a54cc2c902512a5e238866094d315c42bb846e94cf129c5d64a4b8a3e3202521c453143f09643194a1389ca0dc2507c3e1074a0a224f9c57f0b02188a4efc24f06160a1a4eac5110d75169e2e885a69087065c0c88195143e27540438a0e8c1711143058ad0907f17541cc4833889e18ba408c4e30faf15dc14447bb8b961c0c343478d8c36188c5de81c08ec3147c1e9475d809603043cb807b0e570c5c86147298bd21b2a2c9c58d0b22164c357832520c11c9e07584c10c7e11aa392c2cb0d5107463cc8b290522074238dc0ef10051bde18f82a7216d1bd615986470d291b2e11f86268bc715e42f14653824e02aa2f1c33f0d061c522f0c3190dd916f627a82cd028d16d612c80d68b631394279812c8b5b42fc37745a789920e722cfc4f50d5114865098aeb01e2290a1e5c653062a170c2ec86ec878b18f483d43c38a8a152c236437580fe01ec12880d480a3014462f437380a233721b8c05117850bc60288b9485df0144619429980a242ea144c0510b690a1e028837481030bbc1ab82f080d30a241b0828680a30144811808100a2177480d40518f1a020403485bd0532440c643808100d216f414c8b53082e305465a80690b7a1cac39280510532186c1068b5307da0204881802503da1e6c7f4838f0b8a32f431b8c35154d0d9e012838a85330a6438d435f89f20fb41ea4299996a0d9c1af82e919920dcc14c86af01021cac1b883670bde17b45848b7107c6081a1b9c5e1053301a41b982990c6e1714625429999920f0c37b86f506ce0d7c1b982e90e561c9c1b88b8f0bf217dc5988b79044e08ac0d5808301462b2415087270e522e4c3338b5f055a0a640be878b0f750f0e034884306e70f1465c42eda2322b82059c14b14ed01a604080510e561c9403485db0c36170c0cc910480d301a466480b305da31d4170837301d6332439285a70b3e32ac2928a6886e701a46648ccb01660bb463a82e100a200342e180d90e521c943798ccf0d120a3413387ad1fce07b4040872b0e4e0dcc2fc83c7171e1ab453340b3816601a46658cc901020dc41b3835f18ea0ba41708b2b044e08ac1dfc19921d902ce0348cc9010201441b3835f18ea0ba417080b30332170c1e5800e86db2cc459986ad165902ce665808100a21c9c392837106be089c8648b33125a2cc435685c3078e2cba034c06919920144393872506e20d9c1af82e901660db42e182031226249c357892486db01a404085db197102ce040872b0e4e0db42ed8c7705c21d740598b8f07c64442059c0810e5617a42f980b316e21ab41e18a6686db0204028872b0e4a170c0cc91050c363132034ccc900a21cac393837106ce0d7c1b68069077e170c10182e9122625e42f4897c877f33241b683bf0d5a27ca1dfc7d719920db403480810e561c9c1b3835f05d22e3c2fb8b79077e178c5b9436d8b8a148465e872906ce0d7c17485f50e4e169c2cf83710cba11c454e8227107e0db4292878d16590db641f85f500a2) (ReplayFast.packedGroup 6 0xc40f18aee82f3065450e819713f206445618177065a0ca45c98b2d16ba00a40188b7915dd058e0bc843f048a1f2c1aa81630ede04da0bcc24502f605e41aa875f0ede0b72145c2ed0416065450e8193032e27e40c88ac305aa16bc2c6828b056a0aac1588aef16ba2d5c83186dd170e212c21f856d0e4a065450e819314e2064456181870c86196432b8b7d223214ec26d8af485db082c4bb819115860b540c983650b6616a41b787230e3a1c7c5e58b871096446435e86330c0a16b2145c20b0b2216341458195143a064c538819713f2064456182d50b5e0dac0c38355216e1dbc87182f915de00c44048b7d05da1aa217cc20b0b22163414582d505f116460c88ac303260cc4194884b0dba2d722c6c193041629c40c88ac306ca16a417f830716ae2a3c88c42f9832a28740c98a7103222b0c2d7818706aa42dc3b790e30e4a0bb45be84db01e204da176c6430caa44642a086e08517065c4fc824520c62e1a105c2d5032e06440c3819314220bb40a482f913ca082c2c285910b1a136c26a84e115b22b6c56f828b0a12212c42c89dd0f722ca24eec5af03220ad41588a9b1562196439248598b5e0dac0c8886310aa1bf433386a50c86195452345098b5e0dac1a4c6750d4d0a2e0c88193063e0c9455a86dd1095082e0c882ed0292065c4f282f914220b541b5818703260d941a48a9b0062090415a85091096277456e8723087e216418f8ab50dba2b7c1058cb1017e03b4077875b156242ac34c86430515082e0c8819306ca0dbc02980550416289242cc2b5048200c41aa88590ebe281a4eec197032227940c385b306de18cc3038a3915a602ac554843515ae0c845e290608a13284415a8197032205244f2824100620be40c385b306de1c74192885916520d540af88630ebe02fc2c3843f0dfe2b742fa8632869306441768149032e279450882d5030e064c1b285a913ba14241a482ab05720ac455a8adf1562418c56e843f0dba212c54686670cf62b6c2b286fd10c20f6c5c28a8f8cae1bba546c5af06d61a9a36ec5af06d619dc353450985da05240c8850906420c7c55486dd15692a1e1b5835d054529d61b7835d044d28e62d9836f0c1218ca284c2ed0292065c0c889e50a121ee612287b88a130bb40a489dd03220be416a85af030e2ca442a8509156228e456f87250c86195c5c28a478dc22b8251cc2ed029206440c389dd05f2418c56e8b2910aa20ec1b285a914721bbc321869894730bb417c814905aa06440c98b8515c21f3437086470bd2190c5588b051449281e0af80be93bb064439187b9a0c62b72284c19105da05242d9836f0a121c8c31a8adc8a130bb450880ef05f2061c3dc87f5026d0bb6508836b032e06440c3819306ca16a41b781951472277419182ed15221bbc28486570caa297c0898a8705ea0ac407984db178e21645239063151a09143dc87f5027600a40f14859806209045e1813a8a1316a41b2819305da2a44377819114720c8c50885b306de2a3c31a8a8d0a120b4e1698c708a13064c0cb89dd048a138415c87210c86061c28446dd86d60dbc0dd81da8a132ca441d869885db06440c98a390646284417d82ed151e1b6415c84e10a121b4438f8193032e27742d081870b660dbc1ae8635151a091421f8b2910761a5c83486670bea1c62284c2d5198d0bb636c82d505da14063688cc685db1b642d785a106d60d7417687190e2a1a942ec86390da90bb60c881950a010a5e39d8859052d0b562d0819106ba065435582ed0e2a0b54280c6770cea04ba1a7c8050ffa12aa16ac2ed0b520d9435586ed0322064c16a834f02aa053c3588a3e869f1aac2d0835d0e2a199c38b8197032628341a78501140e052c4ed843f086a29cc3038a6a8a0327d427082b90b520d9435586ed01661c7c2848501032e061c0c985b306de0f6c41c86350d2a1b743e58a090296276c1228a729413065c0c889e1048a2b121a7c5a906ca1aac37680b313ea16841ae87170bea1c543338a09069d28360c88193158e052c53a40b38322064c0594a09832e064c503814b065a276c528843f0c1229ca503c1970322278421f8435158a181c55e49f58322064c0ca8a07029628321a7c34b06920d3c28485010322061c0c985b306de13841ed8839104e18d434a86db0c4e2b140a58a7285ab1aac2d0835d05da1c5c2fa87150cce16a41b286ed032e06440c385b306de065431a8a0905aa2b0c4fc8b8b143a2e245c3871f060e0ae42708245087e406c4fa8771165205dc16eca5702be04da16ac1970322061c16a82dd1422052456f8ae113ca428c56e4a09832e061c0c9819514e22a4454789dd14122a3416a82dd21471c7c15c84e1048a10fc594901b907620a434a86db0c4d2e160a4854115c128460c88193032a28440a48a0886db1c8415c84e1222e1a5a176c5a906ca1aac37681970322064c2d9836f10960bb480d89f906da2e1412290ba970b064c53885a906ca1aac3768b8b0a820c1c0c88ac30ada0cc438e81870b660dbc5c28b2910c641bc33390a3217718d45c350a3830e065450e819713f216bc1b5843f0f9613843538b88970b0644561856d0662065450e819713f21c742d7836b030e0aac15c82b116ba2e245ab9063170e10fc3538ccb0cce19ec5be906f16fe133c5c250638b660dbc31a436d8b520d9435586ed0322))))) (q (q (q (ReplayFast.packedGroup 6 0x138415c8c0a840f150437241d5848200c415a872d0ed607520d8c04d07a5061e2e985c282f7172c4f541778c7e41da0b0c41718bd054e122862682272be41dc402d8b5e0dac0cb8191030e064c1b285a9032a0b540b0802d02aa053c50189d720c628ec391843f022605dc2fa817b1096054c19286ed0dfe28fc42d88570a660bec87187c70dc2138432186a9147905ee0bb85f50226064c0b0802d02aa065c0c8814f13ae418c51d843f0e4622b40c383650b5205ec0d88ba1104e0f6c299852f147e28d437686ef0d7a19420d8c193032e06444eb86130c22289c0558a330112304a0bbc191032a16841ae817703621c6433f8681025d06c60bb85b705aa0d942d48b17198d05de089819302c200b40aa81970322053c4eb9063147610fc1228723032a280c16a83650b5205dc3778a3f0a660bec0d8884b0da20c9466885e71462081c26d84df146a0ddc5174207832206540c98a030b5e061c3e387cb10ae0aac15c86fd145628f43338fd88363064c0b0802d02aa06440a785a906ca1bbc51f82fb0a66044c0cb89d720c628ec21f872305aa061c1b7817b0f92438c37185e9040628920bdc1930322065450184d509c228dc2848a3c82ef044c0c98161005a05540cb8191029e275c8318a3b087e0914391819514060b540c3864302ee28fc29982fb0dc2214c1ed84db09aa138451a8a37147a19642848a2910960ac42c941778226064c0b0802d02aa065c0c8814f13ae418c51d843f048a1c8c0ca8a03115a061c1b285a90dda18e40bb86570cb628f451a85c30572138429786bd07b6212c19282d306a905de2d483650dda044c0c98161005a05540cb8191029e275c8318a3b048a1c8c0ca8a0305aa061c2d9836f06ba28a417a82b102ee212c58b83250bba0d54594875f10c61bfc2fc8a270456020c52b805307d6081c5188059144905de0c981910b520d943768639115a1af42e1411382c200b40aa81930322053c45685a106ba156c2af85070a0a157451b884b1466044c0c98161005a053c0aa81910aba28cc2af884b115a0d942d4861102ee0bec17a8a3f14520f2c3774177805a05840aa814f0322064c2af884b0aba28cc30b8a27064217d40ca8a030ab628dc2848a3d0572065c4eb9063147610fc122818720d102ce65a87d4805b065c0c885b306de00b44f081b120c605844fa80b3141a13840c38191032600b4516853502f605dc425855f07b6209c41c82b9032e278456286990b8a2d020bbc16113ea02cc5068191032600b451685350b42061c1ae817704161c64333836c841716cc1b78635032200b42fa817b02c227d40598a0d09c2064c5168535030e05dc1ed8827158a2824314417782c2064401688d90b420d742ad85070a0a15745608abd04161834308828b02ee1c5433e85c282ef1c0c0bb428b881e32520bbc5af0b420d942d484cb0c8203ac36a817708d9082e0c888d90b420d74089c7190e2e19fc33e81130bba170a089c5a10b66108425e8c92816705ec0c8802d02c2064c10580b30226156c2af8ac10a12212a0bdc191005a16cc1b7872302f502ce0c8802d032628b40b089f50b5e0dac26d84d509be2afc5608ab90a12212c8318a0905161a9c3548ccb0cf619545568ab301660c0407782b10656203a145c191032e27840c98a2d00ae0ddc55d420b8322065c4f085b306de06c621f817a822705840c88193005a28b429a818707b61f244298749022505ee31a8ac4822705840c88193005a28b429a89f505aa16bc1b5811302f3190c35441138322064c51683650b522ef456486ef0caa2afc078847c805b05844fa81970322061c0c983650b5206540a5856113b600b4425871d20c629cc21f81790dda1bbc58b86430bba05ec50686550cae29b452c81130a5e136c07987c9184e1d24286847a82f7064c0b0814b20c629cc2b08191005a212c38e819713b610fc2d4836502f21bbc32186ed162e17744fa82b909c2061c64a869909fe445a0bcc02d05aa14020a9c3650b52176458b402d832605840a585b306de00b431a8a72805b05840c88195005a06c40a9817b1419054e0cb81930296276c5288085087e1c8c2b089f5030e13840bc81530f8d05e60c9819703220d942d485330a5e13f453b8a6d0dda1bbc35e81790c2202ac2458c10836305840a58193005a29440cb89db0ac227d42d083650b520d7438c81b10cce2834270820b0a6629dc377864316e620bc0a9c783170100b601681610ac2052c4fa85a103260d942d4836f06ba054c38c87170cce06c450684e1041614cc53b86ef0d7a190c0bc8b73173a20bc041907a841705844fa81970326052c4ed843f0ac2061c1b641b1832206540bdc6dd0a1204ba0a9c1970326052c4ed843f0e4615844fa81870bea183c309861714d6021c0bc8153141a142453784d516d9054e270815282f3064c45c83650b5214cc2978a7714da05de32886ee82a7065c0c989db087e0914391818707b6209c314402d832e064c0b0814b13b6054c4fa82d503220d2c1988177065a0ca44258a5114c628e436e8a73141a10fc5c9802b006200b48278a450f2606ec0d88a7518d61c0c5434161841616cc1b78161217505962b68ace82c720c434c4161832a082c50e828b1712138415c82ed032629c40cb89f903222b0c1b5818706de091421f817902c605840b28cb10052) (ReplayFast.packedGroup 6 0x4a2412c647104944de17a9136a27315540b85137855e1cea3d4c7a910c5034e12c80d2a26b18ec23651338676093414351318c72198c32e84f1058e1a9a897c63b091611aa896c4e30fad44ae2a184e30ade0a22894c65d062a0a0288dd11b06f9449e19e82a2a24b326486d83d4a24713d416686a6a24302bc030511f94260f8417883d4a23b15e436b511b86fe284c23651198ae20a2288bc31505053c4e10982171e25445649c890d0bd224f2888c199001d44262e88ee0941b1f543f98a0c93eb03844fa480f8652203a5c8c56b172144160708b2499a3038c6684cb381c632ca1e7c443079d309e0708c268ca71734329483d81c220f23e6c71d0f99061e0cc81868bc3013c2f04ac981c22b22408c5dd10211ee638f87b885db10cc1765103832a064c0868c208e87013c3a150f9858a0a0a874c2131645439e18582e68e871d0c60550c782ba431a866c40f0e6943262868fa0a18f09a40884c0b809e104460550bb88220e72851c3f114cd40de013845d206e0e32504c4a7004a282284dc0e71c7139960738e6494130364004873f13da1fcc504509989c61a3284bc71d0e3e1ada83dc2570c6541e60738e86a0ef176c0bd5063894e444a830d0e30dc92e765ce80928eff1dfc0b3503d88e22e7680483c904ca2e7435c41878c6e061a811c50f0a1a3daa80dc50f1ed51ad637986b4a02b15e438850078de61a2a7fec20d14353f7e15e82a29fb30d1438c4fd38f62310a7e8c04700863d5e12a81da9e1f00346524ebb842e286a709c33905cd37fe850902e9b9f0a548094cd185c61c0480a903497633fcc5d89112999b148c0164cb38a1a32cc2ff4ccba04e1c023b5c4e10ed5332610b81ec976b0b845da4cc78bfa1aea65cc50b05c24132649c7f909592d7601182e116b927763a08af085d70d742d4836505d6277258ec5d11639321e2868f0e98eb09d44ed4c73999a1a5258ec0e7163931be10a8af898d70b9482c4c338af21c5a613c1f917313056146812e98170e642f0839c95b32b643434c0581ce38d25e5c0e71ce50dd62a783749793039c67e43cf8b4a16742248525079d2f1e837874b82fa1d2c43149d78bba426a2f0c5e10822275c5a94bc581ce39225e1c51107712ef619c8718970b00746644b1d963a0f2c5c285a70afe4292512c5db14492e7636c8b9c8f9f17743e74b9d84d2198a5c4c2751d752e162d38b1d01460f2a5bec4c90f392a460118a9096f30d0c30b8a9e96e70b7c2868b9f09420e741f68b6f177241325aed05120b12c7615084c9163a280a5a0c2d104cd2c760e18b178a5204ba582c28d2101075e318883304b2075c0224af983f207a220dc41b08120a2257ac4c308360e7255acab504cd2bc628687f30fc22ecc5b24aad8a461b52548d04f15591dfe3d3877e8ca71e7420e822115a22cf45788a910ca52bc63ce841d04422b4459e8653007a0e62570c2df1fa52b7e112861c95bb0cec1124adb83f22c0256cc68d067e2a7a259c4b307352b5e29186d68eab0fcc3aa4ad387ae1e5a567c20d18dd2b260fc883c958f1bbc367483d85be2c04586883c958b0b840f64ac3870a2d92560ce7d01d23e8a55fc0e71c812af60738e3a957703ac0738d5e957309dc7ab4ab582b61ddc3d84ab384ea28e2558c28d16452ab63d08bfe955308341e54a9b804a413a548c25514e52a3e0608078951b40f422e4a8781ce38fa1afc7d50fe60d7a53fc0e71cf929de0738e5894eb129c1c64a738382071415e81e294e3039c7214a6f8a1a20b2536c07900fa154c8614a6b8ae24342531c4a10b692966129825900f920d61ea83d10ade20d2188c3110405294614183130219291e0ae8158948b0c2414148178312205a51fc6db0d7128f618782e694770ccc14349e187be278251cc2df04c91f5e1ea8c990fad28de19f8622946b0fc47094a31832a28c2519cdfd04e638b2518c193021528b65168dcf04e237fa517c3430e2d28b613982771b9528ae28682df2051289e3818688944b103c1ea8cb907a10d7e7e8835f071d28462a1854b07a5283e274810e941b0e3c504c35f08c1204628f862710220f52503c50d200d280e264839a8c27128430949f585be41b441e49eb851a1a424f2c2e30a1e2f224f0c3e505112776292802c93b70b8c287902893af284c1ea4859849a0892425c15d03de01fa416c7ef08bd074615481d0902f1c7453f480f831a408a404c0e5190d082e0c6820a83ab063c0ea47cd83122bc23e1c7210f850be618f82f88f9701347fe411981c6046237bc2f50ded1eee1d18a0e8f730c1c416476b831a205a3b0c4410a0d1416122850485db08e417643c58bb20f1238dc2b10e3508ae270822a82a710fc0a946dd8a822ef20efc49d06f907760ef836903b91b462ec8c328d7b13845b94681809e301233ec0eb1fbd19460268c728c4f17743b046138c7a41e2307c63d0f75183601381b48c0b15043e645e1809e30522dac5d5073916b61a28c748b2717541cd459189e21c922c6c2cd0b3d154622985b48a6b0ce458e452b8aa21782294c4f3213114260cc90968a0f110c1bd4505887e02ec53c81528a0314ac2cc85288797174c15081c486db137434b4321848e089217cc2f5054e1cb2176c5fb0c510b76124833b0376089216ac36906c60a02169c5b705170f741bd844307a108ae15c86968417)) (q (ReplayFast.packedGroup 6 0x459c1b5802b01d606540c8812906ba04ac26082a32222128414681bf03260e7c0cb804f005a300c3d5802513d1065e01580eb037e06540c8812b094213e41cf819718062fe401283f3207e0e220cbc02b01d629040f08195032204a40cb804102560dac1ae84c1054606f40dd8465033216842d985a90156149c83a842083c300ac0df8a41142d06fe01580eb032206540df812a8327064c0ca848d021906fe1be836506ba118c8b2402d93f6098c13382d1005a147c0df827105c630e20dfc36b06ca0dbc1ae82e318a500ae65382eb037e16bc1b583650b5200ac073849f050a30ac23b827514b900ae0f08191032a04a4150828d0256128417585210056065c0c9838f004e1e541c68a1917a200445f1905f15490e3e8818a0518410e360728cbd209e13e43d88b4100590bae0df8cba845b0fc466a41e186ca0d748b2802b070206540c885af0b42132c0978a7d01ce0a340df80d90b4216a429184f9032e064c82f82df06d60d941b7835d04ce1ec43bb902703c22fd48178c2883c3118422f84a719b611dc61b41bf805606440ca82eb0c7206fc0f0812f094204a406c83930ba619e41168ca718c2009c81b8c07071a2adc3e8837720124094330846104d213e48b48264845b0e4c2e980e701b2065c0ca839f00860df4505847108ba1fcc6308bd7103630aa0f0c1bf032206540f08009001604ac3428a2883c306fc150836b032e0dbc0ca81e103b601020f0c5b306de18d40df802b070216bc0cb81910b660ec40ef89fb03c23074052822d082e2a92116c20d07da0a8414683810b4216cc210837b077a00b416882670f560e3c63041e1837e0a8417581e106de0d742e585d90e06442a0f0c1bf05420dbc2d7802b070216cc1d885a106ba08b421489e3182600ac65385b307021684214836f06ba06fc150822d0b5e0ec40ef89fb05d606440ca802503c2308c1c9812b154a0df42508471151a27641fc8c310b7e2a5c50641e186d60a841b781e10b5e0e042d983b10d0a0df4238884307062f5c4f88c61043232da421c025032e064442189e7151a00dc1fc8bda837f0bac31c802b070216bc2d08197032206542658a31025e066453e8a290012036407385b7037a173c0df8c17014a2d2c1be8471194e28245ef8bcf17b6129c1fc80251519282606c8cc11856304c253801314122eb464a49e393c6304a518c5af0b420dac0c8835d032a132c151812e94172cac5ea4393801a3042015c02b14b600341758c85072617446114393990a329c52d8a0b00560dac0c8835d032a28c4151812f18561284006800901ca065c0c8819516ea28a41c9839506fa029c238845d0fe61ecc51c8a9784e22f4c60480131709296e0c881950252282c52d8c250056329c1b5819106ca065453e8637025619ec1408c3f04e22a5c4ec4a7d8b5e16840c88195099604aa52dc02b186a28c62ea81991453308c1754a19940a3172505c0e703260654086849d0057329c0c981950056039c0868a05946211c413489d981ca06440ca812902560a342508b66805700ac6174521832206540948a7d025500ae653802b04ea09c4627402b86ca0dac14285a90b5e127c07281970322064c1b7819514ba11dc6468b7517ba004c5058a0513b228a4018802b0066148452d8c3b06fe28640aa8a5fa0da099250cc5a1032616a452f8523077a298c65e4a0b8b42065c0c881930b520654078815f141630040a5905f0a46286252ec19103262974557814b029240a262ec193032a0432611d0bf0bba2a92175c5a105d51e560cb81950082010c0e3839f0f292cae0738c290026003406c800900420f1459585d31823275c6114b2b995a065c0c8836f06ba31745958c11044e0292595cb2b07f20e3c3974b2b8b660dbc1068219195a172c38185d9165533361eb90f298db2ffc60acfd718d90e3e0138191032a3fa47ea838f1f9e128460a4c2381d62a962d083650b520d745524a178b5e16cc1d849f1832e065450b89f100622b9a5a5c5af0b6614241d841e9969607a2552c2e7199927ee07089fa93c7065c0c889e293f7036c61149ef842618324f1caa513f627bc04589e293f7065c0c889faa2d30b44016516786ca0d748b2c2e70059458e0a0849502192ece8138fef01b22ecc230516189261264144515f809e02b28aec4ed08d5456e0e18249038945062a686cca0b713a4277846aa037138c2a6828898930d641ab828097f70cf40964aff8e2e416c38a45958d8216b21d0c4dd006a0e8405e43ff87fe406c7b143ff8a1a14447b9435387060ffa1a6c59506a60d342c585f70c522bfc37f4799809a003a0b5d14102d5074e0e9879910752f9e5f38c4903ee2fea8acc897001d2f9e0fc81fb17cd1ede42787b704f502e605c8af2a2af2364007515581d611a28a9c30d05cd43968728698a2a311341bd40d388a6034a8a7c49d021d337666e87eca29b121c89a4807904208544034a3b857628ea8a5c2df203d4526071904ea28f08540da514585be31d63d087b1160206960d28264966741b4585481588ee31d2301c6030de6205210fc21f1665450e15081c2a283042c087854f02e1387e70785111c3d429e85385110a1e3b02791c4bb08dd3c2679185111e19321e6438f150a223c22643c50f190d44b6508912ca27f15141de8526902b1aec1e48814a27b42e4292513b858a) (ReplayFast.packedGroup 6 0x66400585bf0a96150c366833905ce0c2c03f8d7e8d5f066477e414d8b9204d42d285990b8206640a68e4f0aa316cc331414d826a16942cc800d1086044209ac5c10b7e2cec0a68aa50a8a1cac09a447981ca099209ac80b05ca202c36d8aa50a8a2eb4040813508f21abc00685c107862cec535814d0cba166445c805510ea25dc029800d001616fc2dd85110a1e057c0a59157166216b41a28097013219d433b871707aa18740968e6b027a1542357c8cd138e053c4bf447988f22a942a2808110161abc356897690172eb440581348efb0b7c75744798db62a942a28081167611e209ac6db154a15140408b3b026a11e6465897d07cb053c4e24135954a15140408a6b07ca04d44b9814f13590f9600686db154a15140408bad0b820f0c45c88c50d622d2c1f290a705be07e47ac4135954a151423c81350efa04d4552854501021fde5b389768efb1ac413fc14911c904d623c800b154a15145d685c1167629ac0a6865d058e190c2d28599026a03b413f87b90bd21fdc35886af13821df44e347f780162a942a280810b822cec535814d0cba0b1c2d2859912ee25e4356897f0efb2cc41a282870e2e2c4412c8607015104d623c8bad0102170459d8a6b029a1974163852d05aa1fdc182800d0332002c427877d026a1fd401481d905ca456447b80f109b60ad409b484f801a002c0b382e501e2456209ac00d00161df43fa82e522b203c426d81348fef166436d85c1167629ac0a6865d058e0a041ab8185156e168c0a38a8f0b822cec535814d0cba0b1c140835708f20034552854501020f0c17289770d5a1444287897f16ea368223ccbad060a1b6c55285450102170459d8a6b029a19741638643156e168c2cc852d0dba213c42987f70f02059c07680f105020d5c23c8977114605240a388e5030a2d2c547c00b151d11e6006800b029e052c8ac9157023a25d422c84cf08f12eb655285450db62adc5d68b3b154a15142e0814d0b7e1cae39586cd0612384a5d6cbad0102244a5d6c91f029e22c25d3c2df05ca3d625a5c2e505be36525a0c2df1b19202e0fd81f71dd51b6e53587a4829b29ac3d28069167629ac2e0800d0b7e043416282830612053485c86d4829b202c0a68a6b00d2003408682c505060c24179836301da2cec55b852d21722f344e2891f12ee2d2c440805516a22d043c08ba710a61b6a5a5c5a5027a035a36dc6db16952e9e0fc8d7c96971b841708d909683370c1708d8c9017053485c88c4829b00345358069021a0b14141830916760d8c4058b410b460b1435285bf05060c242e08b3b09f21b54535800d08da0d8c1ab8069156e16640cc800b0b76053c489814b029a455c0c2813d023a046c0ec869112b223dc38b8161214e321c0ce81ad035e0b425a0c00d09f216fc2e086d508da04340cc88cb118222e43588155115a04f408e81d9118622bc22c8f151db2073469b480b801a29ac034810d058a0a0c59d880b16822324465864511812d065358b3b0612053c4be897b0c8a25ca405c00d14d601a408682c505060c2427c85bf0b822cec36a855706ae2adc2d1859910161a145a5814f122625f45ba897f0d5a2d025bac00b0b7e13e41ea85990e2e105c0c28b67829623625a5c5bf0b8213e436a88b1119622e43588b419f8a3bcc0fe8dc69017003427c85bf0b821b54236810d214e202c45888cb11721ac40fc8fc4901703b4006800b0296053c8ab811d023625f44bd897312ea256422c82ad10152cee5358c40965700fc8594b0980aa015c48b4ab794d62abe5e68204954b29ac1bf4a97805204e253ec2e70da929ae2d285990b66210c0344a5d8b9236fa52dc8cb0be622f2515cda51b5a28ac6c64a41866e3f7251dcd191a7e0a546914a39856e1a5a518c245017928a6074848d005505ae2b8828880d7002409e810b00d60c5c0b54a25801641fa50cc5710a8611fc20d828905de320a50bc009073a16e4235438d825604c4277838c8d171bcc17282150d15284e073813d025506f625380d90f561ec47f49027037915562aa831b218528365068d051a2609d467a4a0d941a349413b8cf8941b09cc1388cfe941734f468682731a4528262bb837b08820142502c46b14d611ba4fdc63b13e3122c01549e987ce01424f3c4e309951b4e01182130da5278e0ed85a893c31774605402b805611aa4efc37f06fa0f5c88649d98886113c36849819302170a015c02b2235210e0159160907b00ac80d481b805644ca408c02b22591f5e01591248fa300ac3eb47cb805644aa3ddc02b14751e56015911e883700ac20d473d80562042342c02b13c119e60158a248b6700ac66245af80561f2a2d4c02b174d16860158a128a4300ac4ef446580562c22214c02b0f750146015805086e700ac1b9437180560dc2178c02b05e10bbe01582ee884300ac86d428980560a22143c02b050d0ef61d1839387ba0dea1c8c02b009e0e5c89583d48227142c0894161809e05821c7c12b071b0afc0a34389805603ac1d384bf072e0e6c2dc836b06fa19f41e1844108fe44621b7c06912850dae1c8837a86cb0fc405b435d83ee2e6a175c04f16750b468278fea850b07dc41e41e18eee40ba0dfc213121906f660c8a74832f122c89a41958dde1b320c9c0270e7a1832015c02b18e100b660a9058805700b40158a41190906461098c7c805b))) (q (q (ReplayFast.packedGroup 6 0x6642df85bb02561cac09886230fc70afc3dfc33f05451ee612482248efb13ac272846a880f04d42dd839b17ee15dc20382888eb300340cc800b0b7e16ec09581310e560afc05682a3146e38ba395c00d033204ac84581308e4b1704006846b0ade11b2372c5c1001a16ec25c839d0ae211ba0c9c1cd002a064a2ccc1f7003231a224cc199005200c424c4439887214f405d86e321c61d622a7c135001a002c03d8543820a430224cc1dd11e5122607c80f31115121e2e08069058a44a221bc19903b90fa602185c1001a0664188820302160d8418c81d9110e263432f8955121200d450643e5934a0e0c4c5414d97f6061209ac1350a96153421b8487029a12244cd892500be0fa20a6c1350a9a152c21b84870a9e0f940a688b114b63a9c24b84991dce09d4720448989120fa41f2814d0a86192c7734543886e121c2df800b026a28442a583e5029a07ec48b849907b21b92244c49702690fa600581350a96153c21b848700fe053424b849907d110de09a8543086e166412f800d026a150c8a684890b7e002c50883e5029a1b967508e3b04ea3b222ccc00d026a150c21b914d091217042df854d0daa0f940a68eaf1c9209d4779452d92fe17f449644878b7e04d42a685430b82271a21bc5bf001604d4508854d0a8605342e086d50a5a15444bb413598820f940a681350b82003433187a5022210dc7228599155e121a2ccc437026a1704331814d1dce04d42e08663029a10dc0fd8bcd1af110de5e68135001a1e9408883e5086e192c4d9455784ea3a9a21bc3e5029a193446580f9040a169449243e99af20f940a68d5b04ea35aa1f2cc4b086e1e9485c843707ca02043558135001a044445a894b0b82198c4aa814d129e11b42ab83e906fa081448785a501e2224c2cc814b11a916660a681350332046c2cc8941054a0b344a9864509b2045474c82951d55169672081fb1ab516660a681350b46051c08e803b129a21c422c80551ae10f9685c83e48aa30b943be43e5826a0f9221bc1350a86153c1f2813512aa04d42a788b50a96251c0a6800b0616243c03f85f300be35d2185c00b040a0c2c21b452d8b8216fc36a90a683fb07f41ec8c76890f246c07c88b0829b171c0a6443780f6094410143e5929e14b445a414d8fc6053216bc7a10eee05620a6c2d7155e04d421b814d05af0b5c6258135086e002c2a58543109e0f94487807f03ee29742df800b142211c42438a2a8a5b053c4a1414d9296170416b8c4b0cc625540a685a3121e14b439281f71126254c07886450f7114b609a8437029a00340888529128a168c1648147007221c421e80291296170416b8c4b0cc62554183852d121e1c940fb81f112a602fc32290610eb110de62581350b4a16642e08551189604d42d28599086e210c16d46b18592076a357c6af04e209dc7a846af9cfe09cc72b462b89ba18aa16bc14d05ae095c2d286348c570acc3df864721c90b5e09a88b5189605340cc84370a960b5c290c36309370d840ed44378b820034331811105b50b5e09a88b51896232c18088c7029a14b400682d70216044424d82c90a86231421b808111721ac47ac82731f8910de45e8437119617040cc800b0b7e1aac36a86cd0dc60ce4290885085af231c45e8437026a22d462588cb0602053429685c10332002c2df82db0c86198c32f86e50a860b2c42882d70daa1b3419c85218a420a1c03f88b1049207dc45988071afd0b5e2a185bf00162844040872b05ad0536625814c84a70c6412982028c4b10dc31542db85b609c455c42db9cb209cc74242d79cde3a1c12fc51103970b944bb414d826a053412f854305ae0b6c4aa88b511e60c1c0c581c903961abc040813512aa1c7c29685c1033216fc35586cd0dc60ce4428885510422ca41088929044e17d4304862512a11abe1ad8a6a85b70b5c12f85430a9616fc0058a11029a0b6c0e481cb03360f9449288b1122e247c0c587e906721abc535c36305cd1fa62e085bf0d9a0202357c3010e3e169429683390d5e17d453589210c12181c4868919042608442ae842f076a2ca43f483fc94d717d418084370c4a41a440f821121c62434372861704e624641da8f388d5f066431982271242243421b821515290f962e085bf138d0b6e2e085bf05b60f9435789c78616020470986cc8d5f002c03f8d8c87cb014c0fb820511dd0b5e12f8543029a0b5c45788f7029e240a16dc27104e61aba16bc1cb0392150c09a852d0342255445a8943060e271c16b85bf0b821b5416d83e50e3e271c46286b10dc631fc81549c78e3e062c85b90e305ca18121f2c3e51195213e4a1814f129d1eae21783b507f91cae00585430b7e284409a88b51172231413882770d623d047af850d090e3d2a36dc27705ca250a12fc5c9029a04d436d825f11e622bc07c88fe84bf04d40e481cb0e56097c4aa80f91365097e0c581350a5a066438f83070dca212442a87f916520c74108884f04e2037414882d71296250412f80f10f56224c7ea811f057e046c7e7894d054623542b384cf0cce12b2427c5c10cc63d42405c199048e089a395c1350b82198c45a82711ea11b6e09a800d022204d42e086631cfd1abe48488af0f720b7c02981f711ee23bc18582e706b608020a6c5c9029a04d42e081990d5e09c416f88b51286057c36d8663179a360a36dc0810b82) (ReplayFast.packedGroup 6 0xd6459d86750d3a16142bd86a18512162e2258589889e0dea2c2c00d02510a5e16582cd111a063416388f3058223d4152836106b216142c486670b161144227886b120a091439182e711ee097418f82f5052d1a76482886b11fa066400585bf12161ce42fb822711e202a40448a331bbd162e44688f9006645444354589963604ec3514585963604ec35182cd05820b2c58d82fb026a0a242ac8029111a23d40cc800b06d20d643338585098619d42bd83b11216233c47c832b006621ac06a8083015a05f4113878b0bea2184837458591fa04d414485c1001a002c2df85bb073a1a4448083b10e0a15cc47c83d5120611bc5b3455d888e110c4358535806623e226dc8fb120a21ac005807d11de01642f58ce887eb09c468641cf839a22a209dc13b0d420b0416681cf05f704d400682890afe04a20e7c76102771a7435081350b8216ec16582c706b2136c2ac8289027623f42b485630aba242c48089030e2a1afc33184630c42132a09dc6a1026a136c2ac82890b1616242c1869d0c8617042dd82c705820a941ac813b128225242b485630aba255c4a6894f0e2a14d435f86ab1286198c4aa831f05f6118c37084cb10aa0e645948451048221c209dc359054a0b3416082c70596190c34e8a5d09b6073c35081350ab20a241b08bad07ea15a409d43f59a46257c12e82e712e104ee52e82c105961a7426d86a1026a15641448359054a0b341638643039e2eb469185870b0a002c2df836106d21574552845108922adc5ea83d1048203b4658813b00a61db41008747017a020c1fa80891f962dd46844aa589b615742b182c105961a7435081350ab20a241ac82a5059a0b1c3218a5d039e2eb400685bb07322f4c8a78aa497a717044b1896b12c21c5426586bf08c6198a5d6c199006e00c440b8aaf0ad2157455b84511696263c4c3825d0a6a25b255bc8731112220412e853510e92abe4c1845110f522a614a8ee0902f3a940e68efa839f162c2c485830ab2003400588951126223444e85690aba22ac45187150a6a1afc35591591152097418f82f51a461b847528855039e2ca226dc2cd06c20da426d8817155d222e01a8898902f0b3426d8ab710ca205c44d82cb111a0b1c44982c1112a297434e85c10332066c445866306ee226401a8bad1d49222e16582cd09b622341638893033607bc55b8865001a002c1b08655021e227c536888a954b2f4c691488b826a05cc445848900aa356a40bc2cd059622341638893026a0034005836106d20f5c40b8655021e227c5528203111e01f40cd81730912356a40bc86506c20da44548817155f080c447481787ae002c0f7819b00b217cc03e8d7489b72adc52e869d0d42066416582c705820b34152836106d22f5c5ed88f511e623f44358435155e080447782fd047a205c47d805909b6195448485f31afe363414a8dc089b723cc09a800d021e23fc0b984db01e614dc4578be51019205e09a85bb08920a241d88377073a23fc2d0857b0af2136c48188cf121614bc40b4aaf85962f6c47e8ab7058e23cc16088f517ae297435081350b760d841b4835917ba23ec224828907620e745f68203155e15ec48288ef1f96233c391823f05fa2f7c4784bdd80160d841b483d717e92f6e5ed8bd7156e2974350800b058e0b041b0836906b200c4439887117ba2f8c5fac20300f92f8e43d8873026a16ec1b0836906b2112414483b1073a2fb41018aaf0af6220c4368fcb10d21c8c12182fd10de2f7e045880e97bb21c4100886d03363a9412e82e710e92f6e00682c7059a453c5eaca5d0d3a0b1c1608bd497a72f6c14a8bd31a292f6e0cc8d0304e233da5ebcab714ba1a7416582c705820df424e8bd712b623e45e88a3a97af2f5401b803310d52f566918bd51a1a09c467e4bd5947625025e9c271052a340251dc19914752f46018803710ed2f3e2bc86cc975b345414a8d0296eb23c40cd890c956f2974350800d05820b341b48359156e113406a8aaf02592d9e1c183fe969723d401b895a955f04d41448199001616fc2dd8aae967700340964ab7956e0dea588c57b09952ae645d88c3070622fa460c0f301de230255bca5d0d4204d40cc800b0b7e16ec1b4835908a20a2406a83b1073a2abe2bd8579015a2c4c1134aa5826a014c1008173111e017c4454a959206233c0aa88f694bb1a8416682cb05822972547c88d035a224252ec135008e0104228828914b70034096857b02511efe0cc82bd0f7d1ac612b81990d6128de0cc8fde938f1c8c121873a909f159c2b689be8fd3192415986948ccb07e43324755866642220c1c5c1033216fc2dd8755030615bc2bc87e9045218641268225066a1b5c12f84c51f051fa60c187550fd2131470547e98b7616fc0c185790c461d54109893307ee13147c041838eaa170400685bf0b760e747058213030624cc1fb8f810c461c1c2b98f8308de24dc2858f708eab213c3f48199045217042df85bb094215bc2bd85790c32093411283350dae271c1f9875511be28ae0aa8970938f097c71947e9909e060e0cc82290b7e16ec3f485810306246e42c8618909f16fc2dd884f04260854717862313e615e43ac484f8b8200342df85bb12660fcc1f88e2f0c461c1c2bc85731c6611bc49b850b1c391df62e0800d0ef9120e2e0800d090611aa403c2d50332312411347e9801a)) (q (ReplayFast.packedGroup 6 0x1bfc0b2856511c539661a183350d9d2cde2ba8b36977b15e45de4e4d8daa15cc3674e4586660a8a719c345015933fe070914a99fb33f467f8e3e9c5f231c55c88b3117e17ec7bb4e1d810a388a709c8cd11661ea445f46fb8ada1d2c37d47c9831e13443e44e0b8a8a15bc144422b845613846ffd0ef026d37c62ee851f079937ae6a481fb1bb9371e31f846e9b7f143c6ff87009b231d3417282d69b070dfc1bd844310852e062ce85db170134960138d2497ff084c5ff802320b906ee124833b0376089a0e0c5d5038134968a38fd7204106de14a81b68dcf1b9c1f54d13827a010a680c00913f52fce00a8bf299ff07347264cf79daa09d47514cf190ba1ff4256412f830a04ba65bc66f196d1f2621e87c8838b07140ed4bdb80662f6a163c315058d2e062098b128f0b216c3c286f911da24fc5c0888899bb255c4a488d512521ea619687a899b703bc078894a998f095c0ed4a158b7e16ec589862e8c031c7430044d789ae137c50a4cc59e3233060e68d3a997738f473d82731ca932de195907c9963066c6b94cad9b4a07e46b746578e3a159433790ca858f0b1c32b8282994f0cc437e4c9587a214744544b9786e214745cb411381be044a4f4c5a10ade27a2646c2f106f5321620483a3072d31fe1ee8288982b177456a8b712066110c60a4c7d8ae215d40564c71897231a624282888a9301ec2a4807c98c316e433044998ba2126262ec3a30511314e2218451014d313e20283d0989719045144c49827a04a2620c39f16e130fe02683e307a530ee2c98a09107d30e6071818b0312143466e8b6488bb129c22e4add8bb21b44311824d15b930de16f904c986b15bc2934c31800630be170901e976f012c5db4be98fa63fbc5f44651873a18843284c2b848e080a614c575214930960ba8af3894204c2080c04f02010d5611d82fd06a91bae01d86ea8f770c243dd47b78ae21104144464d8c9a2bcc07c87b6984715dc0284c2189da426260ec47107ae32ca60cc00d0012177485f82d30b66305460bc4c5081a0e5a60ac5dd0b660ddc28e83d298270d5c1b1822498230aec15183570505070e2ea81c281a3095406847458e0617643688b130c5a30f2362c0d705361a3228bc5170d8a0a2422787448a13177431c850894a329440874c0b86c60da41414c09a1b20432408c81108d9301e06380a69807147c2364c0181c600440494bfb8c76123c23546eb84961baa5d6c56517592fe612b82bd050d2fd638185d90c350d4e218835283a7074c51c47a98ada022c2fe8bc685db41bc3d4821a852f0bb4045832d052d2fb6194856b02f92f962b8842697c70d0c38a4bdf890a0dfa5eec3bd090a11fc14484b921992896512867897b7015c0778ce097af2e8453c8a3086a31d6c3a387f50b2e0d4409c42cb85960a1a5ead005076d081e183820697a7062c2a090f70c092bae12b8aea97a30acc34c4baf8caa1aa25d6c6690df91a9632a86a496d708dc05e47e989b21fa25b3c189086a021c5664b4b88b2156c1a74acd8ad62db255bc54b154b112414443538ac60d4a54ac67518b528c621f8a30951f2a3c75b81fb1ad92a3e0fc81f71b3929762208acc946710f4158910e93073c4c6f5494188fe0a22328d0330f961942445c2ef07a51a8e1f8821520990b0607190d48277142c07282e11606117c3f68fe71082331c0f640d7858216ec2e0813b01ae222c2cd857d0aee1a4435148a989e2226622182889117035c09a8b1b0ec20a22166cbd11116219206bc135001a0b0416680d711320a24273812c91330b041668a5a90ab3ef41398f4e8f7b090c11d89208d3b24cc4d185f913511266261839c85d31824113429796d605f206bc0d7058e0b3414b82e91126126401b887108a2251214bc85522a20b3416382cb05f60a5c4498855128a137c1608941085a035c15288710d3a09047e580830f79215616682c705960bec14b82c1128216ac06b813b001a06642df85bb06d20d64228844f0d3a089c30c86a30cea04b234ec871129206640058929015206b40448cf08d1f06641b483591f96089c04185f50d1d0bee0208451008d0ba617d885508a20b3416082cb01ae1a742d5813b001a0664005836106b21a8c40b89d904ba0ba443a803122b1215617d82cd05820b2c06b869d0b5604ec0cc836106b21a8c40b825d10aa00dc5e8896d08a61b441744855801a002c44c9159006a0ba443284530da10bee16682c10596035c34e813b03320da41ac822705f63c6442a88a91306224444c85fb006a22942298864930700dc5e8892f08a617ec4c448a9913a00dc4c1485583323c64005845101522154448803110dd215610b869f9ba217246f8469d912a2d2c018845110e50bee54781ad006e00c4497845110dd0a5e09d8a0a81af04ec06b86a305820b342738b3a81af0a5c16382cb11e60b34446813b05820a941b083690d3e035c17d844708861114220842d008221ac47c890509b6283426f8245040203b40298cb081af1a7c1658135059a0d841ac869d01ae011c228828910aa1c142b9858105d22a5242ac69f026a1a7416682cb01ae011c2288289058217042dd84c70d21035e34e869f052e0b1c16588f3027604d400682c1059a0da45068b3b02161ce414480d7098601cc5d74739889a11441bd469d85961a7c16388f3027604d416082cd06d2) (q (ReplayFast.packedGroup 6 0x1bea2c8c00d0b221bee84a812a8b2305e439586fb137e098c42786ab126a164419881991bce08543a581648b2305e41318935026a170400685bf011602144cf859110fd1bee0bc81350b82003400585bf0df602b40528591888e0a242b885908df705e4395459f8586291214cc33505cd054600681510261064e229861882a305e42cf81991e02098c2e0800d0b7e1aac395812b057e16f415186cf0dae0c7437d814902a20034095816b1e621cac75681991e02213c14c8ca710c21e2c0be8213032622cc6938a130aa90a66006812b0e560664780893f119a085410985551eb61d64700814108160a620b5c5bb02d51d5607280270c0345248a2416b873613cc0b5459f801a04c42cf826302f200340cc86ab0e5604ac15f82a3063a0d5c1ad860105be1bee4bf892d042a084c37d460183323a6c16f8f1f040607e4489459f82f2167a192c10900d105ae09a85bb195605ac1ce4263864a2384476871d11c615940bc85c1001a066400585bf0b761aac39581310256234c14682bf09de0cbc2de86cf0dae455c35284f911d219a42698bad10ba218c85587fd0956098c780821503ca3d6c46882530c35098e0cc80e508be1fcc3d9826305660bd434a8c7b04e62ca41078e9a864b05e42e0800d0b7e180419285918b221b5a326c00d026118060bc85c10b7e167c36745bd833239122cfc00d0b23066423e8755026111f6006812a864b003447184cf11da002c35586c322ae0c942c888e90cd22eb442d885d0e9242ac3f488d502560c542388487058a03b40818283115a190c23e4591801a05e4891812a8b0722a41be42598332100c202822882f316ec857817901ae003412c86e90b3d09662dd85c10d2242442dd90af04b204d42e085bf0dae15c445485830f6e0dea2c1c1350ae20d364548b18853f041424f42598b7605e42e086910b7e096436b830f212109662dd85c10d220a7c12c43238332076a12cc1790d8616ec85782c701ae1704348866703321aac2c182590312213c1a683230e3a0cc4653886110ae1e2c0be808315ba08a47098cdd06360a1c11885910f5225c489b88fc8b2324b489b88f0864725fc4ab88cd12160c8c17a831b055e16f4129881b0b2116f64d4818903321b444e689c70f0605f4041808b045224fa1a6c25902f216ec85780d70d560d344bf88cd06360a1c12782490b23249c2c3c1e5127d0d3642785bb0b821a4433381990662329c430878b02fa020c16e8e130aaa284c0ee42598b7642bc0bc82c701ae199c006800b0d56455c47188ed115a237c46a83250aca0c6c37e828710ae0964467824f049223440f288d284b308c438e8325226e063c1a6886904b2239a2c1c00d0b76170434890af025605e436182c70cce002c355815d0b06161c2c885650c9a455c19286fd10be1d1c2de86010221193633381990b761aac1988ca7029221844b8878b0f5205f4496808315ba08a2300c4f501ae2eba2dec8df0332002c2dd85bd0a5200a401d88cf10d2029c21a824115ba08a405e808911a5161e0bc88ed0d86161a23ec53b08f9160e2c188ed0b0f05244bf45838b0616442c3896d0292236a2c8c8e3029225d22c3c00d001613442c3915711be0c941c18cf10df9161e2688ca7029221744b887fd070612b20bcc5bb215e17043488667026a00342df86ab0d9e1b34199812b09ea16443db864d22a61e142c1858702f226344de88eb134e13441c18cf1194d161e45688c30b062ae445d8ca709a233c22c1c5830b0d05e632685bb026a16fc2e086cd215e003434886cf066604ac27a85910f6e199c35585410f0a05e42c3c5870aca15a4300898482f316ec85785bf0b821b3c36686910666003406b812b09ea164409a87b70f0a15040c5864d0e3a199c35587cd194e216c87181790db91f3647188df0d3a236a3c2c0d70b820b9c18486a906ee198a326c5bb026a16fc2e086cd215e003434880d70d9e0ccc09584f50b221edc33389bf11da274c4d4856703121c7c17390e706c60bcc184830d124e255c46685410d3a263c595890b055e066c3c2864d06ee26d23c2c5e9187a273234ec4d1070610c4318cc930f8d16462dd85c10d2216fc367833314d616442fa85bf0b7642bc2e086cf0d9a1a4419981350332089c3188e870bfa15c4454837a8aaf17ac2f989ca85b70b6c72085571dcd18c62dd85c10d2216fc36783330b2217d40cc8227215e035c366800d025613d41b986a903b618c45fd85bd0bfa110c22380448bfb1a7487d85fd0bf62732300c99f11be26a426887cc8b2316ec85785bf0b821b3c34883330d9a003409584f50332002c2c882e706c639fc31a844508a6029c56e45918b7642bc06b800d025613d4354837f06f61aac2dd90af0b7e1704367869106661b3487390470b22003409584f50cce04d40cc800b0c86127441985bd218a0eb401d853f051215642b880a705ce08a4179878521c61b8446589251396221c4d3893d00be17ac04485048b23035c2e085bf0b76260446e891713360c143fb86430b222914300459f8b3e04aa743c135001616fc319845b0b3a3a161e885229cff04d40cc85bb17ea1b441128571133b102c14447f7933a266c0b2885b21c61b748a988bc8a7f14f429f88ca8c0323744ce88fb128e245c0c4884f06620abc11d860084ff1fdc0a7827e9cf71c8c39089c89cd7) (ReplayFast.packedGroup 6 0x26ec48089b910fe0ab40bc8292853f39ec21681990df60a7c4b389c9110a0aa41218293831e1f1c8348bd70526205a3f1c7470fce208405d83fd07b2054a14fc42d0fc60a7c4af880513451f8e15b819910e6220c3368243197e3c6c4268f52853f10b414f84490fc6256c4c488058cda1f1a3f1c24107060e823e3c1990f8d0a7e0cc800b0b7e0f4414f895d0fc6265a14fc18f0ac6134c2ce842d026a1aac3d588050d7e148c22b88310cda259414f89689063134c25587f9105e28e2402c19912c627043f1c66d0f8f3c6c77081cd17ad1bee73d842d0d5623d448388fd120a21ac269866d0ac6063c37d844911f60a7c48487ab0d7e240a3d5c7ab0a62319a37dc8f907063de227ec40b001616fc2dd80a908a618721b8c40b0016087406480a8869f0664005824903b2301c11242b38492089a14fc53d0e46179c87b86e2852f0a5c469808910d10a5e045808710dd054606b81508517114c227804482a3066466340cf8b7e16ec38482870c5a033c30e84430089050e00580a5088e02b208ac7e30b761bec65585ab085a05440a181350b8200340cc85bf0d5604c4095833f057e0a8c3818677051611bc14b86d5069e3f7438f865f06e223944e1894f0312159c26986f50566191c41c811507b6231429c829f13590dc62d5842d0a660dc43e384d3099e13f23e3c1890a66156c38f8135100a2d2c85584fd0dea252c24f8105029622d227ec1351362127c082814b11910dc647488d509a60c0437a864710610a5e19f86c10f8e141c3e3800b0b7e32642168785015a0a5c229844f04a601f41b888e51342261c4408995123e0e0c04380591a9d0dc600580ad06e213f447488dd11b6237c43487210a62063c34e44fd909e13f439088ac852f0dc400585bf193210b442d8451052e134c4e188e9115b05544bd42979cf60a5c00580ad09fa237446f88e710d2234c1da85fb0112385242dce7b001602b41b8884f052e13f446e88db11be239c4698531076a17ec64e869c8f8f16fc0058c99085a1104224844b089a1e143e3884f89a613444c547c79cf6002c0568371052e13f446d88df10d2234c1c180891c0913f651584fd02aa24b227ec189065a022c5b684ff09fa383a14bc8e51342270414b8936869f16ac2ce842d0b8216fc36a89c5139e3f742ad872109a6197c1a7844108961e143e3434f91d6062409a899b0a622d2c4d9849f1b061e144d38b9112790a2e37d834f05151f1e47589a713960a5c49e43718ace158c46f428b8b3a04d4291800b0b7e0a2a1a7c1430d921afc006813103320cfc09582bf054619dc38187e30df6054422b8a4b0e4e0d3c427885b115a232c0c4856711921c842d5859d085a066425587f9105e1bd43e388b50a7a335c08382d5117a0dc4226910690b700340958135001604141c6816d01960f9c2a4484f826a002c26984d11192262c0828451089215240b6434f8b7632ac216884f0292062c21688e911d61c842698541069e158c46f8441088a111c11788dd11ce21a404185e700ae43d2427c18b11b225ec4be85670e42134c2a0834e8fc7050c00681990cce04c43f1812a8497092c11247cd8c8a058a3c2c1990016089c114824b014d1c160cc8fd08df719340068c1b02860cfc09a800d03320a8c095870503a742541444151828604d40068199026204ac19f82bf05461c140a886fb051105460a1800d0262066419f812b057e0a8c381815111c60cfc0cc82a30cce19dc4dd81d3126a0cb4390818900161f3414381d905e6240415b8179165220ec3c2836d10b6314c4c247cd926a1f3421b8901109e216e0cc88330fed213e00580c9014920ce10982171e311fde0cc8ddb039a37b23e6c9350f0b066469d82151a31074e216828d0332002c10682290376089c125808318a6029c480823110fe26141f682b70742137401a861503a516f63fb81990f0905460a18199001a04c419f812b057e0a8c38185bd126a05443e687f70f0b1e146f347f78332084c10b8efe8f9b002c3e6415191c6050c0068131067e0b7c4ba86c902a226da2dec1990b7a089a3e6c0c701491e1610a8dfc8b7b033c0cc800b04520924629804485d31704189828116aa0a0a0bcc199046a090c49a82e9137105460a582e7061a230a0a1c151028605e4006813102560afc2de82df12e91d6649f866912751d2e4bf866912f5161e09a86ee82a305440bc800d03321cac098812b057e16f4151835706b6080c891874b0eb219a42c3897e8eb325ec0f2893a8b23164413882731ccd16465c48e38895332ec67b82711975050e0cc8179001a04c409582bf05460d5c09a85bf0b8216f436786ef02f205442c88143001a04ac09882bf0b7a0664151835706b612a42df85c10dae129c101874b001a04ac2e0800b0f0a3a9c7a281f708d6416c1b98bfb0eb236323c2c00d0256170400581f903f63a8c6b5846b20b60dcc5fd875994da032c1c6474b924e19a449144a98b7e170436784a7001a13d4352846b1e8a171c75142638cd219b44b5416b93a219bc4b341438b22098c42781790b8200340cc85bf0e5604c409582bf0b7a0a8c36b831d06ae0d6c27c816b1d3e050c795820303f224320a1c1991dee04d42df85bb042a084c796817d1be6188c20f878708160fb420b82890ffa3c942668141028612a41dd8e511a3a2eec3f046fb801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc21c8215127900fe06b800b00fe03442df8c9908aa00fc47e88af11de240c1da8b09195900fe0068437007e04b2068c3450b7632ac2ce8451088e14140bc812f00720342323c883110e219c440886d0bce017c656850d1b590e862dd85c1006a1a341268703022a0d1465581350332002c2df86ab0daa0e8422884430892325403d86f70a6621ac15986468a67081429988b1117e2a3c2ab80590dc514ce1028b090a661b7e49289a7151e155c37145338a661b7a37bc00b00f6081443c89971322266c45e8c770bd22c2454786e3995a0fc46de43a1849a045400586ab07421104223807b1662020c05186e312de24c40f28c768dc7002c03d82050c8e1b8c4588a4d1196016436246e3840a2c2436f892512fa155c5a046df840a2c2418386c51242244c2f38b408d8b08f42ab84388c8f0814437887503ca21b21d0c5bb0b8200d434680d7049a199c08a83450b3a0e842268505025e165c482890111f623f447c88af0e46158c29f818b0d39165e0cc825500720762282c5bb1956032406380c5216608140bc43a18b7632ac08a8345006a1c0c14f800b05e90c9605f8245046e24e218fc9150ac61f2217cc8b115722a3a14fc199044e08a44058249176e05e213cc9bd124a09e44c6424d806a1c0c08a834500161114229815305e9066e2e085bb0d8905e648088ef11fa09e447c4153833209341134035822a0d142ce800b1fb20c7c17c81150a6605e406b803506c20da40a982031245054e0bc80d7006a272419281150b3a3f642fa805707422e8202bc0590bd6141201ac325031e05e406b8e7b022a0d142ce8fd9063e0d841b4842d026a00340058153104e20843af803507ae1b7c041840b0dc6015c2698c810d7e080c03e81710a7e165a02bc179064a054c413875f006a1b7c04186e30b3a04547ec840b07ae208406b8e7b068a0c7c0cd836106d216ec65585ab085a002c02b829f00a601f452b81ef0c8d0a7e1eb818f026a0804377829f0a7a165e2cb85631232268c02c8a568dc70d841b489b914ae014c02c82011239015e09a84d309c213644dc88a11356295c24f805300ae0164082820111611b7e59881148c0b003409f812d0576043a01ac153064a05e408a83450b3a3f6418f836106d20e8401a8203122d14ce0418b30806b209c3af881d0fca17d421685bf0b761104224861d1f96020c01a85950a6624022cac1990b2900d61b08369048202ec05e8053006a080448a43a1903e438c413875f064a04541a2859d1fb20c7c0cd817906c216ec2168135033216fc355823d07421104224861d1f96020c05d80bd00a6015401481dd02e222bc01a88ba8a6723f41a988f8874307bc09a800b132e01f4377899b0bd20c1430286e3117a14cc59c899482a70c9408a859d1fb217d40a98ba11371054e1928115068a16747ec831f02f20d841b485f502a60e841018ba112410e862fa823d174210b40cc85bf0b76265c22084490c3a268c4c48fcb0706020c1d089050b2b0b24112c04303b9054e1928179022a0d142ce8fd9063e066c1b083690bea10b409a819900161aac1eb86df03de08f402c859500fa214437787470aae02ec0a98d7f0106084c11289388dbf0d841b481350c8e054c2f382030dde2492323c36106d2080c490459587ae04d400581ef00b201f4377855702a635d44e581f50a7a1b8a26dc9210bce2492192c179022a0d142ce8fd9063e066c1b083690d560c94101886c864b035c442888306c217d42168135064a1bbc44343258bd20c14394881f21c61b7c30286470c8a219c438832510f90c7e22986fa83370454005819b05f311145ca82f581522cc2162c87f10da21ec43b827987062a3a0cdc64302f2035c152836106d2167408a8fd90bea10b4101819b10fe220c442886d09a608fc3bd869883371f1c35f81150b2a190c0bc800d0b3a04547ec8345058a17d41b0836904061bdc0c780d71cf60a9417c827909a6066c26d896512f224844a8866d05ea0c7c11e8c7289b71bdc15280d704f2134c216824509b619b43bd86948abb208431444db801a23d4164812c84f339ec4b389c912f6248c13c8952833715744b289791242254412e866d03363ab217cc36106d2080c2df800b19320af415f82fb05f224144908951114a066c01887b485f30afc15e836106d2080c06b82a50bea091426d855d12a6248c0cd82f88abb134c398869889b70bec06b8369085a06642df85bb120e240c44684d30ab6157426d8b930882020c56f455d831e035c73d85f5085a16fc2dd855c85f30af415f82fb031e16fc0058c9901ae39ec2fa842d0b760be44838903111a134c2ad87b50abb1574019861d11fa23e47e5844901061eac47d47b59a2a34240d98d0e85f31ed417c88a68f6b134c5e887318e622e8237bc18f01ae39ec152842d137225d448e824505ee20144a6827912c20af415f890105f622840cd82f98062343213cc2f7048a063c12e82f90dee20843da815303f209e2402c2a50576258418f90688f8f05e406b85c1001a197c162c2bb058a04b237dc5bf0b76111c14980970c390a7e4e5888713360a7c4924179822a05e4598429f80b217ac5478dc1094e36b2149c1990b7e16ec223824b0c3905e62d586a7033204541a282a30b3a3f642fa85bb195610b4041840b06e2076c14382f309fa2e5404b829f12c2) (ReplayFast.packedGroup 6 0x1a1c01f81c902d6066400585bf1f7e1d842fe8341044e0d8c1b4812f08920f441d680350b56167409a85c10b7e051c51482e715ad04be08a80350b761704343803f039205ac39c8fbf0ec217f403b83410332089c1b1880b045232ac00585bf08aa011417386d7025e01e40cc8f791e363b8469f8dbb039a07dc6924243814608a20e4c199067a42220b5c1c902d626ea01fc739007d08960cc8341194100fe2dd85c1006a1a1c08a800d007e067409641c984c626fc3358960833b0cf451b407783320d04159403f8b76170401a8687195610b400585bf0d560bec01f8443089218641e8819d00ee242c4358905120223f447d8565048a19a42fb86f91f023e7442f83f30fc501de01a82fb007e110c0ce85bb0b821a1c0e48883114a090403b41c9806a0bec01f8443033a16fc2dd8619073e17043438243049a01dc45581c9044a227203bc03100ed0936444887f155e19a4112c5f71f7d06762df85bb0c3227444e48885114e241c4d280310bee096a01fc03505f600fc16685bb0b821a1c69f819d039322844558669114d067668681991a3207242dd85c1006a1a1c69f8a3b085a045403b89c9137622144b3833d0546093434782130eb101de69f803500ee2224334887e80ef066468c8d3f147610b408a80771372258419e82a30d1e2e4c109893480ef00d42ce842d022a098c19e8b930106061201fc5bb0b821a1c485890710d6240444688f90cd200cc69f40358b7632ac08a81350332002c1a280350cce1c0c01f867700ee2cc408d819b044a0bec0ce83ed0e7202a4113880b06c605c4861807d01da11241ef82f5120e2234115c2b904550bd6166825b1a5e0fc4695425b833234446608d1a844b06640dd8f570332002c05484430449067639c825b026a066411380a306c6067407690c284b7002c3b080a8849b0ad412080bd17261d6c4dd87f5109e04e20cec9a5113a23f415b822a80ef01dc10280770e7200fc146824d006a04542dd8cab0332002c0ce84410892046c02181dd02f20b346918b3101520834882419d8cee1c0c1a2842d0332002c1bd8443075a067411382f4833b046c0cc81dd06fe04d4355823106c6096c11480832122067435f86ef0cb612741d0899910f223ec44d84db80622e4a1d0c19903ba031411e831f19fa0e84251c8b1121e03bc44743a18b7e002c1e8829f195a17ac1da89a2863f24142f588ee847b08bc5a088f6833b16fc00583d10dee09e40628533045e21aa062c0d1047a22c203bc739006a1c0c08a8345001601e403d880b08824004598403f8e7204541a2800d001600fc35f86c100ee04b459885c108de16ec01a868d058e035c12687030b56067418f880b063202a414380c50886093c0888045028d0c7e2df800b19320c1c1828441117e25c40a789a0860f22c4489814f123d0c16005807901a232b414f850d1b5a0be60fc8d70853f26544bb89c10bd62d020cec115068a0034005803f00ee04b459885c10b7600d434682c701ae1c0c2d5819907da02a41138249018a04440a38167875a0112068c0d100aa0a7a068c86700b222f2064c5a503ee07e46b14077822a2cc401a811500ee00fa062c0d70b562eba03bc5bb0b821a3406b834506360a1c0069139025a155408280c500ee0dfa062c0c900160f9c03e403f8b76170401a868d01ae1c0c08a8345001a16fc01f8b31025a034406291530da903162ce8135001a002c2df8167089a111c06283d10a8605b20b3c59d026a00340cc800b025e01f40b8816d06c6041411390c1080a02a2097c59d026a00340cc800b088202a4113836302e2430c1ef854281a3045459880350e060d142ce81350b82002c2df880b062e0a1c12890e7218602a420286d500ee153c102403f8b76170401a868d01ae09343818667022a0d1465585ab001a002c355803f01a20674405820500a601ec22884471c5e1aa40c5864302ce26f44e5899b134e2634391853f025d06763558115006a1c0c12685bb0b821a3401f80d10a0e067214fc23d10f109e62ab84da845f06646bf8d75039a33a20cec6ab022a00d4381824d0b761704346803f01a2002c03f8cab0b7e0f44117839f08a21bdc0ce8867116222fc4658a8f00b20c1465683f30d8906762df800b07a21bdc03f823d0dbe16fc00583d10dee08f403f819904f22a3c65685f31b1a36f46bf8d7501c20fc4013819d0f8909e62df800b07a21bdc03f86ab10da248448c85330bce1b246d283b5123d08f6584805f10d908be35581150b76170401a868d0e06093401f80d106f5059e2a083070dc2214c3c085ab02ce03b4598812d018e051a068c1c701ae16ec65585ab085a002c2208449089a01143548643045e1ef403c82c505f2034438f85410dba214442990e30e8e1e0411e805516a202fc0768147059908f648e831f123108be1a2800b10160bd201fc00b07421b242dd85c1006a1a341268703022a0d1465586ab007e1104224844d053e0bd2097c5630d3903461028279134d00fe00685c108de035c2dd8cab085a002c185807f01a200fc43c89971326266c45e899518ee1c8c2f48b090ab62a3c6d684a317a500fe06b800b00fe03442df8c99001a170423785bb1956191c01f822f0106028c09788b1119608f42ab8059060a10e2097cb09025e248449282450bce0c1c21c412f833208f42ab83031b7a)) (q (ReplayFast.packedGroup 6 0x13ac24a813704560fd44c54137822a124c1a285bb0b8203340c18035026a0a2413e800d0a0a1a3408d803708f601cc079849509d603b45988667099a16fc36a8523076608ac07680831376262c15881370ece1db43f28747056a05ac04c893b110a10f40198b6a856b262c4d283e50862158c1fd42b183320ac415a8953120e302c0ed447b801a0b9c186830902150fd600680c3222e042a061c0ed026a0c6c084828702e2254c11880c300a628cc44240f381da04542dd85c1019a060c01a8135051209f400685050d1a046c33384cd14a2190c32e86bf044a270c4d8852f1376156c22c80f2844b0ae46ff86bc80e703b408a85bb0b8203340c18035026a0a2413e800d0a0a1a3408d8667099a228403984eb14a2227c321865d0d7e228c2ad84590a5e03ce255847b0e921fea039c11b026a0a2442184f6806f045424985bb0b8203340c18035026a0a2413e800d0a0a1a3408d8199091200dc03984f70e0a10dc4468cfd01e6205c13882750b663b7a079c3f51a4501ce45384eb113e192413485c10cc21abc76f4037822a16ec2e080cd030600d409a828904fa0034282868d023600dc27b83af019a00d409a81830512045413e86671662020c00685050b761704346811b006e13dc28382690cc2002c2df8a0d0a66093407990c302da1554186822500e61b5404c8e848a670ac42668199026e1dbc41c85330fd233f447f4533833233f4483450783322bac0ee82b1099a04d40cc8029007a04e40ed87690eda1dbc1b1824f20d61d1c41c90c3049a141c3f489af146221f2283c9b111922214491853b16a100de2dd85c1026a0a2413e800d0a0a1a3408d8b31099a13ac01b80ef8e0a10da01bc667026a06640238037131623e42838cfd059a03bc45d90c3163e0dea01bc2690b820664299803719fa283428380ef0cbe15544644533920e2404283803310d6026447e83830ac612b440087f90ee220bc38d86f5115e155448445078562283409c86430ede20e435e4489822a124c2dd85c1019a060c01a8135051209f400685050d1a046c33384cd0a0e1224275853312a6224c4a282b90a6a04e43b788390d2d14d60148037006623cc4388255216514ce01a81830b6601a2244c4891295141e08a84930b7617040668183006a04d4144827d001a1414346811b033211c427b8507075e0772283c0cd001a04540c18035026a0a2413e84930a0a12242dd85c10d1a046c44984f711e60ebc0c181350b8206642df8cfd06fe336c45a90c302da155418683e31559141627a86770259124e08a80cd030600d409a828904fa16ec58d90ae84fb0034131827c8913170403482810dd2197222ac18f031a2192128c00b04a2091c054431f801616fc2dd821d0be10c0e2978b4a85f723cc55182da85eb093466d889284fb04b42d890b484c706648934183822a17042df85750b020bec3668337147905160cc8f2103063e72066c0cd06c200d408a81351fca0bec0a28288847b08f4121c2cd10d614d4446423d941a250c16f8d22844b227c47f803110f9066e68685c91a7905e6023888d11e623e44358033141503360bc8361006a045409a819b0dde03342c090c30512124c302419b82f20d8409a819b04fa430a0cdc0d702f2170432f8661093a15520bcc36101ae00d408a81350b822cec15d82630afe066c06681790ddd066e1318b3b0576090c1b48035022a1aac0cd82250c0e116a112c1350afe0a2411284eb06c21bbc266800d02160da410180d7054a08f44878953116a25544a5830305e908f61b081350dde0da4101819905b62a8c1268cfd00820264598422586c204d4377857f05121334006810b06d2080c0238635044a08f411782cd141908f604c8cce844b035c152890711e622bc4848aa31049066e01a8135022a098c2bf828916760aec121836106d2080c06b83590b82002c32f86610d8213ac0c280470336026431a871900f2105c11280c5047a1154166831f11f5115667281b319d5098e59d82bb06c2035c01a81150b823f9413186610b660bee2e085bf0aea160436b4263822a0d847f28b3b0576090c1b48203006a04d42e085bf0dde03347268b310512066c5a6863504c50bd629d87cc84c7003408581990b7e16ec30e8097008208bc16d8a0d15460b3467e84eb049b1224460889e845f002c03c890f116a23cc4a8895510e201542f4822e8487003415e812c844b035c1ac81350b8229741f581610e32318c0bcc5b30cc103361b0835913ed00fe2e085bf0d9e0cdc12140358b16098c01a8115007e04bc1268225088e17f422880d70b7632ac2d585c103321a9c35486910dd20cf408d82870e0a0944066825504b605e2131c035022a00fc097824d044a111c2fe845101ae17040cc85bf0d9e1b3459b8505018e096e6628edc849b045401a803f025e035c2d585c10b761a9c348833d049a096c283824284b7093408a80350b5600fc06b86a90b7617043538691067a2ebc37480350b3a045409a85c1001a002c2df81851fca1b5c62790c0849b045401a85ab007e035c2dd85c10d4e1a4419e812f088211241218baf06f9090e2e08199001616fc36786cd166e3f940548363044d03466bb81f91b79031606880c5122d05ae0cc8242825f16ec2df87610c3100fe01a85bb0b3a04542df803f0c36186420590a4807f00d408a85bb0b82) (ReplayFast.packedGroup 6 0x23dc0aa8902845743f40b2890a822b06646f682151c45033e10281350016092c14480cf0896296403d8317040504260cc800b014e08a40bc822b0219033e09a824b051200dc0cc800b213a033c11e8441014e0c8422085bb0b7e18740cc8251049e16540ed40cf840a092c84e8135051210b40298037006a002c355807b062e080c1188369049e091c06781bf022a0ba408441bf8b8216fc8a986ce821309f400580a50b82197c08481bf053e0a5c12d8946853f39ec47389c9110625444e58189065a0adc05d830120a90a5e2e0865f04b625542f38e2084b737e46ed82731c4906fe4948939127a21bc12d89308213170432f8135052e0424115821705e224a449c893d126224ec497853d0bce18aa084c13502120bc40df40cf806e002c102824b00f60c5c1018247049e0da484e8135051200340cc85bf0b76186c5fa80cf054604a40a3810506fd09f6467886b11e2242447d890511e6021412dc3010bce10e211ec03509ca08f2128c109049b011400580a50456043447889050bf623f2125c0350b8216fc2b78bce847b00d409a85c10b7e11242d08bcf0511066e0cc81dd0486066a117c29711be21ec042893284570a5c10b8932844b38b42e48dde837f252442a8edc82f3066412d410d8fee33ca084c0450332096c00580a5119e21ac70e88f080ab06641254037806a15ec01b85ab09ca014201fc361038900de01b80350af604d439c8288806f00d408e8055006e00fc18981350212430a01fc03f06f903362e38d38818706646a58d4d052a356201bc055021a00fc01a857b0b8200342df85550456043c41e8037068a05e436b4037821a015418d81350dde00d42bd810d001a01542aa810f107a00fc0c2803709c608ac02180cd0332190c24786550996199c0ee800d0aaa043c0768043059e06fc1668d230186225444b825d1125030e2aa80ed0ed6262c26f80c2837f22340df8906821b015401f8225021908ae09a833708f64312112c0350af604d427182890b8216fc11281790d9a1b541a2847a844b00d409a85c10b7e05b486286d513d20dea086c043026a17040068199021e198c86190c506c60d840ec823c80ab00fc01a857b0b82002c02a807b021a089411586630306003408580f2845700d409a84e307ce0a22112c10d0016015403c807b00a600fc06680350af6094c18c909d040608c41278225107a110415a4225801a042c0218199030633f444688f5120a23e443584d7055610ec887410d8016015403c807b007e04d4006810d0db20b1c1f48ba504560b520dfc4e10449043601a857b026a170400685bf14821b3c36a8b31037e0a243e584e7021a197403441bf888209441884179872608220a7c44508960f4209bd0cf051103ce0218199086e33f40bc4055807e066402181dd040a03cc47c888d11de21ac457803300aa339a079c043059a34e42e38d0c807f03cc01f827d006a15ec09a84e50512113c0df824d023a16fc00582f108920f442e081371fca1b5436b8b31015232a437783070cc2122c1824137801a042c2bd813509ca0a24224844f05e217040cc836306c2278c8598205018a04dc251814f061e197c1178cb105f5053e10280c5001a042c1d0829f117a053c4b740f3807e09f401a811d026a17042df80f302e2434c65140f3826a003486c403f84fa06fc1268035023a16fc005813505e215ec272828908920f442e0800d007e1afc32f80f304124362079c135001a042c1bf8463216100fe13e81bf049a00d42bd813509ca0a2422782f1019a17042df85bb0d12186401f86c301e60d6c1b185470cc2118c1d18b10856308e4122886e84fb002c01a857b026a1394144844900fa01ec18b82f104f906fe0058135006a0bc42bd84e5051211240df807b00fa0c5c13ed09d056a080a0dfc0d7006a16fc005813505e215ec272828908920f442e081bf06c609f47f286d70a461304353427d81ae00d42728348837f035c01a84e5069203ce10280350af604d427282890892113c178800b0b7e16ec30c80f3007e02a42fe80d1018a0c6c0b840d1840a06646aa80d1037e3602126c035026a15ec272828908920ac412680690cb20dfa126c00b006a15ec09a84e505121124178844f0b7e0bd403e811d07a216ec126827d0e121862158c0350af604d4272828908920bc400582b100fa0bd684e8311056b09440c242b1806a04742df800b026a0bc42bd84e5051211241e8844f0b8216ec1268619068a09f403482b10cba08247ee8c9e856300d42bd813509ca0a2422485bf00160bc41e8811d0b76113c1268619068a09f4034865b06fd09f601a81350b8200342df8c0908f6082464f90430da9093601a811d0b7e002c09a82f10af61394144844907a21704006824d015205fc07988071816302423d82091935093601a811d026a0bc42bd800d030a2cc41ab8359007e0a0c0b882810457196c0864183849a0bd445a4137833233f406488ee822b19d438c40f383320d0411340cd824e00d201bc5bb08120e6201ac135006a060c1448b1b006e00d409a81830512033408a860f04c603cc85a8b3a81e700d409a8183051200342d84037806a04d40c182890b82003401b847f08d501ce2c88f2f15ca3a7a01bc115019a060c01a8135051209f433384cd0b8200342dd8493068a2cc4282868d023600dc076807301e6))) (q (q (ReplayFast.packedGroup 6 0x15e01f8035026a16fc2dd813f05e2015c2bc80d304f309740cdc2990c45015e01a813f09ca04d4178803f0bea01d401b8199001616fc2dd828904b610b42248c53089e276430c861d0e12304c7e586ef0546316c0cd805704f2237448b895d1332265c4cd88fb03120ca417e85e90f8509e62e0827914520b6a02bc8d5121e21c44a88949128e021c02b419b826a00d409f84e5051200fc4ec85bb20962e3a09fc135027e0d8c0cd86ef04960a2c14442938aee15e430c428ba19e00d20cdc13f06d20d6c0cd803f006e00d42e0800d0b3a16ac14584070d5204a415881471452132a09fc19b007e00d409a85c1052e13a4203813f06ae0d8412e82890b1a0ac4265828b1452051a145c0450516031c149413f806a0a5c274803f026a16fc2dd813f050e1c2415b82890aee0a7a15bc03f0e1216fc2dd8225066a0ad630d84450c4504fe0cd8297007e00d427484070b8216fc1ac80d7027e0ac415a84cb06fa161c2318a7c844b04d411242b5826a12ec54942b18b8216ec513429f81a60cd43114297833600dc2c2425d84960c3c06941bf863606fa0cdc03f006a17042df85bb03361c2419d83330c36188c36b84450f960df20cdc035001a066c08f810f006a138c0cd800d023e042c01a803f04ba04d42e08a29052e1a0c0df831b0ddd0a5e01a85bf0b76132c5a2859d0aee2c4a0cdc035026a047c023837d09c6127c1bd84bb051211340cd425d896a101a11ec2e701a5076609a8464807f07641b081350dde07641ac8035007e0d845af89f683b300d401f8b5f03b20d6c1b182e7007e00d45af81d9026a0d8c112c5c10b7e2b1a0ecc03f026a17042df81d9050e0ccc56341e58ada05f20ecc03f032a00d409a85c1001a066400585bf06ae0a8c263811f096e130414481e5061e0c6c36b810b0a46127c0c1822503b107960cc803f06ae0a8c01a84c7026a12dc14484c1023e06542e0800d0b7e06fc366810b093e148c0c181e5044b113422480f283cb066401f82a3006a131c09a84b70512047c0ca800b0b7e07661e882f1088e03ca0cac0350b8206642df8c0b057630443dd82830d060c5436740cf8332085c10a8d4a81774454067403f817600d401f8135191904de0cc824903b20d64113410384263a5a042c8d1010a21b2065c28905e2433a05dc035026a00fc1788577088204da01fc037026a17042df803f0f0a0d5c3778e5880ff06640868dde807f00dc03f803f148608ba01fc00b006e02b403a8195007e002c01b80ad044a0b7c496821503321a7a03fc03f001600dc056807500fe02ec11e82250196040c48c81e5126508f60058037015a01d40cacdd30b7a24340fc8dfa820739ec08188e7139224844b28939031215ac19482ad05ee08cc63c41038bf62434469892b05ee08fc2b5825d101e24a444880690206052445940cb92f224b42fd89708177002c01b80ad006a035c54a85fd044901fe01b803500ea00fc069822f032a02ec0cc81dd001602b42dd813504b60e640288135089a032c0b8807e81770ac400680bb047a43e409441958b7604d401a803f01a600dc117825b0732002c05680750b8216fc1b18361053e0c5418986d5038a01fc2268e0b09d2333a03fc00b0b7e0f4403f8297032a085c486893307f22a3a14fc03f006e0ac403a823d06c20d8c2dd81c50175096e27284510511034e01a85c10b7e15bc88e40bb833220cc4968b7504ba3a9201fc00b006e02b403a80350b7602ec01f829f01a617f419c86c105ce0d8c1b08309038a096c11e8217222a2dd476d425b84b6045449440d3801602b415a807f01a608bc0628d570b92352215ac135001a002c18690c505ce05c41ac807d148a114c14484e3141d0a7e05d80350b3a15e431785fc849b002c056807f01a608bc06280c2807f04d401f9045049500fe05d8037006a04d401f8209961e0a2201fc5bb089a112422585fd06720b9c1268363007d02ee10480bb001600dc0568035044a08bc226829f0496014214fc135208908f6494894901162352104c0bb06f506567de8edd15923ed205dc075006e06541b1830f061a08f405d4195806a00dc03a82e706b20d6c19c8a45053e0ad41bb8035001604d42e085bf07a208240ca42b5801600dc0568075026a0034088810f02e20ad403e845116b10ad6593823c853f139400580ad094204d400685bf218602ec1eb84490b420ddc14487d10e4a0a7c11780d5007604a214fce151752386a05dc00b015a01fc5a3822f018a355203ac035026a17042df8205017601d4038829f09ca1144144856f0af20c2c36b42b191ae257c045892a853f081405d807506f50a5e59785bd1265080e1098cf2817700d458780ba82cf17247b4410d842a3742067c93910de24c4158862514f20c9205dc0cf063202ec12782028177427408680cf017609f41028319006e04240228041052e00d409a85c10b7e059c144856f21ce1b5a14bc035026a002c2bc8289089201ec09e90c284fb00d409a825385e215dc115cc830511043605d80cf0632094c10281ef006e00d409a85c1001a066400585bf0b7642740aa83210c3a186c5fa82f10d7e1084022840708822d1403d846d218604140868243147631b468c4155814e107c4ce40bb819e0c64129820500a621ac6158905087e091401b88cf0d5623c404280bb0eae215c11586c10d7e) (ReplayFast.packedGroup 6 0xdc03e80ad044604d40aa84530512034c12e82e680fb00d409a81990b7e16ec03e828901a60a4c02b80bb866a216203ec0750b7e002c09a81990b76162436886190c3a1c247e58c1300aa0a8c03e80851222030c0b880c4810b37ac0fb81f91aa500f601a81350b7e16ec106827d007a015c350861c807b002c01b820d04fa02b408a820d006e00d409a85bf0b7600f402b8289020e16fc2dd861d08a608ba02bc5770af2188a01ec217010601d401a81350332002c2df8213007a15dc2b787d11e1a033c78e84c30366051201ec213017e085c03a8037026a06641448f1d03f22344042808b088e2462014c075006e00d409a800b0b7e16ec02b80bb041a00a42ce85770ade15e405687d120f617f4077822f04aa035401e8399019f02fc0cc82131e3a3c3478381f907e62462014c0bb041a015c01b8035094204d40068199001616fc14481430b7a00a439e87d109f2034403f80cf042a171c6f740cf9c56033c70d40d1801a002c39e85bd006a12840cc8217017e084c7898f1d019f039423090e115b502fe10b8199020500a609a8289006a041c05f80370176083409a8289028601d402b8035001600a41cf825b089208bc03e807f01a2033c2fd8919155e01644c840d19c5638540fe80d08053015c01b80bb026a0a2401a803f00ea02fc0a785bb073208e4391820d026a0a240a1819906f60f9c0ef844d045e2f9c03f81dd0b2a03cc014804303b6237c43d8a31023e0b54196874712be252415382fd0e59053e106814311a2246404585fb01df01fc2e38e2a817f00dc05d8135051201d402b8035017e03bc0a78aeb06f5053e1068143026a239c4908c8d033216ec4d1808b00fe03cc1cc83a903b903be10681430b762a9c2258449089a268c4908399045e03cc03f40bf826a0a2401a83dd026a002c2df8c8d07a102ee03a8037006a04d400585bf017602fc3e8851d051203bc0a7893881df04d4144800b0b7e1f4448680ef12661edc223893110de01f42f580591b6903be09a828911a6066400585bf07da0f44224844d10de08bc0ee8029008628c408f875712561e0c5f640bf806e02ec4698075121a015c01a86ab01de16742ac85770af224cc49f833120f624e42fe823f08661bfc42f8747104202fc36585eb126102fe0cc81dd00520974125859d007e1b9c02980bf10de09540ed8359047903be03a80bb121a015c01b81350b760a240a180ef08a211342298447126224e449983990bd6042e08581631efa0fdc7b3416387f20fcc7cb413f9dca3b141f88eb6821703cc6ee40ef828624342dd80ef154e1124499822f073203cc6ef8dd707e23752079c0f303f2381a079c1f9146a38aa077c19906f60eb40ee40bb80ae06641248279044d015e01b8035026a066400585bf0b76015c05d85770512064c222861b04923f2c0ed40c981c20b7c16840bb80ae00dc2df85bb162616fc2dd86190c4604d40cc800b032604fa02bc037006a04d400685790e121c0c3df828900ae2a7454c834e80af04d401a8579051206642df85bb00ae187422784530b2a331a02bc135006a15e40838288807f00d409a85bf0b7600fc02b80bb01de03cc2bc80c90512095c30e810785e2320a079c0ef0176015c01f8037006a16fc2dd81630c4615dc11240ef8176015c01f8037049203240b182090449032602b803f006e1c2438181068177003401b803509d200fc05d870300ae1c2451b8128817702ec0768069006a138c2748183026a03cc86140bb817603240798057007e00dc01a85bf0b7603bc0b182250aee066a079c357037d03be09a86ef006a13a427180c90176015c09a85c1001a16fc36790c50b3e043a064c057007e00dc384870301920da408340c9806a00fc02b8579017601d406484e909ca03ba064c1350332002c2df85bb05120c8c31681dd06c6092412a861d05e21104382807d027a05ca05dc057007e00d40cc80f3021608ec12687090176139417380c90935093601f8035006e015c079810b0476082411284e501920664126827986b2076a126c057006a00dc01f80f304120894272823b021603240cc81db06c20b9a112c135001616fc2dd828903260ad40cc82248327102c0c981548477042c0798057007e00dc01a81350332002c2df85bb09d20b2405d8aa102aa1ac430d8225866a1ee2104c0350b7e16ec2bb82788217015c079859f001a082408540bb80ae00fc03a8037006a04d42bc87090e0602ec144420980ae066409e81dc81e703cc0b14195857a076a0b1c057033214841124149801a1704015413f9f96331a079c03701a6015c01f8075006a04d4384870301760822064c06904aa03ca05dc1350332002c2df85bb085a041c1b183690c5a0dc412482550c3a01e40ee82f1088200a438280c50dde04f405d8d4701920212083ca37001a2a641914057807e01d401b8035026a170400685bf0d56015c0348195027e0a2c1418a4505e60c4c18a86cf0e062a5409484e9020e0a240a488e1119e23a446b88eb09b214e432282a902c5052621685f5052e093411d88f7029222ba11dc32903120a64154823b0f7a41a4490423b831208ec39688210c52231c0a48978849b181c304844b04990a6638f8721139d0a5e4ac8149116d0a2e02b8195006e003489d413f80d200fc01a85bf0b7615dc2bc80d304ba188c87c833508f5)) (q (ReplayFast.packedGroup 6 0xbe617c8dad03ee3b4217cc1fb05f10c461d1837a861f01843cc430da0922ef466942f78bba2d4c2f082f68223291c088430b860e12146f8889906f50c1616483048613340464587951fc10c1e1f08c7e860b12f45de43038ade15dc1e64301809e313a17ecbdf05110bee5a9854502010bde2088c1707ba0e5c17ac4b505110bb6320828906e63c8a174c67d097e16e41ce42d785ca038c16b42e7874e077a16cc0e305a10b5e28787a285ab005c00c801119e90b3e28780e305ca019c3d187ed0de23f9c7fe8622859b07ec58042258a320892164c2c917ba103c2e68399219a0b341bf42c9881e17341648399219a0b362e684290af22e02165c57317010b2620785db079a0b24866856f22790b2620785cd0732176c51282c9079a1124589870708510b2620785cd0732433427285db0a3a145a09cc2b902710b1e2e38fa2849f093c16542b7809e0bac0b084170a8a02b40c08524812328442758288808f04f4689804704aa02440ed82b586b206120ebc29503ad0a9e2d18c08853f00941fc8aab199100b614a82e100590a660c88d8a83af0b7c874418b80520f120abc1890316055a0eac4e91c1503f62688656807300e4094408f84263ffc397407b80f201ec0f78ccc80cb0fdc10b904c80c300241f1903316e201845718a2306d62da41d18411081a0dd414440618b5e16dc1e38650800f16dc00482d3000e2dc41f18ad50562222a003c00905a60a9c2db829901b201941cf808f08e20dfc1eb83e10f2a2a1c076816d1d6a31146b9815f1d4a001c0108027004a34347498ddb075e174c2e781d705123b8476e8415094e0f545408a890ae617dc5454007802e057c239847501fa1f14049800708b21dd43a7900302ae018416c8b6681ff00840138d0281fb005c5bb408f950e0a6475a80ed00ca0e7c15385b701b2002404784a708ba1fac7f4838707da0f541e885450b4205b41bb8a8502be35ca047c2a70b6e03640048d731dc2005c2e98e93196a3f6c3f98fcc80cb0a9c14c837b06fa0f5c23882b51bb63ad406c8025150e0a7c15b8c451ae63b74770823f002e057c60683f90ba61d8c397800701fa03fc3c98e930ea61d3c80990ff04320234047806506520bf40ea429f804a129c14f8d72856f172c77042b586fa3a9415a8d73150e0a6475a8027054e11c400482d30b6e036400b8cb501261fcc3b1845f201e13e413a83d51dbe10542d942b5854e0dec1eb837d08e20024169829901b23ad46b98e931db6174c770845d0fda17143a88edf03be16cc71f84150302005c0af9121014d0ac6004903316e22b54157ca1109d60aa620a828885330a64153c0eb1d9d0a6614c847100120dfc1be9033212610a420682a71dc617745cb83d4854f002433c8edd053211c41bf837d0852103424c8ee1192234348198d7300223b6c1eb80d90a1e0a9c2db85d507aa3a4c2ba801f00ea1cfc6ed8847173617bc35a42a78a1e0a64238837f06fa10a420684991dc2002433c8edd01b20e7425082e522250a6600680d9053244247708edb13ae3b8c28787010fda0b947f38c4d0bde1d3214cc29904d20a9c77189db1d490a9e14c826905263b7c284814f1d2635cc543900f1d4a1d947e9429f802e06e214cc0090cf23b741498edf05323b8c0a78d730a123a4c00682970c72199c54380e71832057c7528c612126198c14a90df17b2299214cc50f0de61c043f6884115da3a9214bc5dd217d0a4e2e28eda85170e94257839a8507004c681427d8026344213cc3e305d50976209828884a70e94259424d84963d2c2888f34849714342878f4084930d640f1423f802e024a11ecae1161a2aca11dc9dd0e9908be58290ac844b144c144421f8afe0532104c2a1026107f62ea81e5992e0e9c0df8c23073106fe3b0862083370cbc1764183831a0d420b9c4cf060505960708b3282c717545b9414f809a30520a2c5cb0e8904561578354821710441c8410981c6281a083c0e314dd040e073916281e70cc40f240ef8c82300a06ac4ed0d49034e20e8bf681a313ac55b40c58b9e087a061c5d115e902fe0708ab48177182c0e04075801202b4053807522a2421203ec5c71cdd01d60048c53210d015e2e38dcc807f002411080ac807b15c489f403586820cec0944029806a2c3c014403781c20b7c16b81ec805300a401e8589005209f403e8083006e00d409a85bf0b760a24069803f00ae287c117403f833202ea01ec02904fa00d409a844b051215e450a402984fa01f4041803d005201d401b8035026a06642df85bb0d5600fc1448579052608a447888d3126624e42fe893f0f7a10cc0b2855d10bd00fe2dd827d0b3a031401a803f0da202fc224904b19162e3a05fc27d0b3a031436885bb007e02fc01a407d806a04d4129803d00ea00dc01a800b00fa030c062857901a6034405683350f0903460cc8229121a17f46ef81f91c55031601e802900ea00dc09a819900160a240628449089a01140538109045223c2062c00b018a314c1bd40cf8bee05e2062c5bf00160f440cc85bb045224344998931127217ac310810a818704d4350807d0b3a034c12e8f170c6501f601a813500fa030c22582890af2082406940c380fa00fc01a81350b7e16ec14986d10512112405fc3991fc2132a03ec037006a04d400585bf0b7601f40aa80bf0526096c1bd40bf8016) (q (ReplayFast.packedGroup 6 0x18720a5c00d0016455c4b8819904523f2c30483430bea25e402a834f04b221d20a4c035005202044bb8971001a002c03491570ad606642df85bb12fe052419882291f96072c2fa861912b20354430878b02950356014808112ee01442e0800d03321bfc83786ad0cce0a54335897d190e25ec06a846c82973f2c0cc8c130052020409a80f3010e052c43a88b90dd61fc42cb8c5921850346006800b005202040349157026203440e5814881a300a4040897112ea00342e0846f12ee16ec1ce83ff070625b401a806902620afc0059157033203441148c130dd6206c16e85f510ea25e412cc8f7010e1fdc5eb40d184b200d4014808112e225d400685c108de25dc2dd839d07fe0e0c4b684f300e604d42df892d042a034430e870b071d096601a800d00d204c415f800b005202048ab81990e560a8c19f814880d300a4040831b12ee00d40348b3112fe17042dd811d023625d434889590cde09648648fb284b3097c2878f8a80d31704006811d08dd00d60148081001a066400585bf0b7601a412c8307006a188c115897122ae24b4296831b12ee3c24068c0290102084c068431b805204d42ba8526806b00340cc85bf0b7608a401a891a860f00a40068b310256178c094425980d200a40068175025604a404885e303960524115c2df00a1072e0cc85bf0b7608a46098fcb103618620a4c029010225c42df85bb125a188c296808b01a3385412f8e30812300a409a8c3480e700a428080510102066464382df12ed01a60148135001a002c2df83d500d2149441a8575025501a62df800b07aa0f4428c83070b7e002c1ea8519075901460148135001616fc2dd822b00a2052410680690b7a072c1e8861d0c46112c2b98289075a1492034c149041a01441158029026a170400682590a4a01cc154905b06de014409a80290292083412c8525045601cc1548483001a1704235848100d2024401e80810016034418d8099071a05b41e2896f12da456443a894317b622e2068c36f08f901ce1b7800d0b82014409a80290292083412c852508d608ac2df87430102002c1e880a9078a0344226896d12e225d41448383090612040394259801631f20a4c02900a2096409a856f0a4a118c0a44259805202041e2892d00a208ac09a85c1001a0e941f2857104b214948ae828887cb00a404083c50456002c2df83d107c6081448983c710323a9a1e3c1f903ee36321d7c20512250e960148081078a25d44968051045604d42e0800d001616fc2dd83a50ae62de429283d1073a25c423580d112da0e0c79443a5805202041e289750b8216ec343874b1ea50d261a4846a83970dbc0148051007a08ac2b8800d0b8204d429281cb08d50dbe09a80510ade17040148525001a118c01541cb86f6024600585bf08860242028c3a5005202040e5802901020e941158051075e0dbc16d85bf00160f4c1ea83c5078e08345bc897f0d5a25f429589130332143c50d8ea31df21e6c7ea819f0c190f1e1e2822b05b616fc00583d5074a00a40408199125a143c77c821504263d1c20b8df6875f16fc00583d5005204d42e0800d033216ec3a190cd081a0e6c2de8229115224dc4968ad90d661c4449f40518b7e04d4005822b07aa0bc42bb8c9900a10dbe11582db074a00a404083371e4e143c4bb42db8b82003400585bf102211ba13bc029026a15c4293422b84ee00a409a85c1001a0b6c502857705e2149c23684e304550b6e014850101020f14126897684ef00a409a85c105b60dbc75082770a02149c514859b078d0dbe16d836f074a00a41d785010a2206640ee881712050f3609a837d06fe139455243af85b617040068a29005611fc1d783c7805204d400685270aea15bc19243c585ca0e921b7c3a50052020409a85c1001a347c12f82e50a02149c2b78a29225e28341b742db85b60f141d78277874a00a404085c1001a0b944bb824d1452065c729806904ee3cf21e2c2db074a00a404081350b82003428085270aea15bc51486e5225e01a403983c51ca61b6c79e427784ee250a039c0690052020419b807312850f161d2802901020b94034800d001625c44ba894307e60e0c516896d014e00ec09542db8052020409a85c1001a15441e285010a4e15bc514912f00d23aac4a185c505b50f161d280290102097c75043af874a00a4040825e875b1704006905b096205360a6812a874b00a47aa43a3842e0b42123c0e50c96193c6264227848e315411342e981d612fc7fc839705d216e41d1857518d211aa1d0c4bf01d60c921b9c147057e0dca1ccc4190e690e4e248903287231324098438f889e0a221c6c04d0a9109762ed83cd080609721c3c2e304c90aa620282a886f30ac47f64317842e08546f442fd862e0bf21bac5f5042a260a1b9c0eb20610dc60048a4a86d70a5487543699e26386a18bc47f074a0de217ec369077a0c5c20682fc86d30c442db837f08fe12141bd83a3051210341ce433986722d4a192c38f026103a6192848d01d215142b890c086c703ac1c643578a96250219ac5b918c20cd432e43558512139c2768b3486a3025c852434988fe08921a0c101067316dc85d433785be0b947994335862a1bb2199c15f1b210c9624680e908d10c86245863b08cd0c6e04c80428633138c6344311897212bc1838311097212bc1838c7106fd0c5e1de82250799) (ReplayFast.packedGroup 6 0x2f5a020c029010200d4019803d12fe01a44ba89710ac6020c09a800b125a02a4296832f20de217c3f3835312da11442788288807b00a40058717145e38ca019c069006a00a409a85c10b7600cc020869116f215f454f8345028600f41444041806601a400680410afe04c2020c029010201a44ba803312b2031c4bf866f0aca1c7405e8041006a020c09a88a912da134406882a9051209dc067842d088e11142208977125a21d44bc896f00b2063c122853117450346034800d09ea04b2063c57d0e2102f6014831d06562a7c4bf404180520204019897b0082225c034897512b219b415684d3006a014409a800d0262028c04c892d10ea063c05e80cf046e01fc15480c71285033e0348029010217040068277140a01cc0688976818f13bc0a08486817b066474d82151dd901fe390827304d631ca020c069001a04cc0964033805202040348975006a01440068199001601fc0518099067a24b443a8a9f023608dc4bf91590e3a0cbc01982a3146e035c15d88f7008225ec3a589430062082c1358d14806700a4040806912ea002c006807f0236456426a8035014624b419e8a9f12fe0cbc2b2809910ea08dc2bf8083026a17042dd866715b222a44b6843d006602f43ab818310ae1fe437e84ab08ae13ec292897680ff0a341f68029010201a44ba80350106014409a85c1001a002c2dd91570ace01fc54f897f066203cc3c3878b0ffa2184063866715b241bc09584f50552106c13b8a0500e625dc1ff821514a6009c80684d101ca12aa063c00d0332307a03fc029010201a44ba800d0016455c2b380350106170418e835b067e0cec0be897f125a050c3c58861018e04ac03f846f12ee425401a8029026a0aa420d807307fe034410a84a71cd614447c440c792fe25d42b3866720de17e422d897880ef002c056833b0f0901a6014808100d224b403b859d0aee15ec2bc89710f0a25fc1ad80c70bee18cc4bc40c780520204034892d00ee15dc2bd8785067625641ac857912fe00340059157066215bc2cd85bf026a1f442ac803501060354430878b01e501de014808100d224b401a8135145e25fc0448289029225c403b8453018e25e409b85f702f223da03bc029010205244b88069125a28bc4bf8035026a002c053817f00ee04740a985a911ee033c4bc4149826a02241448029010201a44968a2f12fe00d4041800d0016111c222844102d621d44bc915700b2295c3ab81058f0603ca02cc96f03320164113891280d301a401a820d0016049c056808709c604d4178837c80d3083401a8029010201a444b84e9023a021e09a800b015a050c2bb828880d300a40408959064e083401a8051026a170400685bb02660634155812914b605fc619897f0e3a02241448069010e149c14a81ad12ee23dc2af80d109821a248538215041e41bc4318b2905e607d4127891281a300a404882150a223f22048c2151f39022627183cc810f00a4040897f041a00d409a819900d2149c4bb8f090a5a17e44b8844512f101a600585bf0602101422680a880ab170400689f0808710ec41b403d826a17042dd8c210b061a3201ac03d006a00340448055006a04d42bb804308020bd2021c03d006a15dc09a80430b520bc4250805507da0664043844700d2090c2608d191a56080c51d8614808700d42bb803d001a010c094818506b60d641914043806a04d417884a100aa00f41f68087088e100403480430982024415e90b306b628da048c043051a06641218d191a56080c30a408783b200d202ac03d006a04d40068055010e022610f812a810f15dc17a842280ab1d8401a403d806a015401e8761010d00f60148035026a01542e0800d0112416c144844305b600f41bd408980aa04d403481d280ab014416f80350052020409a8199001616fc2bb85710afe01544ba897704fe22e4044841307a608a4496809108b225cc08283e302d902460cc837506d10226014808100a20b7c01a857112ee01542be857701c217042dd80730112097c2878e0f03ae43a44f58f8a811300d402a8073001a00a4040805105be15fc2b889770aee0384098828d21d2385c2868e1e810f04d42dd8289084613a4279839a80ff15c40444069805204d400585bf0b3a149464c40558b8200345344035845600d40148081001616fc4b8806907a20f5402a892d010e024404483df00fe0eba048c029010200d44b88069001616fc1e883d500aa24b404389750b760e7400685190ae615d44bf86230a5a455c0458e091c36129c3d44089805204d42e0800d0a4a416c144407f83de16ec1ce800b0b7e0f441ef844d089201fc162408783aa0f7c226820510ea244c03fc089010901562df800b00d20f541e88029010225c401a81990b7608a46098c2b1226015430c807f0896075202ac00d001600a40408c2922ae04d42e085730686149402a905b10ea1a14043808480ff003400585bf00d20f54614814880d300a409a800d00d2034429380910ae601fc0a4c1cb026101fe06881350052149c2b980910a020034005808100d2455c4b885bf0b7624b4311852d011601fc2e4912f1c590346006800b00520204034915712e200d409a85bb12ee034427481490af2178c144814b125a022c12c871706b20d6c16e83b512de112c2268449038a094216ec199062e385212cc13509d20a242df85bb0b16))))) (q (q (q (ReplayFast.packedGroup 6 0xf430b89710c1225e4219872300621c2c02089590cce17d401a8083026a0034005867512f60ab40219157014e06242b5825b12da0db426e882f10721f941ed83fd076613fc2938976808700a40408031007a19d44bd80330c2e25c430489790866199c2fa800d0016015408e883722b100f60148081008225640188667006617d401a85c1001a002c2df85bb12fe1a44344871d007a0cac06b892d043a088c14382f30086025c08e80a310ea45644b8861920e2054447b84550556218c1208b28808700a4040897f007a24b402085c1006216ec344869109ce25641958667006617d401a8083026a0034005915702aa15b404d906f12e221843c58bec808300c433380330bea00d40418029010200340058043069601044bd80590bc6049c4bf91570ada2f1a020c0310052020433b804112fd01660218031006600a404085c10b761a4c343805916f2181c496823912f10166014808112e200c401985bb0b821a4c343870b12ea134c02186670bea00d40418135001a002c14d807112da016402a812b18a613cc144405984620664496823503b623da02ac033006a00a40408609012e25e41228874808700c433380330bea00a4040800d001601544bf85e30cee25d44bd80590236456414d80690572063439084d3006200cc386870b0cce17d401a80830052020409a892d09fa0a240218971063e158c14382f300e225b43be84eb0a4a0adc4b9897700e61164255821116522002038c56307060d4c3ff84ac8087063439080310cce00cc2fa80350052020420b8607013209dc4bc887512ee10fc021817312da13ac4b9405980520204018805512fe19dc4bd85e312ea134c01a80330e1604d40068059025601c427e81d280e300c433380330bea00d401480810016185c3048971014e25e42cb843311ee1dec51c4059801a002c014808122ae00c402a897f0cee25ec39085e312ea199c01985f5006a020c02882a5057e0aec8ac894300b20cb449680698c2e18244b88979086620da02cc567031205f43c387830fea1cec136880280ab00c433380330bea00d4041802901021704006800b0b761bc40208687024e455c2b68054808300cc01a802901020a3401886670bea020c006800b0cf625d42b280410302455c02ac331178d01063788033006a00a409a85c1001a002c2df85bb008211bc235852709da0aa41e8822508961862020c03500661e74014808112ea00f43788135033214944bb816107fe321c7e7879120120104144840b025e25c4227838312d9010606b803100a200a4040800d09ea13b434d897314a211642548260807b1bc40198035026a16fc2dd820d09fa188c20f8289069a00cc01a8135083e00c42e085bb01961a1a018c033006a01440148081026a170400685bf0b7600c42d6897f007a24b44f984fd0c460cbc14484170132133413b887512ee063c11b804112b2049c1318975140a0a9406b82bb214e25ec3a5807f128501060148081006216b44bf80330b7616fc01e8623006a105c13b89770abe24b404c8875046e063c09a89f309fa0a24266832f0c361c742fa80510332010414a828f035a41bc47b885d10c6054412b90ab165225ec34a826f03b60b0c4a140418052020401885ad12fe00cc2dd85bf007a188c01a841704ee25dc2af892d013221d411b84fd13e617d40418135001a066c039866b06aa25ea01ec029010200c401a80a312e2025c43a843501060034005803d0392098c0ce915901ae23dc4bd824109b500f60148081006200d405189710b5a25fc01985f5010604d40068959007a010414485b112da02244ba8cb721e20d4a020c029010200c42d6897f065600d40518971012e21d421a818f0ad200cc2df85bb0c321c742fa80830016113c225896d07a225bc18d89770a621eac07e84df12ea047444b403d8062060401a403180520204018897f007a2f8c2bc872a807b00a4040803112fe00340059157006600d409a892d015a02940a18417083e181c2108277162a1c544bc84cd12ee0d641ad82390ac200a40408959125a0cb401985f5006a020c028800d001605f43c387890fea1e9c10d828f035a23dc2cb81e3152e4562018c00d001600a40408033006a04d4378803d006202b40a1841f051201044ba812b09ea1d2a020c135006600d420f80ca8063003400580290102455c01a8083033200f4020895901e61e1c3fa878b06621c740c4803306761cac10e82a3146e047c1b080d7057623dc8ac897b1286138409c811502de00c448988b910ea01c41004041801a002c014808122ae0cc42b686f1006617d401a8083026a16fc2dd866f0cd603cc4ba897b0f16139c06b8861010e05540c9809b051215bc62f80d4807b003400580290102455c198856d006617d401a8083178d00ce01a800d00d200cc01e8077026100f60148081007a0104388897f00d225d402a874b0cde035c131895880ab05d401e802900821c44019808112e200d4028817f00b23f2477680e1228a17243bb8fc700aa056c2878fae80b325fc29685f702a625e2020c035030201a401980410c9900f60198069006a170400585bb007a010434885810e1e1e140564041806a060403b403d8cce00a4040803312e201a401a80830b82003400585bb007a25fc348868700ee0cf408d915900820d440dd815310ea23dc4bc80310bee) (ReplayFast.packedGroup 6 0x35ca0aac63d0bba0554007418d9af6005c0448e46830705c40478027008a45243d0816515c2060c6f1818b1bbd060e0b882df20b105f62ee835f1dd2184c772417b831635da047c171008a060c0be8001008a038416f821515c24064591879b1faa06d475a817b011e06120bdc17b03c9060e022818d02fb060c070804502f90636022818d0046376a0c6d1490f422b820c2c1cf1a2905f60eb817d0592023c77641839baa0b246ef417f9ada0b246bb417d9d7a062c75c417ba2123ad20bcc2d519c6004c6ad4177802235ea0b9c0451d9d05c60228ea482ab001c66c400b8bba002a0a8c0eb1a410526421837e80172b543b0800a8223038c23884590221011602285dd15aa1d840058137008904062e38db48167006c6b240998b8e3d32022c101009e02240808149013201140278151003602cc6d541519abe2aec39e41458b9236c204cc101009e022407181490202013c02280270bba054400d873f229202643d08dbb028a36dc6378db482a335840a4c101009e0114013801902aa02cc0b581510292049e0708e5481671cf409380d9016505ae027808882ab04040228027003245243d081f72042177402780e3196a02640a18155028a2b6c7da41559ea63d3c0a2c2eb082e05120a8c0db029307dc00c904f0e661e843a890211cee3e940aa8ff08287171c7dc40558fa6409c02a41278a3e1904313803d202104060228027020235442ee8019029230348a4904f01c2049c0a18dca829307dc00c87a1204237e40a48e2313ea026c7124101808a04040a880270bba05cc6d58d8b0c7a147c0b88133003627d46dc415182a2038406d8f431cae050e28f864120c90406022816b02e6062c01381011b6e1e6c0a18fd5034627ba0b8cdab02e235820b9c2991b7505c628f906480ab015422e416f8b8e36320b5c21301c6009c2cc403d87ba152c28f816b001200f20b5c51f032e292c18c857918c505266fc81651c4d0406109816b03ee36dc5708d8a8133129c1af4097894e0b02047c5d1012d021e8a48793228d011602280990239011608e804500931774080851d05f610445a982f708520e5a022c045023a0b24043808f0092006400a8ce6811f007c0118cf28093038c8a487930f42012404791471c4501260e68cc10292339a022c11d059206ac2ee8045009e2d4c20882fb02021474024828907560bdc1cb4045823a021c02280af8b8e3882022ca2307ae0e9c02280190036018e6b08db505ce36e45648d8a808b084c01180e3011e452439981c70f421d440228af9015e36d40fb806282a300640a8416b991e3f8c0f3416987c60c04158415587ae0baa0a9c5c90b8e3dfa0a8c1f71521052e1388cfe829307dc8104143a2921e4c3d09147033e40820a0c0231522067c047404d809a04d209cc023011d04de2ee813596e20f8c56a82ef036101360268b7120662b5416982ae823b171c7ba40a98b8e3caa043c087058d012620883a9089a0e5c34080a9023a05fc159804881df3e9480c8fa8813317742d74087810e03bc04c8df10c4e0e541b84099826a173428f85b90bba026400483d519320e54206835708cd04d628f85dd026503be2ee851f01de04ce184832081df147c2ee8c3f0a3e16e42ee80ef025f00243138c9907c200f41be879508cd03be099851f0b72292c07784e31eee04d41e1812e826b147c2dc85dd1be2097430891408267147c2dc81ab0bba17d42eb81330012189c64c83e1007a318c33f846682671304525412f86161c1c631412d8b923d22093c5c71e8902660778a4b0c82147c2ee81770972049a043c08701323db44f08e19012e177403b86391f523d0c7d382951b9e03848058c2c810f17740438099025a0b242e48fac825b177404385c91edd049e186854d0daa0c14366411f88e2324208dc0eb05d9045624e81df06fe0e7c1eb8cd482070f2c1508b1d0b4e0e442bf90bc806b077c24e80e7001e01a41bf84490762168c0a08103181205a401a410f80da2b2a07ec2e1176a2ee416840f393da337c4fe405189820142074c7370775035e0f59101147d03563f790dc8017002c1bc40d180160c3a067c00b15ed032e0058296817b002c65240a7801641da051c00b21d9026e005817a8133002c3e740978016275a044c00b2039021e00590be80ff002c7f6400f8016003a03bc00b0b8501ce59f84bf01d23fe2002c3f1000901c60d08bee80db0fb45314069801604f480e80e7093a0dfc82b810f062600d202cc5d1074e280a023c3a7008d01566078bc080a706e46078b76808f344c62c804704aa0652023c00b001e2c8462484c5008d014600585d30c7e03ac39382a11b8e1a442b990d10d8e170a021c00b0f3101061be83d7073e08b201ec64107d6122c23f85dd0fae318a01ac55300da05c2019c4bf22a900c606e802984e2297a006c1f721d5002e1158035005204d42e0800d006600c4020803d0e161c3400584fd051212dc2828afe801701440148081008225640198035043a00c401e870d0e1617040218aff01ae0a1c179860912f21c8c0058055012e21d40c780830bea0c8c47b8ba1104e20a43af81d114ae014c0fb83ae801700a40408033007a185c4b8804312ea158c018870b0b8201043868aff12b217d401a8083026a00340059157065205f43c487e706a625b42788c530511010e01480810066)) (q (ReplayFast.packedGroup 6 0xb7c0af81fb149109be238870084d7143c817404f9dba013c5c140b187c61e5a037c0dd01ca38f2027c381048200d40058ee31d4a090476d82e1042a009c027806f01620f8c81984970eb902c671f80b11ae501be10a802703da1e6c3d08e3f1bb63fa460683f906ce31046b9404f85c2002c013838100de013c13583e316e20e4c64583cf076109ae10a8179019101be6ed8215004e0fe482c87a100de3432131c63b1451098681e8700812f008404b425f85ca418a12ece47200635ea12dcecf1dba129c37982d684a7391c77a8d7b04a6143c801425385ca3bd2058cc0d0f422a0a037c7d300de0e2c046839f01622dc46b9422f9bca1bcc6f14195832a094c077804701ca0e0412d8015003e1cfc3f987e1197e330c7e1850b159643744fe83b9099e158c21785370c610656077825301ca065400f8070832b03bc12983b300ae06542e6822f01ca0b8c81a87ad1a76210411e422f808e35020cac0ef04a608bc07282e3032a2bc2117c047045d096e1d980571a7d09660fb901e84ab127481d90f284a72d6c128c16301dd08be1d980571a8106ee07282e3176101b628586f3222601b407441b19f1a3b42038c00300e1065e7f781d281df00ac069c2c71d9d024614a8b6080e71e843d8822f1589015e02b80731e6d015e0cb807300ae01641d380d30375015e02c8073032e03bc1d3802b03ca0df42e684710122011c0d5805703223b2a048c1ab0452140404081b105c6143c6688091165906c67d081911c2d065e03981fd1e1504ae1718dbe81df01cc0158f8480e7065c0d8802b1e860e9c015805901de00ac61d8f108067011c767402b81d612fc0158033082242ec19c83970b720ddc235403381d60e240398033001e12fc015809f05d211fc50b403381d612fc09583a106c6435c019422781c20e1a039c22700e5093e10e8e3e849314441728a54848b1444172902e84870874120cedb036f171476f4147828e09c40db40c7a02a031c1ce423d8de6275211bc21d211d023e10683ed011d00ae11b802a84730b443d8822f841a08ba11bc2fd06220ef407582370b720d2433e423781d60e741e0800e846b164c2da840d085108ae070822a845b0b94168422b85be0e8a105c2e10745015e6f480571bad070e8ad81c3049242a20e5c1cb19f2005471b41cb8036072a0bcc17905aa005400d8ce0836f09d474c41479c6a09cc727402b828e00aa0d1c1a319de006c67641a3802a004c6e440038006000414a81a303522d8c0db414d85c6144405f402b81d612fc1c4814d0b7211bc105802a844f16e451441478b9a051a0a6c4bf19563fe4213859b0afe01cc1c483a0828f12fc1cc80eb097e0e24145814d00e60dcc15a8146844708746ed421f9dc208762e385c91f6d082e5148a1908fe0ba4192420387da02da100c0dd0479079e1ee837e83c7036c55941db87c20dfa0ecc5d104a5075e2e991428313062456641d583122db20e9c0e1228907461069009045d0676071819c839f06cc76841cb802634120e3c01f020d06563d990348237008c08340478236006c00c804700ae0b1c0e38c4b0329071e00d85c7158106ee7c790191f25046e04c811b004e071a08dc04700ae002c16380eb0c82171c7ba867d097e145428d811b2181065603f8d608237190433e8515097e321408d417d9fde409c57e40cd8a1a0b7c8828b6f159e02fa023c0cd02fa011c01381cb036903360be8047036a006c2e38107003e04740cb8d38815b05543aa408fa0a602b2031c01f0199011e0238155011d011e0238755011d011e02b8063008e171c0ca801f1a7106560dd808e808f002c02b808f0f5e06ac03f85c7032e073c0238194839f366c0fb8cfe808f01a4023815280c701fc00a801b0032366c0318ce6821301fc6d1408f839e042402b807f1b160064013808f1e99073e02b800b039e3cdc054807f0b4e2df41f6816f1e9e3d3410a83d90cc9073e005817b1ea606cc7a641cd8b8e39920e5c01b020d072600d801519f5014e07280528113012c04441c781c2071682791448377038c30041b98b9a02f20dac5c714fd06c62e681e483430fc45fe419f804e06f4621419d8e7e1f845fe419987ee0eda08dc47f023503ce1f880f280e31cbc7ea829500e206da0cac2711cf90426005817a80af0654084801500ae33ca0aac1a7035233fa02bc1950212006c02b806902a9065e1d3837b183a32420cac109031b069c0d18bfe83073f9c404417d80161eba0bdc5c71e71042605785c70046084c0648f4c820f041c238837f07ae04220b9c5c71a6105c62e48fa682ab172471241378b923d42097c5c91f21023e1ec8108807b038c06d8e6080171774005851f187e00f2024c0490e7900f600580490016190428f85dd08de11b42718133090a00f4181825d09820c32024c6410a3e1774097400b801605ca022c2ef16e1002e22b808f001601146b9804508ae023c02780490112005c71f40498092009c22b8171011e013c071804505be059439f904f0f421ec45708267051a05f40f581fb02f635ea024c457008a023c0248eb4811f04dc0228ddb0306023c1c0817101c2011416f81d721d20a340aa8009031a01140c58edd03270fe414f8c250da506366bd80170022391c68a8c49164204f42bd8b1113ce0a9a0aac17101c2075c0c18045031a01140aa418f8022) (ReplayFast.packedGroup 6 0xfc455489fe821301f4287820502110a5e7ca82931ea90a2e657800682270efc08981e183c21f047d5807f1cee144406d82051b5507861df8007214e38f45688df5051a3b641728ea3215a01fc3d881e11ae1097e146819c82270efc12f81128467143414685f5094e299c61c8b65168628841f683ef0fd61fb44158fe70ce619c42e486f10e3a0cbc27082b90c3e1a645fc882f10760bcc42b8b290dfe08cc3a6425f81c6097c568828d05160676286819c851705ec16f826705161ec212fc0e304be143414982971ec23974102807f1b250a5e53383f11e9d0a4e0e98fef204e2ff45b28155070a452212fc0e30526092c79f8f3b04be3d02149c1d30517409c7c98287894e019c7ca41c981c6072404b82871a6600840e24287894e074c813914900ce008469a409784963cfc04b8d1e82270efc00385cf15a20a34089825684e703340258272822701fc1398ead1c6e3abc6b584a702260b942158dbe84e72dbc5cf8385094e094a12bcea11d9a3b2c25389e481fb142c85680fd16c21ec41c28b4e840b07dc19941e384e2089a0dfc15f03ee143c6c8419d8b8e3eec7a688131f7100de2fa8036821701fc6b6408787ee008c0ce4075816a1fb2032c4110216034403a404181d627ea01bc007008200dc03280f300ae002c0fe8e9280cb1e3c0e5808701e6078c0778d0d04e606fc10a82df0a1a019406441e381e609440e540bb8baa02ec12b8b488397021c079803703963b0c00581be8397175476180cb048106fe0f18dd1030a340a043c205037e3a8c68281cb1d16007c40b8086837f081407980ef05be343411581bf170508160798037050e17544f08ea11d4e06cc102428781e600dc2ea89e104ff03bc12dc1631d8508ae0098e3e806f001c01b804180563ad201bc0f3008200dc757825b1d163a8c287868b00b23ab201bc0f30082015c6fa822b04fe096c06882871c7e034c28782e3205e00da144c1031af500de01b8d4884ff03cc020825b1d3a406402c8ef484b703cc0fe8040845703cc02080c38216015a020cea501e6096c07790a7018637d4003822b05be0a2413f806500810a2604080f301de429c280828a81f30b8c287801d170a452404987f30f621dd407c87008507040c68a425b818637d412d822a84e7007400f8dd084b7001c139825a8457345c0b68de5030b007411540c381e637d477180c31d4634140e581851d420b940df8e8b00da08160818eac830b3a8c2878d0508220b940df8e8b0b6a128488985a71d59030e06980811dc603cc6fa80070512140485382e3040a0a2c0ee8aef04fe012c0618b83019a40640c2427f84fe0a0a145c2e30baa040c0638b8d0de6058c765420585c605e41028e3b19ea06fc0b18e34840b05e410242839a1206fc747420585c6081458381fb05060fb45fe8b030fba1dd480480f981f205620fdcd6f03f63b12144c00704e610440688e3f05070b8c2878283050e40bc67181bf1ad10a1e3ba879f15c22e0a141c2e30a1e16d425080670fda1dcc8178d72806f143c75d82170f421e7c01b90272012117c07cc0f9044d06fe10a801f05b1068e6b68a8f066503ce0038eb48187174406180f3037e16cc120406580ca068a079c37d21262f340618c5c8083142c170806501e6010400f8cee82170e9c0f28c91077a042a13fceb11c76015c0098d0884e705e40688e390026341a105ceb11d42375c766805704160074684425b9bb6343400e820a821716dc08541d183a2024a0b6c16d1a2d080607c815883c70a0c71a41b7802235ba0c9c187048105de00b8e48827b2c0c086c47113bd014e253805281ef03dc38040518de6144402840f3841604341684007800e3b72074d12f1d91001e0038ea480a30b94074404f82ee3452020cdd11d3a142c032400784b6013c00380eb00a2038416f80f3027a01fc0f18041036e372471a82171562064a0dbc0eb001e340416f80e11d2608541008b2304e6378209ec13d036e38d4013827e836f03ac0078d01036e3a4c0138215019104f6075848d027a415c3d28c0884ff03ac0078d0101c20fc402082371c7e06de00b8d69040235e2079c2df01c203ac07f804101e601fc1f88237036e068a13bcbe90f41078e01280271ba1014607583f1001e340402881e301d6003c680908f05263b9c0d98ef083c73fcc10f40f381e60106246804106fd03ce07083f102f227f43e2809301e614441cf90091fc239240f18ef284e70a340c9426b9d9a00b4765413f851a3092027c26b000e3b041f8804f1d2208547608033027d09ae027825b05be14343518b8284b7001c761423797aa2dec3e241b797d21e84664413fa14e30da027cecf009e001c1c081b71d8a04fc11b8ee90796083416f850d209908de5338ec4836f3b0c0d985e5041a0f2c770404f800e177c069825b046e06dc027425b830e034c0708ee304b63b82027c3811d8a04fc65c8005041a013a12dc2e1094e429c889416d80263922003c0071db9053e23b80df1059001e0038eda809f0f2c77440498fde1c02003c2411d4a013c0248007029e40cc23880d31dc60b8412d8ee10e020f2c3f6820d20cd001e0b685dd0196061c06980071dc2129c0518ddb05be0a7a0b6c38101a635cc77181fb05c207ac3d08777006a09ac71f40499a02122c81982050092098c245903303b605b40408e3f1ae6))) (q (q (ReplayFast.packedGroup 6 0x2c740508005007601ac0fe8653016a142c280808100a102d67508ec7039603b455e40a1800a00ec0358f9504a23d5203ac0371ddd01ae2ea90bb02460192034cad3077100ee034806b00762b441468075000a002405080cd015102867b580a11e4901ae01d8ad100ea01a40028501010201ac1268f5505ca02d459e8ad104420a840628125022e08cc7a940b58542049479f84a716fd01ae568828d0bea036404181ab05be099c3d68fe7108201ac28789e50e9a286c35d84a7094a07c40cd406b95a20a3400480cd184e3e6a01dc03b00d601a403a80a9014302840e984711fde0dfc1eb8bc31ec901e623c90290f6211c47f79040807701ac03480750102026400280a108e20df407381d3204e019c25384a10a1e001406c82e50eee056c0ba82930a02002401d8bcb05422c5c0eb403b83a6409c03384a70a1e0b943bb815902ba0a4c0508271040a04140788cff0ba628740f781c91b4e00ec03c406b9ef601a403a806b040e3d040d083f10fc2299c3a08f61079608342e38ba703d901d6034800501b203cc568828d017e01d474f8eb10a1602d203ac00500d203cc568828d017e001407382e500d2143c568828d0b9e0a8412b827300ea3ab205fc0091d5e0334766409781b20024172874d1096056204ac0190036359a034c0690132025404b8069206611c4050cccb03a5025e0368068812b02540348005012e05bc06c85c7037e29da04bc005012a01a408082e101b2096413881b4812b01a40028f55012a07dc2e3814b20f102562e38dc280d30014079803d84422b4420b812122bd001600280ef000a0efc04b803d00d201fc006cad1051a0254146800d1b12309c6d6400d851a3d0c070800c812b36cc7a581f71ff501a603f806905ca02547938f631b320ffc14281f704aa3dba04ac0951b4236240cb8dae812b0b9441187a11fde02741428094813b3d1c1b28f34812b00d47d340699ee636cc7a5801903ee0a1404a8fb1004201a469b4097800a0704568828d1db20b9475180e10fbe01fc17c409581c24144580405185ca0142035cf5d05263e7a027ca551d6d001601e804f000a028c280806b00ae175403f8081012a05ec1e3823a812b07840e990270e02133c07182e30a1e1ddc0ac853b02ba056c2b38157094216d432985d50106003c08888090142025405d8a7304d221044fc8b870462096484b843f174501ae00280a31eaa058c7ca400581fa00f402783bf0a0201fc00283bf0a1e2cf4568828d044217d404080ed05ca2cb405f806b012e36140fb90f307ae17245308f2e812f2b44657825e80d70b9428780811e4a361c04e801903ee003c04b8b07213e01aa05fc2e50a1e038c04181ab03a602fc3ef800d0eee409c19681f503e20564380821b0a761dfa002c03d009e0efc03f80fd0a1e0b940c18005013a044c6c281f7104643cc3d083d7204e09bc1bf411382260a6a04ec2e51b0e208c00787a1204e0f2c1508067013a2bca002c2e50a1e038c0ce80051e623cb46c2823d2202208a002c1131b1e00146c9411385ca006441181130f4106767928f3f20c63cea0c1c2e50a1e038c0e98777204e056c0338175094208240e9902700ce1c0426780e305ca143c3bb81590a7605740ad856702ea3fbc076808303060a4c05b8bc3085e06745f8880d068e07520cec4a102ea06720c1c1e91b2e060c41141e98942129c6d3819d82620a3400640fd807a013c1df807f01fa2b441468caf03d23ccc0ce8f4083d3038c16f82670f5a3f9c16f88231b520a4c6cf40fd81fa092c1268f331e8236547ae81f707e22aa40f4424b9ef6081e1498f9481fb03f47998f411ec2428c7ae40fd81c60b7c0e987771fde081c4118fe701fa074c813850d20460a1c7d042079b8a36a40d08d9e809f013c0518501214e0204329813b05ca040c028c13b0baa031c5c6820702c63ab40288ea8840f3b2c3798ec682773abc0b18ecc809f01fc0278caf007a081c0718007066e3a7c75c850f077e3ac409d847106fe0f5c5e187dd0fb61dd407eca471011013e040803d040e038c17283bf0a02429c12585cf15a20a3412b829900ea3ab45cf80bf01fa12840ba8a13009d01d62538b65175201d414b4299816a3a7a14bc5cf173e3a9a12bc2571d61092e0038eb91d7a1bcc8898b8d094216b4389829d0261081e7578ebf000e173c56883bf1d9a2e7c25382a11de907060038eb280db171c7dd40518a220b943798051200e0fb42fd820d107e2efc57581c0807b00f4077803d0206038c04080a30a0200f410386530baa031c12582811cb639747298e5f05ca01b2140c1951ce639c473a82df14f5092e0718281049601fc7aa82051b150a2e79d8f3f1e821bcc1728b8c85031754040819504e233fc0fb828100fe36a2140c2df0a1e0412103c03d0ca6175401b8eef1c86028c763850b05ca2bc43bc902f00fe35da0f0c06713ca1fb41468fe71ffa4202084c27105c23224562403d877e042475a81e107fe00f4731820500fe366a082c0df010609c42e381d3102a078c5ab87770f5a293c140831502b2056c4208b8b040e1aec082884883c304247bd40b585c242b43d887ad1fde0ee405a8eb682130efc08481e0832f065c1b241139fde409c8a48ac3016d04260898caf077e044c14580e3052e0424149829f0532396a14fc50f040a01fc14dcd8f0533) (ReplayFast.packedGroup 6 0x431c132400d8002014c01e800d1d86090402fc48b13bd01361f9813c807b000401e8053001a0b7c02683cb041a07b43d08be91d85013616f80e101a63b8c0268ee080a70034000800700be003400080070bb6064c000803d001a001c06b80e1004a0e0416f80d3048200d4129804d00a602160bb8d7c807b0034000803c80e735bc00b8e3a80cf08ac686405f80be0902026c025094e013481c81190e82022c50d401987e6009400c40458f66013200cc4a7021a2a32000c0af01320064033800d003600043d783f30b8e087408a8e7c8033006403380438352069c618806c80331774033801900860114080404380860402033c09900ce02ba026c7d50fe60132033c00d01c22a6c0e9405f8b9e176c067404d94ea303c22e401d8b6e0132008c5c71cf900360428eb5010a3a94042827f01a207f404280b5001a0b2407780e500be019c00880730175004600e80e500210036070800c80cf01cc6eb405f80e63422008c2e103a20b42006c0b5010a017c008800d1d8e02ec105400d810a02d4006802b00ce37640f084a10b6a10342ea8cab046a0522033c085016a032c00680ed005600740628ed31aee30043ba9009204a29c403340c5816a031414682df04ce1eb47f38eba819700ac6858cef1a220b7c2878217200e0a0a008c0ef01e221143d8850b0baa0b8c57886bb04ce0a34840820d019600446ef8103045d0046077850b0baa2e140088289037635da065ccef1a220fdc0158d0b1a22143c1718603050502d6015808500be379476c8d7d1a2e02d477782c9027502d60088184801b021402f80370196015c164817f1dde0b2405a802b001a047c09540cb8056021403780cb01de0374039c07301e3142c7f79027021e0eea06ec05f010a032c07783b30275032e0bc802b010a01bc02f80cb059203bc7668dd71c7603e468440cb805601bc01b8eef1bbe02d46888d77003a08fc80480cb2159035e2ed813480d71dd4804806a818f09c403c40b3a09e3fdc3d881a4810b047404c80b3018e0944708802b010a3862065c28d0189021607282c905c207f4062828d0fbe034404240c78166017c71440b3816600ac12887c100be02cc06382e101ca032c00a801d17e608e2065c0b300ae035a063c2511f2902ce02f80b300da07f416480e1018a0a3417082670fbe1ec40fc8bf31a8502ce16485d500da0b84664879f201202cc0f280c4816700ac14690ad01ca0b1a035d02500cf0394171850f00ce099c09f815a80bf1e3c02f8eb5023a017e02f806b04a23842035c05f00d600ac6ec85d5019605c2035c05f059207f406880c5051a02140728b9880bf03bc0fe80c700d6175405e824104a2175402f406b81ca02cc0358217018a0a3459240d784a205ca063c1fd0592031414685d50196090407280c717e61ec47fa40c7818e17246a240c781ca085c59240c58baa070c84040bf806e09f405a404580122b541f1804507a502ee0db8d08816b00dc72140a181ba0394730408f806e3ae201dc01900363572002c0d30076023c002825101310016002803b0142023a059c2510f5d02862ea89e10f5d023e0478ea4812f00dc763408f800a00ec2ea89e104b501ae0b18ec680a3054c75a403f803202ca01ec24117c2001a01dc03b007a00fc02880050b9e3c3c0b84051800a173c78781b0807f014401ec78f0076001401f806b15a20a342e78f0f007a002404780cd02cd023e00480cd1d6101ae00285cf1e1e00f40358293025d01ae568828d007a00240668ec2807f023c01d806b012e00fc05040a59fde409c04e40a183a63fbc8138f65013b03642ff850d15f500fe04b803b007e01aa04bc03b000a01ac2ee81690b8e36d40fb814b14fd01ae0038eb9006e03b484d403b8076025c0358ea3000a173c05e812c80d701ac04b803b15a20a342e7800500fe02f407082df0fbe07dc0a2406b812e0014110803b077e01ac7608005039e3b5a04bc051007700ec1df8005012e02741108be1026e0282035c5d900d502862ec806b1d4e06cc756409d8b9e017c75040978076023e04c80071d3d00ee01d83bf1eca023c28680e502fa074a047c50d1d6e0b7c52a810a80d71c0c3c6405f8b92171c05e8f9880770efc01d803f85261eba01dc007077e001411085d90f1a1c0c2e78ad1051a0394007804b05be099c3d887771fde1f7c0fd850d173e0ee40ac84a700be35ea010c2df04b1003601b8ed2800b00ec077803b000a01ac050808f001a025c7a58f271e6a093417280211e8a07e406b90f314023d22010cad1044203640048e550242006c01f80a507da030411b802102a1025e002803b00d602840478ad1051a003406c809d215a074c61387ad0eee3fbc7f38f870a222f0c1eb8096813b00ec7d5408f811e3d2c793809d0fc21d043a681f91e89023e07380d900120b7c7d581d30eee3fbc05a8f631cc20ffc05b808f021102d60e98fef0b8e3e1c1b28fa4814300ec00280d91db207047518ec115a20a34856814d0f6205d47f78203007d01ae01d8005007a014616381c080770284002803b0ca6014458e82510a1617545d988451e9e3d4c172823c80a301440508005007601ac32980b50bbe061c10e40b58baa031c28080810a1e0a2c05d8f8f0a1e0b8c5c680b501da1bcc5e540b58a1e0a040f182e30f5a2e1c5c68fe70bf2286a028c0050076)) (q (ReplayFast.packedGroup 6 0x16e01380d9214e109401a8107029e024c7668ecb00f63b2201ac0d900b603d407d8159214200d202dc0d904ca01e43d880751d99014e0758029000e0074006800b02c20b2c89e403d8052039c01e80531c7500f60338029000e00343c782df004e039c004850d020e0334212828f0522391c0c58bc500aa091c17f803d04f6016c2c781f3157d014e0758029000e007401380e70016176c5e2824f00a6029c723406781b200a4003800d0f1e0b7c07380eb033e099472387b10f5a062c7f790271fce02740f680671c7500a6056878e804300a4010878f01ce398c073807d1d62006400682df01b2029475e818b1d7e3adc03b82491a0e012c6b6407d80fa3d92014c02100e61e3c16f80e71e06392c286807904e23a32010c0731e0a1e3c0738021039a38e2010c00b01ce0364010800d00323afc13c850f0345008616f801b04e2171c014802119fe021c00f8d9d03de02c4696407d8152039c731850d018e0b8c04a407b8c6e0222039c0eb0001015606c82e502b21dcc3ba87ed0fba0272018c01b006100be019802e808b007405e402b808a0b24015800d1db21e742508ea501ca015c019816d011d0116164801f008a015c68b4045808a008c03d4045803e0b2402b8d351a522df40ca401d8b72172c069809b016601f43c7801d004e011400d804701be3f0c2e480731f81011613880df188601543d8401d8f1e02cc04d80d3001a024400e84a7052a3b0c005816101723b8a00ec0910136034c3c7807d01be02cc01380330b963b2c628800b003a3bd404680451dd10246059809b01a6172c77084a701223b8c0d98eda80fb1e3c03e801d0136002c01980d30b9602ec74080e51d0602d46b040bb813601f400580b30066034c2e5800d1c8e39240b084a7052a02e627c901680fb02cc04d803301a6172c3c7807d1c762eac723407d80fa011c0728027017201c474440b98a160b842128e80814b40d405287b0816b07dc1b5878e8167173408e85cd1d69026e2e78b82812302443c740959d6a011c7bd406981c2038c77c402d9fde409c016404b8182012c28882e500d101ee057800c80d301ec0ae81591b221dd40f787dd00d1023e85390d4811703ac045408d9c8e005c6bd408b93f6090a042c09501090226171850f01ca409413040758a1e1ddc81380f702b1017e1de8c91074e01d2016c02d00bd0126171850f01be01240498a5f0eea0802043c0270046381a03bc01f01be004c5dd80d50fc211c481d805e80eb305c2d94065814601940c08123227a0d02039c73f0fe60b8c380850f08e22e72033c20d056d0116170873f209e0b447fb88470f62084410a85ef008a40d435c86b710c6140c8374045a09e1ec417090ad05a2425c52f8291051e083c1368b288087036c093403d8a160b8407281eb203e43cc3d0879f204e0f2401a8acb0d7214dc26785ed017100d6072845e806700d46258043006600d402380ef008a143407280ed0486127453083d70bfe1f743ba9009150e00f2022c00b008e3b0a019c033006a011c75a40338066010e01a80471d4900ce0198089008500ce01a8047006612740ef8a610892002c00386e70bb2026c8984033806a019c01980e1004e087c0228b0a80db143416f8a5480cf00d4023808a808700d4023800c806b00d41318242806b019c01a803b01320474069804301ca0b8401380b280cf01b40b5803500e6019c53082e707ae0b1c2e38099020202bc69c80e506b901ce1f18a61043901b601a82c700ae00d42e380991a72038c5d38043188e31d2033c21d0069017e28583b8806b017c01a824280bf00340b590a700be090c53083d71d860ee475287dd205a3b8202fc00d0ba205ac121863700ee2df42ef403b80da3b8a017c03b00e50066003808e800b3a44000c005000100366ed805f001a00640778eb2801b00040068b82805b10ac86e400d80323ad4033800d004b00dc76e400d801a019c120800b00ae008c53083d71dba086476183f70332021c3ec87531faa023487f802f20e6343a006c0670482017c00080bb001a00dc03a8df51d52009401680591dc1003653082e701c602d476183e3001902d67718b5d016a04e205fc213004608b205dc3b300ce090402b80cb018a02ec05f40cb876609040338057000208a402f80e51bea3abc68282131d5229840ef850b102e0fdc22481dd15d22f945734067848206e403382c91d85019e120811b0592015c0338a6107ae17fc6598ba90fba3b8c3ba90091d4a089c171826901ce0442062c0230e7e1fcc3f08afd0a163b8a05dca6107ae17fc3f0874118d63b8a05ac8171a0901363ba8a468093038c0244025817e2d7200cc05f1d9e00640008b82803302d401280e300323b82012c05f048202d404583f3004a04546fa804d1dc502d605a800b1d8502d67528241016a3b840168ee2816b001c0538ec28117062c003405f80563ad4000800700be176c045800b0a3e3a540998c648117001c02f85db048218ec245813300ee079c0ed8225066a13c47f0405f800e00043c7808b0316022c02f8ec50b8a130407580e880bf02d4109805f211e09dc56240b59d2a017c632408b9d86022c05a81911dc102d674d81b31d29022e045826b00be3b84016908e81173a5407589fb18c900360c78d0c80031e3c00680011bb5014e81c84a707da0b3a01ec2df02b2) (q (ReplayFast.packedGroup 5 0x89c07a8e3c8003022c007800d003e0054000803f0f1e0b7c0048027002e00cc04980c90eea40241068013214e00447fa815b051a05d401a8021005202ac2948a08802700fc019801903160012000c03f0012009c019801900021e3c00b800503ba05e404980c92012062c008c08b007e1e3c16f8017214e14040408ff5035a2bba007c03f00660034002800f002a076402b85a70992027c01c40058022022c121800d000200cc530816b000a3c2c1eb878f00d217fc28682df0fba1f6c0268024802300dc76e808b006e090c0098009001a007c000801d059200440f281dd007a006c0028d691c6a3c2c74e8af10ef2091200dc08b00260024164800d0486004485385010f3a12843c7802b01de0b7c04089e5197a06bc577401781161e3c019806e8027022c006801f003600cc0168e3d1dae35c400b8012805b00343c7801500363b0c013803305be007c286842504b9006e045800d002a1e3c00f8001000a35a4785806d1d29000604580008013022c004802d00363afc01980190022014200dc08b005a006c6cd80451d66142c3c782e1009d00b6024808b0036366c0fb878f008e00cc050802d1ee639841388c2e805b022c3c7803301420254016878e8037022c020804b006601243c780a1003600ec016801f1c0500b6170802d18e9006e04580410096011c019878f014239a400d8141003e3832025c01f0019012602080459eca022c3c78f6d1d6a0254072803b002a3812020c08b001100fe0458001170500ae0158eee807b007c0bc4013804e004a01dc18d017d000e001806a8073000c1924035800600e2014c0030251009600188088043000c098401f800601fa007c003001d005600180a2802705943c7401180820112005c083001900260008f04800f05540e24003800603ac06940038042001c07380eb001201840058065001a004c008800302f2016401f40118026001c075800900160194006803b01ce02bc00880230091004e00380eb0012002c0328099001900263c7800700ae039c0048029001a342471d8097003e004c5be80668013001c02b80090a1a0b7c03c8015001a033414a800d01ce00945be8ee0802b00541388bc88053011c6978e6d1f2a007c1718030802b00540e3402180e62e0a003c073004200a45ad8021005201cc01a8e8b180a003400382df04f205846b48e9509f20b34846902e806b008401480731e16039c07580d91d163014006800705be143403c8147008a3a7401a8055020e057c07f804b1ad100a6075878f05be00a4003801d007a014c02d8f0f031601d47788ecb04ea143403c4075804e03640de903480cf1e3c08381651d95) (ReplayFast.packedGroup 3 0x14000878f007e022c001807101ca00cc0214005807e009c0118009000e015c002805f0445001601f80270012030c00340038002050c000878f007e022c019800b000a171c00182e1006239e2001c00301163eac002c005001700fc013800900b2001e01f8063000100163c7800101ca001a001c03f008e000601f8033001e00640068005002a00040c5808b001a007c01f802f0f1e0b7c019800b010a429c00187dd0f3e2f0c05b8a1b0e9a10bc107821100ba07fc6b88d5b17d6315c841847308ea0622001c08b007e1e3c16f801700661dd4804800302b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34268 : (runProg 6 (evenMask 217) (s34268,get4 s34268 0) p34268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h13 h21 h50 h52 h66 h67 h75 h77 h82 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4900,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2004,Z6090,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7126 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z299 u66 66),Z4030,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5166,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2165,(R Z6532 u89 89),Z2165,Z2165⟩,⟨Z3043,(R (R Z7281 u52 52) u116 116),Z3043,Z3043⟩⟩,⟨⟨Z486,Z4290,Z486,Z486⟩,⟨(R u32 Z1532 32),Z5453,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2305 13),Z6762,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3236,(R Z7586 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u75 Z768 75),Z4554,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6967,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7792,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨Z2024,Z6182,Z2024,Z2024⟩,⟨Z2838,(R (R (R Z7158 u52 52) u116 116) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z342,Z4098,Z342,Z342⟩,⟨(R u75 Z1406 75),Z5213,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨Z3094,(R (R Z7514 u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z550 75),Z4354,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1574 32),Z5508,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,(R Z6832 u89 89),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7628,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u50 Z898 50),Z4630,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1843 u52 52),Z5809,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2476 112),Z7009,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,Z7817,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3869,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R Z6370 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),(R (R Z7210 u82 82) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z380,Z4162,Z380,Z380⟩,⟨(R u96 Z1446 96),Z5262,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2231 75),(R (R Z6666 u52 52) u116 116),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3135,(R Z7539 u82 82),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z595 75),Z4422,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1606 96),Z5565,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R Z7711 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u67 67),Z4694,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1901,Z5870,Z1901,Z1901⟩,⟨(R u113 Z2519 113),(R Z7029 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R (R Z7840 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3885,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5126,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6426 u52 52) u116 116),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7258,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4226,(R u13 (R u1 Z423 1) 13),(R u13 (R u1 Z423 1) 13)⟩,⟨(R u21 Z1484 21),Z5305,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z6714,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R (R (R Z7555 u52 52) u82 82) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z677 13),Z4490,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1648 96),Z5671,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R (R Z6911 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z7732 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z1040 u116 116),Z4773,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1955 98),Z6032,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2745 50),(R Z7092 u82 82),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4916,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2010,(R Z6114 u82 82),Z2010,Z2010⟩,⟨Z2822,Z7141,Z2822,Z2822⟩⟩,⟨⟨Z310,Z4046,Z310,Z310⟩,⟨(R (R Z1358 u82 82) u89 89),Z5179,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2169,(R Z6584 u118 118),Z2169,Z2169⟩,⟨Z3047,Z7292,Z3047,Z3047⟩⟩,⟨⟨Z504,Z4306,Z504,Z504⟩,⟨(R u96 Z1546 96),Z5460,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2311 13),(R Z6798 u82 82),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3252,Z7605,Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4574,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1787 u33 33),Z5744,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2459 48),(R Z6985 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3464,Z7799,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R Z1197 u85 85),Z5060,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,Z6206,Z2028,Z2028⟩,⟨(R Z2865 u52 52),(R (R Z7162 u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z349 u67 67),Z4114,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1418 32),Z5230,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2211 u11 11),(R (R Z6632 u52 52) u116 116),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3104 u116 116),(R (R Z7518 u82 82) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4370,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1578 32),Z5533,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2346 u77 77),(R Z6838 u89 89),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7699 u52 52) u89 89) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u50 Z903 50),Z4646,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1851,Z5827,Z1851,Z1851⟩,⟨(R u112 Z2480 112),Z7015,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3543,(R (R Z7821 u52 52) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z5091,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R (R Z6381 u82 82) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7214 u82 82),Z2962,Z2962⟩⟩,⟨⟨Z389,Z4178,Z389,Z389⟩,⟨(R u96 Z1456 96),Z5266,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2235 75),(R (R Z6672 u52 52) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3147,(R Z7543 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u13 Z621 13),Z4438,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1628 32),Z5577,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z6887 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R Z7715 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z990,Z4710,Z990,Z990⟩,⟨Z1912,(R Z5934 u118 118),Z1912,Z1912⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7039 u82 82),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3618,Z7851,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z277,Z3982,Z277,Z277⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6444,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3005,Z7264,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),Z4242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5335,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6726 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R (R Z7559 u82 82) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),(R Z6946 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,Z7773,Z3433,Z3433⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4802,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1968 98),(R Z6046 u82 82),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2749,Z7099,Z2749,Z2749⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1159 21),Z4932,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2016,Z6142,Z2016,Z2016⟩,⟨Z2830,(R (R Z7146 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z328,Z4066,Z328,Z328⟩,⟨Z1371,Z5185,Z1371,Z1371⟩,⟨(R u98 Z2176 98),Z6600,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3051,(R Z7494 u82 82),Z3051,Z3051⟩⟩,⟨⟨(R Z510 u66 66),Z4322,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1556 96),Z5476,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2315 13),(R Z6802 u82 82),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3258,(R (R Z7612 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4590,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,Z5749,Z1797,Z1797⟩,⟨(R u48 Z2466 48),(R Z6989 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3503,(R (R Z7805 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨Z1201,Z5064,Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z6218,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2888 u116 116) u118 118),Z7169,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z354,Z4130,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5242,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2219 75),Z6648,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,(R Z7531 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4386,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1582 32),Z5540,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6858 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,(R Z7703 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z957 u17 17),Z4662,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1869 u116 116),Z5834,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2484 112),Z7019,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,Z7831,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3877,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1241 96),Z5104,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z6393 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,(R Z7239 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z400,Z4194,Z400,Z400⟩,⟨Z1466,Z5283,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z6686 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3154,(R (R Z7547 u82 82) u118 118),Z3154,Z3154⟩⟩,⟨⟨(R u13 Z630 13),Z4454,(R u13 Z630 13),(R u13 Z630 13)⟩,⟨(R u32 Z1638 32),Z5583,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,(R (R (R Z7720 u52 52) u89 89) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z1011 u52 52),Z4726,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1920 u97 97),Z5962,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2615 113),(R Z7082 u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩⟩,⟨⟨⟨Z287,Z3998,Z287,Z287⟩,⟨Z1315,Z5143,Z1315,Z1315⟩,⟨Z2136,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z7268,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4258,Z472,Z472⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5391,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z6735,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R Z7564 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z721 u77 77),Z4522,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1656 96),Z5721,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z6952 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7780,Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1096 21),Z4818,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1989,Z6067,Z1989,Z1989⟩,⟨(R u50 Z2753 50),Z7104,(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z4986,Z1167,Z1167⟩,⟨Z2020,(R Z6152 u118 118),Z2020,Z2020⟩,⟨Z2834,(R (R Z7152 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z335,Z4082,Z335,Z335⟩,⟨(R Z1385 u11 11),Z5202,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u98 Z2180 98),(R Z6610 u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3078 u52 52),(R Z7498 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u75 Z542 75),Z4338,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1560 96),Z5487,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R Z6812 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3262,(R (R Z7619 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4610,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5791,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z7002,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,(R Z7809 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨(R u32 Z1210 32),Z5068,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6230,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),(R Z7206 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z360,Z4146,Z360,Z360⟩,⟨(R u32 Z1432 32),Z5258,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R (R Z6660 u52 52) u116 116),Z2226,Z2226⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7535 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z590 u11 11),Z4406,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z5560,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R (R Z7707 u89 89) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4678,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5856,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2512 113),(R (R Z7024 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R (R Z7835 u52 52) u116 116) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5116,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨Z2988,(R (R Z7243 u89 89) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨(R u13 Z1478 13),Z5293,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R u48 Z2254 48),Z6700,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R Z7551 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4470,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u96 Z1644 96),Z5649,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6899,Z2401,Z2401⟩,⟨Z3393,(R (R Z7726 u89 89) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z1036 u82 82),Z4755,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1934,(R (R Z6008 u52 52) u116 116),Z1934,Z1934⟩,⟨(R u113 Z2718 113),(R Z7088 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3663⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4014,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1329,Z5147,Z1329,Z1329⟩,⟨(R Z2157 u34 34),(R Z6524 u89 89),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3033,(R Z7273 u118 118),Z3033,Z3033⟩⟩,⟨⟨Z478,Z4274,Z478,Z478⟩,⟨(R u32 Z1522 32),Z5426,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6753 u89 89),Z2295,Z2295⟩,⟨Z3232,(R Z7581 u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u13 Z739 13),Z4538,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5730,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2433 112),(R Z6956 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3449,(R (R Z7785 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u21 Z1102 21),Z4854,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1996,(R (R Z6080 u52 52) u116 116),Z1996,Z1996⟩,⟨Z2796,(R (R (R Z7122 u52 52) u89 89) u116 116),Z2796,Z2796⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4904,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2006,Z6092,Z2006,Z2006⟩,⟨(R (R Z2813 u51 51) u53 53),Z7138,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,⟨(R (R Z1355 u82 82) u89 89),Z5168,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2166,Z6572,Z2166,Z2166⟩,⟨Z3044,(R (R Z7282 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z497,Z4294,Z497,Z497⟩,⟨(R u32 Z1533 32),Z5455,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,(R Z6793 u82 82),Z2307,Z2307⟩,⟨Z3248,Z7597,Z3248,Z3248⟩⟩,⟨⟨(R u75 Z769 75),Z4558,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1770,Z5741,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z6968,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,Z7796,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,Z5053,Z1194,Z1194⟩,⟨Z2025,(R Z6190 u89 89),Z2025,Z2025⟩,⟨Z2839,(R (R Z7159 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z346,Z4102,Z346,Z346⟩,⟨(R Z1408 u89 89),Z5217,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,Z6624,Z2191,Z2191⟩,⟨(R Z3099 u116 116),(R (R Z7515 u82 82) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u75 Z551 75),Z4358,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1575 32),Z5521,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u77 77),(R (R (R Z6833 u52 52) u89 89) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7629,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u50 Z899 50),Z4634,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u98 Z1845 98),Z5813,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2477 112),(R (R Z7010 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3525,(R (R (R Z7818 u52 52) u116 116) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3870,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5075,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7211 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z382,Z4166,Z382,Z382⟩,⟨(R u96 Z1450 96),Z5263,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R (R Z6667 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3141,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z600 75),Z4426,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1607 96),Z5572,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R Z6874 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,(R (R (R Z7712 u52 52) u89 89) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z986 u67 67),Z4698,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1905,Z5871,Z1905,Z1905⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7030 u118 118),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3615,(R (R Z7842 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5127,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2110,(R (R Z6428 u52 52) u116 116),Z2110,Z2110⟩,⟨(R Z2997 u114 114),(R (R Z7259 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4230,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u13 Z1485 13),Z5306,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2269 112),(R Z6717 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,(R (R (R Z7556 u52 52) u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u13 Z678 13),Z4494,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),(R Z6912 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4774,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u98 Z1957 98),Z6034,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u50 Z2746 50),(R Z7093 u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1147 u82 82) u118 118),Z4924,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2013,Z6120,Z2013,Z2013⟩,⟨Z2823,Z7143,Z2823,Z2823⟩⟩,⟨⟨Z320,Z4050,Z320,Z320⟩,⟨(R Z1359 u82 82),Z5182,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u98 Z2170 98),Z6588,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3048,(R (R Z7490 u82 82) u89 89),Z3048,Z3048⟩⟩,⟨⟨(R Z506 u66 66),Z4310,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1547 96),Z5462,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R Z6799 u82 82),Z2312,Z2312⟩,⟨Z3254,(R (R Z7606 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4578,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5745,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3465,Z7801,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3852,Z146,Z146⟩,⟨(R Z1198 u85 85),Z5061,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2029,(R (R Z6210 u52 52) u116 116),Z2029,Z2029⟩,⟨(R Z2866 u52 52),(R Z7163 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z351 u67 67),Z4118,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z5231,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u11 11),(R Z6636 u118 118),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3105,(R (R Z7519 u82 82) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4374,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1579 32),Z5534,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2347 u77 77),(R (R Z6850 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7700 u89 89) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z4650,Z936,Z936⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨(R u112 Z2481 112),(R (R Z7016 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,(R (R Z7822 u52 52) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z5093,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R (R Z6384 u82 82) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2964 50),Z7218,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z392,Z4182,Z392,Z392⟩,⟨(R u96 Z1457 96),Z5267,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,(R Z6676 u118 118),Z2236,Z2236⟩,⟨Z3151,(R Z7544 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R u13 Z622 13),Z4442,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1629 32),Z5579,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z6888,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R Z7717 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z991,Z4714,Z991,Z991⟩,⟨Z1913,Z5951,Z1913,Z1913⟩,⟨(R u113 Z2612 113),(R Z7042 u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨Z281,Z3986,Z281,Z281⟩,⟨Z1312,Z5140,Z1312,Z1312⟩,⟨(R Z2133 u97 97),Z6446,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3006,Z7265,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4246,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5345,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2279 112),Z6729,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3206 u118 118),(R (R Z7560 u82 82) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z718 u77 77),Z4510,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7775,Z3434,Z3434⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4812,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6047 u82 82),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,Z7100,Z2750,Z2750⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1160 21),Z4939,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2017,(R (R Z6146 u52 52) u116 116),Z2017,Z2017⟩,⟨Z2831,(R Z7147 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z329,Z4070,Z329,Z329⟩,⟨Z1373,Z5186,Z1373,Z1373⟩,⟨(R u98 Z2177 98),Z6602,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3052,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u66 66),Z4326,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1557 96),Z5477,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z6803 u82 82),Z2326,Z2326⟩,⟨Z3259,Z7614,Z3259,Z3259⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4598,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨(R u48 Z2467 48),(R Z6990 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,(R (R Z7806 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨(R u32 Z1203 32),Z5065,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z6222,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2890 u118 118),Z7172,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z356,Z4134,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5247,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z6652,Z2223,Z2223⟩,⟨Z3121,(R Z7532 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z565,Z4390,Z565,Z565⟩,⟨(R u96 Z1599 96),Z5541,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6861,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R Z7704 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4666,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z7021,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,Z7832,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5107,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R Z6398 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,(R Z7240 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z403,Z4198,Z403,Z403⟩,⟨(R u13 Z1472 13),Z5287,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u48 Z2248 48),(R Z6688 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R Z7548 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z631 13),Z4458,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u32 Z1639 32),Z5585,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),(R Z6896 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R (R (R Z7721 u52 52) u89 89) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z1014 u52 52),Z4730,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1922 u97 97),(R Z5974 u82 82),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩⟩,⟨⟨⟨Z288,Z4002,Z288,Z288⟩,⟨Z1316,Z5144,Z1316,Z1316⟩,⟨Z2140,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2140,Z2140⟩,⟨(R (R Z3025 u51 51) u57 57),Z7270,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4262,Z475,Z475⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R Z7565 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z723,Z4526,Z723,Z723⟩,⟨(R u96 Z1657 96),Z5723,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6953 u52 52) u82 82) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,Z7781,Z3445,Z3445⟩⟩,⟨⟨(R u21 Z1099 21),Z4822,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨Z2754,(R Z7119 u89 89),Z2754,Z2754⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1173,Z5001,Z1173,Z1173⟩,⟨Z2021,Z6156,Z2021,Z2021⟩,⟨Z2835,Z7154,Z2835,Z2835⟩⟩,⟨⟨Z336,Z4086,Z336,Z336⟩,⟨(R u75 Z1396 75),Z5203,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2181,(R Z6612 u118 118),Z2181,Z2181⟩,⟨Z3081,(R Z7499 u82 82),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z544 75),Z4342,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1561 96),Z5499,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6814,Z2333,Z2333⟩,⟨Z3264,(R (R Z7621 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z894,Z4614,Z894,Z894⟩,⟨(R (R Z1815 u67 67) u97 97),Z5792,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z7003 u52 52) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,(R Z7811 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,⟨(R u32 Z1212 32),Z5069,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R Z6350 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),(R Z7207 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5259,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2228 75),(R (R Z6662 u52 52) u116 116),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7536 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4410,Z591,Z591⟩,⟨(R u96 Z1603 96),Z5561,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z6870 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z7708 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z967,Z4682,Z967,Z967⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5859,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2514 113),(R (R Z7025 u52 52) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,(R (R (R Z7836 u52 52) u116 116) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1250,Z5117,Z1250,Z1250⟩,⟨(R (R Z2104 u33 33) u57 57),Z6420,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2991,(R Z7244 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4214,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5298,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨(R u48 Z2255 48),Z6702,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,(R (R (R (R Z7552 u52 52) u82 82) u116 116) u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4474,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u96 Z1645 96),Z5657,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z6903 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7728 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4757,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1950 u34 34),Z6014,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2719 113),(R (R (R Z7089 u52 52) u82 82) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4018,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1333,Z5160,Z1333,Z1333⟩,⟨Z2159,(R Z6525 u89 89),Z2159,Z2159⟩,⟨Z3035,Z7275,Z3035,Z3035⟩⟩,⟨⟨Z479,Z4278,Z479,Z479⟩,⟨(R u32 Z1523 32),Z5427,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2301,Z6756,Z2301,Z2301⟩,⟨Z3233,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u13 Z740 13),Z4542,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5731,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),(R Z6957 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R (R Z7786 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1105 21),Z4860,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1999,(R Z6081 u118 118),Z1999,Z1999⟩,⟨Z2797,(R (R Z7123 u89 89) u118 118),Z2797,Z2797⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4908,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2007,Z6096,Z2007,Z2007⟩,⟨Z2818,(R (R Z7139 u52 52) u116 116),Z2818,Z2818⟩⟩,⟨⟨Z308,Z4038,Z308,Z308⟩,⟨(R Z1356 u89 89),Z5172,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u98 Z2167 98),(R (R Z6578 u52 52) u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3045,(R Z7284 u118 118),Z3045,Z3045⟩⟩,⟨⟨Z498,Z4298,Z498,Z498⟩,⟨(R u32 Z1534 32),Z5456,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u13 Z2308 13),(R (R Z6795 u82 82) u89 89),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3249,(R (R Z7599 u52 52) u116 116),Z3249,Z3249⟩⟩,⟨⟨(R Z774 u77 77),Z4566,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1783,Z5742,Z1783,Z1783⟩,⟨(R u48 Z2457 48),(R Z6983 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3462,(R (R Z7797 u52 52) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),Z5058,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2026,Z6198,Z2026,Z2026⟩,⟨(R Z2862 u52 52),(R (R Z7160 u52 52) u116 116),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z347 u67 67),Z4106,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1413,Z5225,Z1413,Z1413⟩,⟨Z2200,Z6628,Z2200,Z2200⟩,⟨Z3101,(R (R (R (R Z7516 u52 52) u82 82) u89 89) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z554 75),Z4362,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1576 32),Z5526,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u77 77),(R Z6836 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7697 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u50 Z901 50),Z4638,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 Z1846 98),Z5816,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2478 112),(R Z7011 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,(R (R Z7819 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3871,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5077,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z6379 u52 52) u82 82) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7212 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z383,Z4170,Z383,Z383⟩,⟨(R u96 Z1451 96),Z5264,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2233 75),(R (R Z6668 u52 52) u116 116),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3143,(R (R Z7541 u82 82) u118 118),Z3143,Z3143⟩⟩,⟨⟨(R u75 Z601 75),Z4430,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1608 96),Z5574,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6878,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,(R (R Z7713 u89 89) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R Z988 u67 67),Z4702,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1906,Z5883,Z1906,Z1906⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7033,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3616,(R Z7847 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3974,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5131,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2121,(R Z6432 u118 118),Z2121,Z2121⟩,⟨(R Z2998 u114 114),(R Z7260 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u1 Z426 1),Z4234,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5309,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u112 Z2273 112),Z6723,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,(R (R Z7557 u82 82) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u13 Z679 13),Z4498,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1650 96),Z5692,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6915,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3418,(R (R Z7770 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u21 Z1044 21),Z4779,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1959,Z6035,Z1959,Z1959⟩,⟨(R u50 Z2747 50),(R Z7094 u82 82),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z2014,Z6136,Z2014,Z2014⟩,⟨Z2827,Z7144,Z2827,Z2827⟩⟩,⟨⟨(R Z323 u5 5),Z4058,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1360,Z5183,Z1360,Z1360⟩,⟨(R u98 Z2171 98),Z6590,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3049,(R Z7492 u82 82),Z3049,Z3049⟩⟩,⟨⟨(R Z507 u66 66),Z4314,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1548 96),Z5463,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2313 13),(R (R (R Z6800 u52 52) u82 82) u116 116),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3255,Z7608,Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4582,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5746,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3467,(R (R (R Z7803 u52 52) u116 116) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨Z1199,Z5062,Z1199,Z1199⟩,⟨Z2030,(R (R Z6212 u52 52) u116 116),Z2030,Z2030⟩,⟨Z2876,Z7167,Z2876,Z2876⟩⟩,⟨⟨(R Z352 u67 67),Z4122,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z5236,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u11 11),Z6638,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3108,(R (R Z7520 u82 82) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4378,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R Z6851 u118 118),Z2348,Z2348⟩,⟨Z3317,(R Z7701 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z941,Z4654,Z941,Z941⟩,⟨(R u98 Z1857 98),Z5831,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2482 112),(R Z7017 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,Z7827,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z6388 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R (R Z7221 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z395,Z4186,Z395,Z395⟩,⟨(R u96 Z1458 96),Z5269,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z6680 u118 118),Z2242,Z2242⟩,⟨Z3152,(R Z7545 u82 82),Z3152,Z3152⟩⟩,⟨⟨(R u13 Z625 13),Z4446,(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R u32 Z1630 32),Z5580,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),(R Z6890 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z992,Z4718,Z992,Z992⟩,⟨(R Z1918 u97 97),Z5956,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2613 113),(R Z7048 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩,⟨⟨⟨Z282,Z3990,Z282,Z282⟩,⟨Z1313,Z5141,Z1313,Z1313⟩,⟨(R Z2134 u97 97),Z6448,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3009,(R (R Z7266 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R (R Z1516 u77 77) u85 85),Z5362,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2280 112),Z6731,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),(R Z7562 u82 82),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z719 u77 77),Z4514,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1654 96),Z5707,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z6950 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R (R Z7776 u52 52) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4815,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1977,(R Z6048 u82 82),Z1977,Z1977⟩,⟨(R u50 Z2751 50),(R (R Z7101 u52 52) u116 116),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1161 21),Z4945,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2018,(R (R Z6148 u52 52) u116 116),Z2018,Z2018⟩,⟨Z2832,Z7148,Z2832,Z2832⟩⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2178,(R (R Z6606 u52 52) u116 116),Z2178,Z2178⟩,⟨Z3075,(R (R Z7496 u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z539 75),Z4330,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1558 96),Z5484,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R Z6804 u82 82),Z2327,Z2327⟩,⟨Z3260,Z7617,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4602,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u48 Z2469 48),(R Z6991 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R (R Z7807 u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R u32 Z1206 32),Z5066,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z6224,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7202 u82 82),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z357,Z4138,Z357,Z357⟩,⟨(R u32 Z1430 32),Z5253,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2224 75),(R (R (R Z6656 u52 52) u116 116) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7533 u52 52) u82 82) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z587 u11 11),Z4398,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1600 96),Z5543,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6862,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R Z7705 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4670,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1873,Z5849,Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,(R (R (R Z7833 u52 52) u116 116) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5111,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,(R Z6400 u82 82),Z2079,Z2079⟩,⟨Z2984,(R Z7241 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z404,Z4202,Z404,Z404⟩,⟨(R u13 Z1476 13),Z5288,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2249 48),Z6692,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,(R Z7549 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R u13 Z634 13),Z4462,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6897,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,(R (R (R Z7722 u52 52) u89 89) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z1015 u52 52),Z4745,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1923 u97 97),Z6002,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7086 u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,⟨Z1317,Z5145,Z1317,Z1317⟩,⟨Z2143,(R (R Z6516 u89 89) u118 118),Z2143,Z2143⟩,⟨Z3031,Z7271,Z3031,Z3031⟩⟩,⟨⟨Z476,Z4266,Z476,Z476⟩,⟨(R u32 Z1520 32),Z5420,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6750 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,(R Z7566 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5727,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R (R Z6954 u82 82) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R (R (R Z7782 u52 52) u116 116) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u21 Z1100 21),Z4848,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1992,Z6074,Z1992,Z1992⟩,⟨Z2787,(R Z7120 u89 89),Z2787,Z2787⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5007,Z1184,Z1184⟩,⟨Z2022,Z6164,Z2022,Z2022⟩,⟨Z2836,Z7156,Z2836,Z2836⟩⟩,⟨⟨Z340,Z4090,Z340,Z340⟩,⟨(R u75 Z1403 75),Z5208,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u98 Z2182 98),Z6613,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3082,(R Z7500 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u75 Z545 75),Z4346,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1572,Z5501,Z1572,Z1572⟩,⟨Z2335,(R Z6830 u89 89),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7623 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z895,Z4618,Z895,Z895⟩,⟨(R (R Z1817 u67 67) u97 97),Z5794,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),(R Z7004 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,Z7813,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨(R u32 Z1215 32),Z5070,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z6352 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2930 113),(R Z7208 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,⟨(R u96 Z1444 96),Z5260,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R (R Z6664 u52 52) u116 116),Z2229,Z2229⟩,⟨Z3133,(R Z7537 u82 82),Z3133,Z3133⟩⟩,⟨⟨(R u75 Z593 75),Z4414,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R (R Z6871 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R Z7709 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z971,Z4686,Z971,Z971⟩,⟨Z1899,Z5864,Z1899,Z1899⟩,⟨(R u113 Z2515 113),(R Z7027 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,(R (R Z7837 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z266,Z3883,Z266,Z266⟩,⟨Z1255,Z5120,Z1255,Z1255⟩,⟨(R (R Z2107 u33 33) u57 57),Z6422,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z7246 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u1 Z414 1),Z4218,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u13 Z1482 13),Z5303,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2259 48),Z6708,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3165,(R (R (R Z7553 u52 52) u82 82) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z671,Z4478,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5658,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6909,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R Z7729 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4763,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u98 Z1951 98),Z6018,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2724 113),(R (R Z7090 u82 82) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3666⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4022,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1349,Z5161,Z1349,Z1349⟩,⟨(R Z2162 u34 34),(R Z6528 u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3037,(R (R (R Z7278 u52 52) u116 116) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z481,Z4282,Z481,Z481⟩,⟨(R u32 Z1530 32),Z5429,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2302 13),(R (R Z6758 u52 52) u116 116),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3234,(R (R Z7583 u89 89) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z749 u11 11),Z4546,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5733,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6958 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,(R Z7787 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1114,Z4871,Z1114,Z1114⟩,⟨Z2001,(R Z6084 u118 118),Z2001,Z2001⟩,⟨Z2807,(R Z7124 u89 89),Z2807,Z2807⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3759,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4910,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2009,Z6100,Z2009,Z2009⟩,⟨Z2821,(R Z7140 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,⟨(R (R Z1357 u82 82) u89 89),Z5173,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2168,(R (R Z6580 u52 52) u116 116),Z2168,Z2168⟩,⟨Z3046,(R Z7286 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z501,Z4302,Z501,Z501⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u13 Z2310 13),(R Z6797 u82 82),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3251,Z7601,Z3251,Z3251⟩⟩,⟨⟨Z777,Z4570,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5743,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6984 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3463,(R Z7798 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u85 85),Z5059,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2027,Z6202,Z2027,Z2027⟩,⟨Z2864,(R (R Z7161 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z348 u67 67),Z4110,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1414 32),Z5227,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R (R Z6630 u52 52) u116 116),Z2203,Z2203⟩,⟨(R Z3103 u116 116),(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 Z557 75),Z4366,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),Z5529,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u77 77),(R Z6837 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7698 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u50 Z902 50),Z4642,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1848 98),Z5824,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2479 112),Z7014,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3540,(R (R Z7820 u52 52) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3872,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5083,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z6380 u52 52) u82 82) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7213 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z386,Z4174,Z386,Z386⟩,⟨(R u96 Z1452 96),Z5265,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2234 75),(R (R Z6670 u52 52) u116 116),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3145,(R Z7542 u82 82),Z3145,Z3145⟩⟩,⟨⟨Z617,Z4434,Z617,Z617⟩,⟨(R u32 Z1627 32),Z5576,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6884,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7714 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z989,Z4706,Z989,Z989⟩,⟨Z1911,Z5887,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7035,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3617,Z7849,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z276,Z3978,Z276,Z276⟩,⟨(R (R Z1280 u17 17) u57 57),Z5137,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2130 u97 97),Z6436,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,Z7262,Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4238,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5332,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6725 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,(R (R Z7558 u82 82) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z697,Z4502,Z697,Z697⟩,⟨(R u96 Z1651 96),Z5701,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6916,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,(R Z7771 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4793,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u98 Z1963 98),(R Z6045 u82 82),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2748,(R Z7096 u89 89),Z2748,Z2748⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3763,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u21 Z1149 21),Z4931,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2015,Z6140,Z2015,Z2015⟩,⟨Z2828,Z7145,Z2828,Z2828⟩⟩,⟨⟨(R Z326 u5 5),Z4062,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1362,Z5184,Z1362,Z1362⟩,⟨Z2172,Z6592,Z2172,Z2172⟩,⟨Z3050,(R Z7493 u82 82),Z3050,Z3050⟩⟩,⟨⟨(R Z509 u66 66),Z4318,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1549 96),Z5473,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2314 13),(R (R Z6801 u82 82) u118 118),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3256,Z7611,Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4586,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5748,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z6988 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3500,(R (R Z7804 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z153,Z3858,Z153,Z153⟩,⟨(R Z1200 u85 85),Z5063,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6214 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2887 u116 116) u118 118),Z7168,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5240,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z6640,Z2217,Z2217⟩,⟨Z3109,(R (R Z7521 u82 82) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4382,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1581 32),Z5538,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,(R Z7702 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z944,Z4658,Z944,Z944⟩,⟨(R u98 Z1859 98),Z5833,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2483 112),Z7018,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,Z7828,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z5101,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z6390 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2966 50),Z7224,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z398,Z4190,Z398,Z398⟩,⟨Z1463,Z5281,Z1463,Z1463⟩,⟨(R u48 Z2243 48),(R Z6684 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,(R (R (R Z7546 u52 52) u82 82) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u13 Z628 13),Z4450,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1631 32),Z5582,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6892,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R (R (R Z7719 u52 52) u89 89) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z1001,Z4722,Z1001,Z1001⟩,⟨(R Z1919 u97 97),Z5958,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2614 113),Z7050,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩⟩,⟨⟨⟨Z283,Z3994,Z283,Z283⟩,⟨Z1314,Z5142,Z1314,Z1314⟩,⟨(R Z2135 u97 97),(R Z6504 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,(R Z7267 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4254,Z471,Z471⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5368,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6734 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),(R Z7563 u82 82),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z720 u77 77),Z4518,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1655 96),Z5720,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R Z6951 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,Z7779,Z3437,Z3437⟩⟩,⟨⟨Z1095,Z4816,Z1095,Z1095⟩,⟨Z1988,Z6052,Z1988,Z1988⟩,⟨(R u50 Z2752 50),(R Z7102 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1164 21),Z4971,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2019,(R Z6150 u118 118),Z2019,Z2019⟩,⟨Z2833,Z7151,Z2833,Z2833⟩⟩,⟨⟨Z334,Z4078,Z334,Z334⟩,⟨(R Z1383 u11 11),Z5192,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2179 98),(R (R Z6608 u52 52) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3077 u52 52),(R Z7497 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u75 Z541 75),Z4334,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1559 96),Z5486,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,(R Z6805 u82 82),Z2329,Z2329⟩,⟨Z3261,(R (R (R Z7618 u52 52) u116 116) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4606,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5785,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z7001,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R Z7808 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨(R u32 Z1209 32),Z5067,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z6226,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),(R (R Z7204 u82 82) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4142,Z359,Z359⟩,⟨(R u32 Z1431 32),Z5257,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2225 75),(R (R Z6658 u52 52) u116 116),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7534 u82 82) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z588 u11 11),Z4402,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1601 96),Z5557,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6868,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R (R (R Z7706 u52 52) u89 89) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4674,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5855,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2511 113),(R (R Z7023 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R (R (R Z7834 u52 52) u116 116) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3880,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5114,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R Z6408 u89 89),Z2083,Z2083⟩,⟨Z2985,(R (R (R Z7242 u52 52) u89 89) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z405,Z4206,Z405,Z405⟩,⟨(R u21 Z1477 21),Z5291,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2253 48),Z6696,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,(R Z7550 u82 82),Z3157,Z3157⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4466,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u96 Z1643 96),Z5603,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,Z6898,Z2399,Z2399⟩,⟨Z3392,(R (R Z7724 u89 89) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z1021,Z4751,Z1021,Z1021⟩,⟨Z1924,(R (R Z6006 u52 52) u116 116),Z1924,Z1924⟩,⟨(R Z2626 u116 116),(R Z7087 u82 82),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3660⟩⟩,⟨⟨⟨Z293,Z4010,Z293,Z293⟩,⟨Z1327,Z5146,Z1327,Z1327⟩,⟨Z2146,(R Z6520 u89 89),Z2146,Z2146⟩,⟨Z3032,(R (R Z7272 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z477,Z4270,Z477,Z477⟩,⟨(R u32 Z1521 32),Z5423,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z6751,Z2292,Z2292⟩,⟨Z3226,(R Z7579 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R u13 Z738 13),Z4534,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u98 Z1749 98),Z5728,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2432 112),(R Z6955 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,(R (R Z7783 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u21 Z1101 21),Z4850,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1993,Z6076,Z1993,Z1993⟩,⟨Z2795,(R Z7121 u89 89),Z2795,Z2795⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5030,Z1192,Z1192⟩,⟨Z2023,Z6168,Z2023,Z2023⟩,⟨Z2837,Z7157,Z2837,Z2837⟩⟩,⟨⟨Z341,Z4094,Z341,Z341⟩,⟨(R u75 Z1405 75),Z5211,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2185,Z6616,Z2185,Z2185⟩,⟨Z3088,(R (R Z7513 u82 82) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u75 Z548 75),Z4350,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1573 32),Z5505,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,(R Z6831 u89 89),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7625 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u50 Z896 50),Z4626,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1818,Z5807,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z7008,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,Z7814,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨(R u32 Z1216 32),Z5071,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R Z6366 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),(R (R (R Z7209 u52 52) u82 82) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z379,Z4158,Z379,Z379⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2230 75),(R (R Z6665 u52 52) u116 116),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3134,(R Z7538 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z594 75),Z4418,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1605 96),Z5564,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,(R Z7710 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z980,Z4690,Z980,Z980⟩,⟨Z1900,Z5865,Z1900,Z1900⟩,⟨(R u113 Z2517 113),(R Z7028 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,(R (R Z7838 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R Z1275 u17 17),Z5122,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6424,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z7247 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z4222,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5304,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2260 48),Z6712,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,(R (R (R Z7554 u52 52) u82 82) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u13 Z676 13),Z4482,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1647 96),Z5661,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6910,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7731 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4767,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1954,Z6022,Z1954,Z1954⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7091 u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3668⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4026,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1352,Z5163,Z1352,Z1352⟩,⟨(R u98 Z2164 98),(R Z6529 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3042,(R (R Z7280 u52 52) u116 116),Z3042,Z3042⟩⟩,⟨⟨Z484,Z4286,Z484,Z484⟩,⟨(R u32 Z1531 32),Z5430,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2304 13),Z6761,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3235,(R Z7584 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u75 Z767 75),Z4550,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5738,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6966 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,(R Z7788 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1121,Z4879,Z1121,Z1121⟩,⟨Z2002,Z6088,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7125 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34268 ok34268)
