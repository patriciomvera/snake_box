import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s20914 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 9150422816960100646942) (lf 172045) (lf 172045)) (node (lf 137451705696443) (lf 9395453964) (lf 137451705696443) (lf 137451705696443)) (lf 14832853205) (lf 3440927)) (node (node (lf 1252047979033067543) (lf 9372062977818008420398) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 117111747322053) (lf 135247849275412) (lf 117111747322053) (lf 117111747322053)) (lf 66527500509225) (lf 3490145)) (node (node (lf 161631833489447) (lf 1157554856002420748) (lf 161631833489447) (lf 161631833489447)) (node (lf 130305886871693) (lf 1107996566926999574) (lf 130305886871693) (lf 130305886871693)) (lf 1675407239156768852) (lf 7822239221555506102288)) (node (node (lf 3288702993) (lf 13153894433) (lf 3288702993) (lf 3288702993)) (node (lf 134155184308437) (lf 13154009156) (lf 134155184308437) (lf 134155184308437)) (lf 1144052310303523002) (lf 711654511353249820))) (node (node (node (lf 24740957921293) (lf 7822203205952626606120) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992669) (lf 9224254819355742208012) (lf 12684992669) (lf 12684992669)) (lf 17114587355) (lf 3391789)) (node (node (lf 51129237069845) (lf 9372026953419035902006) (lf 51129237069845) (lf 51129237069845)) (node (lf 126458200178887) (lf 1126007667169984532) (lf 126458200178887) (lf 126458200178887)) (lf 1117024664621220008) (lf 3482023)) (node (node (lf 11342766245) (lf 141300398063636) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 108857154650138) (lf 114912858300559) (lf 114912858300559)) (lf 1684415537855774774) (lf 6198817661073102192664)) (node (node (lf 1532085) (lf 17248632906) (lf 1532085) (lf 1532085)) (node (lf 1108007568621101254) (lf 13288226886) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 14093889002893308837950) (lf 8043600157037493141532))) (node (node (node (lf 1171471) (lf 7527055302971760164908) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 909805195020632078) (lf 12819292335) (lf 12819292335)) (lf 106390194915959185433296928) (lf 3547567)) (node (node (lf 52228882915343) (lf 1144024264971616328) (lf 52228882915343) (lf 52228882915343)) (node (lf 14564270277) (lf 135247849734164) (lf 14564270277) (lf 14564270277)) (lf 68726792233005) (lf 3244411)) (node (node (lf 3020201997) (lf 2105366) (lf 3020201997) (lf 3020201997)) (node (lf 7583965257) (lf 16778215450) (lf 7583965257) (lf 7583965257)) (lf 9150697582724241866934) (lf 8043564126041450856472)) (node (node (lf 65424767508519) (lf 1157559260491448428) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 135253487173706) (lf 14564384921) (lf 14564384921)) (lf 3252619) (lf 8043744272225569259548))) (node (node (node (lf 9731956877) (lf 7896026214343152943150) (lf 9731956877) (lf 9731956877)) (node (lf 1564833) (lf 91262015422484) (lf 1564833) (lf 1564833)) (lf 2900074) (lf 3490125)) (node (node (lf 270353) (lf 1080983765658763354) (lf 270353) (lf 270353)) (node (lf 59928820162635) (lf 882795691481792534) (lf 59928820162635) (lf 59928820162635)) (lf 13577380161131920359472) (lf 7600743184681767469072)) (node (node (lf 1433647) (lf 1157554857613033508) (lf 1433647) (lf 1433647)) (node (lf 185823505580115) (lf 9224254833649393369126) (lf 185823505580115) (lf 185823505580115)) (lf 9445854497302812229816) (lf 8855401009271242670104)) (node (node (lf 8120639513) (lf 882782497342128140) (lf 8120639513) (lf 8120639513)) (lf 67626072629275) (lf 3211543) (lf 7895990176750040891422)))) (node (node (node (node (lf 565269) (lf 8043699237328807100446) (lf 565269) (lf 565269)) (node (lf 4094124061) (lf 7453223273088327909388) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3211559)) (node (node (lf 10330573028833030774806) (lf 9371864822732938641460) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 14228750533) (lf 11006148628) (lf 14228750533) (lf 14228750533)) (lf 136905372803303) (lf 3195235)) (node (node (lf 127005875314855) (lf 1125988426924900364) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 16778215446) (lf 130305886822541) (lf 130305886822541)) (lf 136355885498580) (lf 7822347307946563190800)) (node (node (lf 7583703057) (lf 1157552660871446598) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 129755526299716) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 6862963500321660567580))) (node (node (node (lf 5167620109) (lf 9371765736944066543656) (lf 5167620109) (lf 5167620109)) (node (lf 4228341807) (lf 111060070252556) (lf 4228341807) (lf 4228341807)) (lf 14967038111) (lf 3391797)) (node (node (lf 85837127663781805736280076) (lf 8043699252721969889338) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 13288128532) (lf 57729796874311) (lf 57729796874311)) (lf 893035) (lf 3309941)) (node (node (lf 15637749927) (lf 141302814277652) (lf 15637749927) (lf 15637749927)) (node (lf 122609439694991) (lf 1126008766681628698) (lf 122609439694991) (lf 122609439694991)) (lf 140204444672231) (lf 7822131139562495524888)) (node (node (lf 33538661720085) (lf 1318994) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568621101254) (lf 135253218738246) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230) (lf 7527109337371195686940))) (node (node (node (lf 43433863667727) (lf 9371783753541599313964) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325167) (lf 9529638926) (lf 17114325167) (lf 17114325167)) (lf 2105567) (lf 3293511)) (node (node (lf 52231030431767) (lf 9372062994310682837068) (lf 52231030431767) (lf 52231030431767)) (node (lf 50033081294923) (lf 1099008059235991572) (lf 50033081294923) (lf 50033081294923)) (lf 132507057873101) (lf 3441021)) (node (node (lf 90673421238059478307602444) (lf 107762944606234) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448521) (lf 107763145932836) (lf 14027448521) (lf 14027448521)) (lf 66528440393833) (lf 7822239225953552613400)) (node (node (lf 135802102669479) (lf 1157562559026380908) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 15838576722) (lf 16711885001) (lf 16711885001)) (lf 3449251) (lf 9371927859933582409756))) (node (node (node (lf 1946361877) (lf 7822347324439237607470) (lf 1946361877) (lf 1946361877)) (node (lf 2105533) (lf 127550328324116) (lf 2105533) (lf 2105533)) (lf 16242262246) (lf 3195219)) (node (node (lf 1319057) (lf 1144046255204171888) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 11140382742) (lf 59928551710733) (lf 59928551710733)) (lf 9445818463007429755056) (lf 6420169578360718196752)) (node (node (lf 11142112670088899641358) (lf 1125990077601628196) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132995625029) (lf 129753513033766) (lf 51132995625029) (lf 51132995625029)) (lf 69827377979499) (lf 6198817663272125448220)) (node (node (lf 12416622761) (lf 9395404812) (lf 12416622761) (lf 12416622761)) (lf 122060556427466) (lf 3408153) (lf 8043591150937750011934)))) (node (node (node (node (lf 13490266257) (lf 8043735266125826129950) (lf 13490266257) (lf 13490266257)) (node (lf 4094009373) (lf 9076545758776975998988) (lf 4094009373) (lf 4094009373)) (lf 6376087631) (lf 3457321)) (node (node (lf 50029859676187) (lf 9371846809433940754486) (lf 50029859676187) (lf 50029859676187)) (node (lf 179225630408775) (lf 891820483057057812) (lf 179225630408775) (lf 179225630408775)) (lf 136905372803273) (lf 3342691)) (node (node (lf 126456052383911) (lf 882794047180668942) (lf 126456052383911) (lf 126456052383911)) (node (lf 8707854109071898132620) (lf 11140382746) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136355885252788) (lf 5829873772398985314328)) (node (node (lf 11879686313) (lf 17248600134) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470487) (lf 137452107808836) (lf 52232641470487) (lf 52232641470487)) (lf 114852675792889672658288700) (lf 7600842270470639566876))) (node (node (node (lf 112710479126669) (lf 7822347321140702724136) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341879) (lf 9395912716) (lf 8523341879) (lf 8523341879)) (lf 778333) (lf 3391803)) (node (node (lf 120958896832669) (lf 8043744288718243676218) (lf 120958896832669) (lf 120958896832669)) (node (lf 114912455614661) (lf 111056177938452) (lf 114912455614661) (lf 114912455614661)) (lf 16846266603) (lf 3408249)) (node (node (lf 15637749925) (lf 2105364) (lf 15637749925) (lf 15637749925)) (node (lf 999913480378728590) (lf 129749620506650) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905775308983) (lf 711652312329994264)) (node (node (lf 12416622757) (lf 141303753916498) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 1062960569982271562) (lf 8120901717) (lf 8120901717)) (lf 1056895) (lf 837755300919853084))) (node (node (node (lf 113260302041231) (lf 9371864818334892130348) (lf 113260302041231) (lf 113260302041231)) (node (lf 516145) (lf 90169483231246) (lf 516145) (lf 516145)) (lf 2105565) (lf 3539273)) (node (node (lf 122056529404046) (lf 9150548944137946316878) (lf 122056529404046) (lf 122056529404046)) (node (lf 1486246157188972619) (lf 16778215444) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 131957302051020) (lf 3359103)) (node (node (lf 103915460010125) (lf 1318938) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 9224281854147646013476) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950943288) (lf 9371765728147973521432)) (node (node (lf 135802505322663) (lf 16778535034) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278219) (lf 16778215506) (lf 51133398278219) (lf 51133398278219)) (lf 3244303) (lf 6862945487022662680606))) (node (node (node (lf 3557007381) (lf 9371873826633658515502) (lf 3557007381) (lf 3557007381)) (node (lf 2105521) (lf 137447140933652) (lf 2105521) (lf 2105521)) (lf 16577781959) (lf 3342675)) (node (node (lf 99517413531813) (lf 134151224172660) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 1107993268392067094) (lf 114912724082885) (lf 114912724082885)) (lf 16846348531) (lf 6198817656675055681552)) (node (node (lf 104465417232550) (lf 11141390374) (lf 104465417232550) (lf 104465417232550)) (node (lf 51132995510293) (lf 108864805060676) (lf 51132995510293) (lf 51132995510293)) (lf 69827243499579) (lf 6862900449926877265948)) (node (node (lf 16711622825) (lf 747674506507763724) (lf 16711622825) (lf 16711622825)) (lf 137453853434058) (lf 3522841) (lf 9371765731446508404766)))) (node (node (node (node (lf 13423149200) (lf 981871588507598878) (lf 13423149200) (lf 13423149200)) (node (lf 12685107373) (lf 8560172032700990390284) (lf 12685107373) (lf 12685107373)) (lf 8523604055) (lf 3195179)) (node (node (lf 1270064576834289691) (lf 7896161326730020814902) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 127007486189767) (lf 1062957271447273492) (lf 127007486189767) (lf 127007486189767)) (lf 1117024664621465800) (lf 3285391)) (node (node (lf 10920940896786848227366) (lf 1157559254183215118) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 52232104534087) (lf 13153894426) (lf 52232104534087) (lf 52232104534087)) (lf 66528440148023) (lf 7600761203478323494936)) (node (node (lf 16174686377) (lf 111059332120650) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907479) (lf 8560199086184591867974) (lf 65427317907479) (lf 65427317907479)) (lf 14093889002893577470046) (lf 6862999529118679597084))) (node (node (node (lf 112160656195725) (lf 963862687556223016) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819325111) (lf 134149814779916) (lf 12819325111) (lf 12819325111)) (lf 761937) (lf 3440961)) (node (node (lf 17044242358287) (lf 9371927876426256826426) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270279) (lf 1107996566926999572) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 3506553)) (node (node (lf 163834346553388) (lf 141298250317846) (lf 163834346553388) (lf 163834346553388)) (node (lf 7583965263) (lf 137447141425178) (lf 7583965263) (lf 7583965263)) (lf 135805189939383) (lf 9371702677753190219800)) (node (node (lf 16443154597) (lf 1157560359734657128) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 9076843030437243453514) (lf 8120901657) (lf 8120901657)) (lf 2105599) (lf 9371864809538799108124))) (node (node (node (lf 1187857) (lf 9372026947921477763116) (lf 1187857) (lf 1187857)) (node (lf 1056817) (lf 9530130446) (lf 1056817) (lf 1056817)) (lf 1777825) (lf 3260747)) (node (node (lf 1318945) (lf 9372026969911710318676) (lf 1318945) (lf 1318945)) (node (lf 128656686547147) (lf 129749620047894) (lf 128656686547147) (lf 128656686547147)) (lf 1974385) (lf 3506559)) (node (node (lf 846773498580074636) (lf 882795697723179044) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 135250937036836) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554793) (lf 9371873814539030609944)) (node (node (lf 3825639449) (lf 9224011624975863758860) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 137455329034356) (lf 67626341195803) (lf 67626341195803)) (lf 3440913) (lf 6862963501421172195358))) (node (node (node (lf 47830836387863) (lf 9150548926545760272430) (lf 47830836387863) (lf 47830836387863)) (node (lf 46734412161093) (lf 5503139860) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3375457)) (node (node (lf 12081004709) (lf 1157515273583230988) (lf 12081004709) (lf 12081004709)) (node (lf 130305886871749) (lf 1044946171204288534) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867093) (lf 7527046280379342618640)) (node (node (lf 104465350049934) (lf 141300398178372) (lf 104465350049934) (lf 104465350049934)) (node (lf 134704738771141) (lf 9002920942854914785348) (lf 134704738771141) (lf 134704738771141)) (lf 140204578660539) (lf 7895918118056491204636)) (node (node (lf 8254873627) (lf 1125976880844029964) (lf 8254873627) (lf 8254873627)) (lf 6241820701) (lf 3326235) (lf 7822257243650597011486))))) (node (node (node (node (node (lf 303117) (lf 837756400431480862) (lf 303117) (lf 303117)) (node (lf 1548349) (lf 1098955282677186572) (lf 1548349) (lf 1548349)) (lf 14832853197) (lf 3490079)) (node (node (lf 1252047979033116695) (lf 1144009971320455214) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 116561924391109) (lf 137447140966420) (lf 116561924391109) (lf 116561924391109)) (lf 1621361844068098120) (lf 3514795)) (node (node (lf 161631833538599) (lf 10805673996) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306155323589) (lf 671766) (lf 130306155323589) (lf 130306155323589)) (lf 1675405039931916340) (lf 9371765723749927010320)) (node (node (lf 7583703085) (lf 13154656324) (lf 7583703085) (lf 7583703085)) (node (lf 134154915848388) (lf 1107993268392181828) (lf 134154915848388) (lf 134154915848388)) (lf 1144052309766652090) (lf 9371657643955939688476))) (node (node (node (lf 42333143965709) (lf 7895990182247599030312) (lf 42333143965709) (lf 42333143965709)) (node (lf 851282596235411612) (lf 108861046964236) (lf 851282596235411612) (lf 851282596235411612)) (lf 14967070879) (lf 3457325)) (node (node (lf 33537051025421) (lf 9372062982216054931510) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 909835981346619412) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 3506545)) (node (node (lf 128104447402149) (lf 141300532297748) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 1044943972181000218) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672243) (lf 6420178589958019465240)) (node (node (lf 1532087) (lf 141302814277714) (lf 1532087) (lf 1532087)) (node (lf 122060287959238) (lf 1126008766681727046) (lf 122060287959238) (lf 122060287959238)) (lf 140204578889951) (lf 819740902410338332))) (node (node (node (lf 25840603766799) (lf 9371765739143089799212) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292319) (lf 9529622542) (lf 12819292319) (lf 12819292319)) (lf 1827037) (lf 3178821)) (node (node (lf 52231030431771) (lf 9371900864724097204300) (lf 52231030431771) (lf 52231030431771)) (node (lf 15638012101) (lf 137447141425172) (lf 15638012101) (lf 15638012101)) (lf 13429788193594314407980) (lf 3375485)) (node (node (lf 7315234853) (lf 141303753916438) (lf 7315234853) (lf 7315234853)) (node (lf 5436416017) (lf 7231871364596804927524) (lf 5436416017) (lf 5436416017)) (lf 9372063017957162926262) (lf 8855220865286147522584)) (node (node (lf 65424633159703) (lf 1108015261510713452) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 137452510462026) (lf 14564368585) (lf 14564368585)) (lf 3285391) (lf 8855419025868775440412))) (node (node (node (lf 14026940559) (lf 9150404811357684154414) (lf 14026940559) (lf 14026940559)) (node (lf 2105535) (lf 107756703105044) (lf 2105535) (lf 2105535)) (lf 1925351) (lf 3359055)) (node (node (lf 1319071) (lf 9372026973210245202010) (lf 1319071) (lf 1319071)) (node (lf 59928551710789) (lf 11006148630) (lf 59928551710789) (lf 59928551710789)) (lf 111225898279994892218925104) (lf 7822104113566684741648)) (node (node (lf 3288719399) (lf 17248321572) (lf 3288719399) (lf 3288719399)) (node (lf 185823505596499) (lf 108862791794726) (lf 185823505596499) (lf 185823505596499)) (lf 9445854497302006923448) (lf 9371909843336049639448)) (node (node (lf 12416639157) (lf 891789696731086860) (lf 12416639157) (lf 12416639157)) (lf 138003542139083) (lf 3277079) (lf 8043564129339985739806)))) (node (node (node (node (lf 565285) (lf 9371864810638310735902) (lf 565285) (lf 565285)) (node (lf 8389107771) (lf 90169349013516) (lf 8389107771) (lf 8389107771)) (lf 14832738461) (lf 3260711)) (node (node (lf 10330573028833030774804) (lf 9372026952319524274228) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1630279) (lf 882796790993436692) (lf 1630279) (lf 1630279)) (lf 132506789404841) (lf 3228003)) (node (node (lf 127005875364007) (lf 1157562552583929868) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 882795691481792538) (lf 130306960629901) (lf 130306960629901)) (lf 136355885498548) (lf 8043735258429244735504)) (node (node (lf 11879702701) (lf 1062958374515998790) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254355) (lf 9003074065242245660740) (lf 65426915254355) (lf 65426915254355)) (lf 68727329366109) (lf 8043555121041219354652))) (node (node (node (lf 5167751181) (lf 8043618178033072422952) (lf 5167751181) (lf 5167751181)) (node (lf 4228341791) (lf 9002920912068589207564) (lf 4228341791) (lf 4228341791)) (lf 17114587343) (lf 3359031)) (node (node (lf 85837127663781805736230924) (lf 9371864826031473524794) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 1098987168514752532) (lf 57730333745223) (lf 57730333745223)) (lf 8255266891) (lf 3211639)) (node (node (lf 11879653541) (lf 141303082745876) (lf 11879653541) (lf 11879653541)) (node (lf 122609439662223) (lf 111056177938458) (lf 122609439662223) (lf 122609439662223)) (lf 140204444672215) (lf 7895918115857467949080)) (node (node (lf 64324987297813) (lf 1056850) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145734) (lf 137452242026566) (lf 135254830145734) (lf 135254830145734)) (lf 1153061709118423230) (lf 8043618171436002656284))) (node (node (node (lf 1216014783430770703) (lf 8855355984270085161004) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325151) (lf 882783596853805070) (lf 17114325151) (lf 17114325151)) (lf 1826977) (lf 3424585)) (node (node (lf 86441664369572614550765582) (lf 1144026463994871884) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12175328519692063703115) (lf 1108015258624950292) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 132507057873069) (lf 3473789)) (node (node (lf 97318390243469) (lf 141300800765978) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 891802891676336164) (lf 16174948559) (lf 16174948559)) (lf 66528440295513) (lf 7896026202248525037592)) (node (node (lf 12819292327) (lf 16375513121) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 1099008059235991634) (lf 14564270233) (lf 14564270233)) (lf 3482023) (lf 9372026939125384740892))) (node (node (node (lf 29139004497941) (lf 7896134300734210031662) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515681) (lf 180244) (lf 1515681) (lf 1515681)) (lf 16577798375) (lf 3227987)) (node (node (lf 1351717) (lf 1144050653250683000) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 107757643005974) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 6862891436130552741904)) (node (node (lf 97318524477583) (lf 1157562554194542628) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158341) (lf 134151559610406) (lf 64327135158341) (lf 64327135158341)) (lf 69827377979483) (lf 6346391615862070296604)) (node (node (lf 12416622745) (lf 1098955282677137420) (lf 12416622745) (lf 12416622745)) (lf 137453853442267) (lf 3424537) (lf 6863008537417445982238)))) (node (node (node (node (lf 13490266265) (lf 8043744273325080887326) (lf 13490266265) (lf 13490266265)) (node (lf 8389107757) (lf 7305793435686459179020) (lf 8389107757) (lf 8389107757)) (lf 8523604059) (lf 3506473)) (node (node (lf 50031738724379) (lf 9371864823832450269238) (lf 50031738724379) (lf 50031738724379)) (node (lf 179226167279687) (lf 909834881834975252) (lf 179226167279687) (lf 179226167279687)) (lf 136905372803241) (lf 3211625)) (node (node (lf 126456052433063) (lf 1157552657113350158) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707854109071898083468) (lf 891820483057057818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543) (lf 6420169582758764707864)) (node (node (lf 11879686289) (lf 1157560357452955718) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 9076897070334237114436) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672121417788) (lf 8043564128240474112028))) (node (node (node (lf 112711552868493) (lf 7896134297435675148328) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243487) (lf 1098955282677645324) (lf 4228243487) (lf 4228243487)) (lf 778329) (lf 3350935)) (node (node (lf 990895282853224588) (lf 8855419042361449857082) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119310502125765) (lf 1062960569982205972) (lf 119310502125765) (lf 119310502125765)) (lf 15906726091) (lf 3424633)) (node (node (lf 8560118009301034123428) (lf 141303619682324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 999913480378695822) (lf 671770) (lf 999913480378695822) (lf 999913480378695822)) (lf 140204310421719) (lf 6715371531134182948888)) (node (node (lf 16443187381) (lf 1157554862176436328) (lf 16443187381) (lf 16443187381)) (node (lf 5973385241) (lf 13556662346) (lf 5973385241) (lf 5973385241)) (lf 1056893) (lf 9371783744745506291740))) (node (node (node (lf 113261375783055) (lf 9150566939844758159404) (lf 113261375783055) (lf 113261375783055)) (node (lf 499761) (lf 882783597793673230) (lf 499761) (lf 499761)) (lf 1810593) (lf 3162443)) (node (node (lf 122058542678175) (lf 9371909873022863589454) (lf 122058542678175) (lf 122058542678175)) (node (lf 120410416455883) (lf 91262015455254) (lf 120410416455883) (lf 120410416455883)) (lf 131957302050988) (lf 3383707)) (node (node (lf 130304812884133) (lf 2105370) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 11006525476) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950812216) (lf 8043618169236979400728)) (node (node (lf 1107989974287311014) (lf 17249026170) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909905995) (lf 135255500439656) (lf 52232909905995) (lf 52232909905995)) (lf 3293455) (lf 7822176178857304195102))) (node (node (node (lf 5704491029) (lf 7896161322331974303790) (lf 5704491029) (lf 5704491029)) (node (lf 2105505) (lf 107756703137812) (lf 2105505) (lf 2105505)) (lf 16577781927) (lf 3375445)) (node (node (lf 98967590600869) (lf 88520081440780) (lf 98967590600869) (lf 98967590600869)) (node (lf 130306155323595) (lf 1126007667169984534) (lf 130306155323595) (lf 130306155323595)) (lf 2023667) (lf 6862900443329807499280)) (node (node (lf 96768768655502) (lf 17248337958) (lf 96768768655502) (lf 96768768655502)) (node (lf 64327672045589) (lf 9002902928456405270596) (lf 64327672045589) (lf 64327672045589)) (lf 13946306041455445884986) (lf 7379409283991684235292)) (node (node (lf 16711622809) (lf 882782497342144524) (lf 16711622809) (lf 16711622809)) (lf 8389369947) (lf 3244315) (lf 7379535385880762466334)))) (node (node (node (node (lf 13423149208) (lf 9371927861033094037534) (lf 13423149208) (lf 13423149208)) (node (lf 12685107357) (lf 107761535320076) (lf 12685107357) (lf 12685107357)) (lf 8523603999) (lf 3244331)) (node (node (lf 1286173) (lf 9371900852629469298742) (lf 1286173) (lf 1286173)) (node (lf 117661570236615) (lf 13153894420) (lf 117661570236615) (lf 117661570236615)) (lf 1117024664621465768) (lf 3408241)) (node (node (lf 10920940896786848227364) (lf 8657223700) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 43435743043599) (lf 1107993268392067098) (lf 43435743043599) (lf 43435743043599)) (lf 69826975031351) (lf 7895909108658213191704)) (node (node (lf 12550856885) (lf 141300800831562) (lf 12550856885) (lf 12550856885)) (node (lf 65426780905495) (lf 111063962566726) (lf 65426780905495) (lf 65426780905495)) (lf 14093889002893577470014) (lf 8043591149838238384156))) (node (node (node (lf 112161729937549) (lf 9371909852132142661672) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819325103) (lf 137448349712396) (lf 12819325103) (lf 12819325103)) (lf 729169) (lf 3473729)) (node (node (lf 34636696870935) (lf 9372026955618059157562) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012103) (lf 1126010965704917012) (lf 15638012103) (lf 15638012103)) (lf 68727060930637) (lf 3539321)) (node (node (lf 163834346553390) (lf 17247649814) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465169) (lf 15570108442) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363734) (lf 7600842268271616311320)) (node (node (lf 1098981675520925860) (lf 1126027460996972648) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384981) (lf 129755928952906) (lf 14564384981) (lf 14564384981)) (lf 2105593) (lf 8043708243428550230044))) (node (node (node (lf 82209907429036952849072140) (lf 9372062976718496792620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96718788214909369626001440) (lf 1125977980356149262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105553) (lf 3293515)) (node (node (lf 270367) (lf 1144030862041382996) (lf 270367) (lf 270367)) (node (lf 128657491853515) (lf 213014) (lf 128657491853515) (lf 128657491853515)) (lf 62129722695761) (lf 3539327)) (node (node (lf 1062952877965025444) (lf 1157533966891794468) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1522266157846528083) (lf 137449960325156) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775554777) (lf 7896161310237346398232)) (node (node (lf 8120639541) (lf 76967290503180) (lf 8120639541) (lf 8120639541)) (lf 67626072694859) (lf 3457297) (lf 8043555122140730982430))) (node (node (node (lf 47832447000599) (lf 963865986091106350) (lf 47832447000599) (lf 47832447000599)) (node (lf 5704851525) (lf 129749620047892) (lf 5704851525) (lf 5704851525)) (lf 66528037642313) (lf 3408225)) (node (node (lf 1368103) (lf 882794047046451212) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1062960569982205974) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867061) (lf 7600842263873569800208)) (node (node (lf 3288719401) (lf 1157552660737228868) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 9076707919149887209540) (lf 134705007206597) (lf 134705007206597)) (lf 138004481663163) (lf 8043492070646436053020)) (node (node (lf 11585104751533025091610) (lf 891789696731136012) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8389369933) (lf 3391773) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 565261) (lf 9371783745845017919518) (lf 565261) (lf 565261)) (node (lf 4094124085) (lf 1125976880844062732) (lf 4094124085) (lf 4094124085)) (lf 14832853149) (lf 3522847)) (node (node (lf 10330428900450345598996) (lf 9371765743541136310324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13691846853) (lf 882795691481792532) (lf 13691846853) (lf 13691846853)) (lf 1621357445551554600) (lf 3539297)) (node (node (lf 100617059377319) (lf 17248124940) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 15570108438) (lf 114912724033677) (lf 114912724033677)) (lf 1675407238955171892) (lf 8043618164838932889616)) (node (node (lf 3288670225) (lf 17248583748) (lf 3288670225) (lf 3288670225)) (node (lf 134155184283844) (lf 1126007667170099268) (lf 134155184283844) (lf 134155184283844)) (lf 1130536563082215610) (lf 6862945485923151052828))) (node (node (node (lf 42334217707533) (lf 7896026211044618059816) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564735) (lf 9224263826554996965388) (lf 1564735) (lf 1564735)) (lf 14967038159) (lf 3506477)) (node (node (lf 51129237069837) (lf 1144014369366966326) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964805) (lf 108857154650132) (lf 48933166964805) (lf 48933166964805)) (lf 8255283307) (lf 3539313)) (node (node (lf 11879653543) (lf 10805198868) (lf 11879653543) (lf 11879653543)) (node (lf 122609439695047) (lf 13288128538) (lf 122609439695047) (lf 122609439695047)) (lf 136905775538391) (lf 6862900447727854010392)) (node (node (lf 133053390700724) (lf 141303082745938) (lf 133053390700724) (lf 133053390700724)) (node (lf 135254830153943) (lf 127556637229126) (lf 135254830153943) (lf 135254830153943)) (lf 140204578889919) (lf 9371765730346996776988))) (node (node (node (lf 43432789811215) (lf 8043618180232095678508) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325175) (lf 1125977980355641358) (lf 17114325175) (lf 17114325175)) (lf 1827033) (lf 3211591)) (node (node (lf 34636696838159) (lf 9371927886321861476428) (lf 34636696838159) (lf 34636696838159)) (node (lf 8560262142083443769540) (lf 15570108436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13429734148749316948012) (lf 3391869)) (node (node (lf 7315365933) (lf 137449758998550) (lf 7315365933) (lf 7315365933)) (node (lf 7583965201) (lf 91270471270436) (lf 7583965201) (lf 7583965201)) (lf 9372058511608756486326) (lf 8043591147639215128600)) (node (node (lf 11437512784544570728470) (lf 1157560360003092588) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16711885013) (lf 15570108498) (lf 16711885013) (lf 16711885013)) (lf 3350935) (lf 9150566931048665137180))) (node (node (node (lf 14026940557) (lf 8043618181331607306286) (lf 14026940557) (lf 14026940557)) (node (lf 1548465) (lf 108856348950548) (lf 1548465) (lf 1548465)) (lf 1990887) (lf 3440975)) (node (node (lf 1319069) (lf 1117012562677792858) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 1125990074983677974) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011597390000) (lf 8043465042451602014224)) (node (node (lf 4228243495) (lf 1157559255659610148) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 111061815083046) (lf 1744981) (lf 1744981)) (lf 9445854496202495295672) (lf 9372026936926361485336)) (node (node (lf 12416639129) (lf 909804095509004300) (lf 12416639129) (lf 12416639129)) (lf 138003676356811) (lf 3293463) (lf 9371729702649489375262)))) (node (node (node (node (lf 11342651537) (lf 7822347315643144585246) (lf 11342651537) (lf 11342651537)) (node (lf 4094074909) (lf 7231871351402665394188) (lf 4094074909) (lf 4094074909)) (lf 1826911) (lf 3309863)) (node (node (lf 118759605141657) (lf 1144013269855338548) (lf 118759605141657) (lf 118759605141657)) (node (lf 1468220762757857351) (lf 11140382740) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136904835915977) (lf 3260771)) (node (node (lf 100067236446375) (lf 141296773791758) (lf 100067236446375) (lf 100067236446375)) (node (lf 8707854109071898132676) (lf 11006148634) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1117027414004367540) (lf 9371900831738748370960)) (node (node (lf 11879702697) (lf 1157554859894734918) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587159) (lf 134153572876356) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672658419804) (lf 774704906136551452))) (node (node (node (lf 42334217805837) (lf 9371846801737359360040) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341883) (lf 9224281840953506480140) (lf 8523341883) (lf 8523341883)) (lf 14966972575) (lf 3424567)) (node (node (lf 103364831715468) (lf 8043708259921224646714) (lf 103364831715468) (lf 103364831715468)) (node (lf 12101532535098593321030) (lf 1107994367903711252) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1007723) (lf 3252619)) (node (node (lf 128104984289445) (lf 270356) (lf 128104984289445) (lf 128104984289445)) (node (lf 999913480378728646) (lf 13556596762) (lf 999913480378728646) (lf 999913480378728646)) (lf 140204444672183) (lf 8043492068447412797464)) (node (node (lf 11363716799950966136868) (lf 2105426) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401685) (lf 9224471024023693590598) (lf 5973401685) (lf 5973401685)) (lf 1153061708849987774) (lf 8855274910680699322396))) (node (node (node (lf 113811198713999) (lf 9150503889449974857772) (lf 113811198713999) (lf 113811198713999)) (node (lf 9371806279240076607646) (lf 78070828711950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1810649) (lf 3457353)) (node (node (lf 122608365592719) (lf 7896161339924160348238) (lf 122608365592719) (lf 122608365592719)) (node (lf 1486246156383649867) (lf 16375513108) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 130307900154029) (lf 3506557)) (node (node (lf 130304007577765) (lf 17247649818) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 108862657576996) (lf 14027432137) (lf 14027432137)) (lf 66528440295481) (lf 8855256894083166552088)) (node (node (lf 16577454263) (lf 17248977012) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 16375513170) (lf 16711884953) (lf 16711884953)) (lf 3514795) (lf 1144000075715805212))) (node (node (node (lf 46731190542357) (lf 8855364992568851546158) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105529) (lf 134148203397140) (lf 2105529) (lf 2105529)) (lf 15638257863) (lf 3277139)) (node (node (lf 3020234789) (lf 141302814277665) (lf 3020234789) (lf 3020234789)) (node (lf 100344827939109294114947084) (lf 1062957271447273494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846332147) (lf 7600761199080276983824)) (node (node (lf 105015105872015) (lf 882796797234806822) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 135251071254566) (lf 46734814781461) (lf 46734814781461)) (lf 69827377979451) (lf 6420178592157042720796)) (node (node (lf 16711622837) (lf 1125976880844013580) (lf 16711622837) (lf 16711622837)) (lf 1126021967399051466) (lf 3473689) (lf 7822239229252087496734)))) (node (node (node (node (lf 11275534480) (lf 8855419026968287068190) (lf 11275534480) (lf 11275534480)) (node (lf 8389107741) (lf 7453367388276404027404) (lf 8389107741) (lf 8389107741)) (lf 6376087583) (lf 3522857)) (node (node (lf 50031738740763) (lf 7896134305132256542774) (lf 50031738740763) (lf 50031738740763)) (node (lf 179226167328839) (lf 107757643005972) (lf 179226167328839) (lf 179226167328839)) (lf 132506789159081) (lf 3178861)) (node (node (lf 1384489) (lf 10805690382) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 909834881834975258) (lf 1695823) (lf 1695823)) (lf 69827109511255) (lf 6715317487938654404632)) (node (node (lf 16174686381) (lf 111056177938465) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 9224480030123436720196) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792886373586534460) (lf 783712105391308828))) (node (node (node (lf 112711552966797) (lf 9371873823335123632168) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341871) (lf 1125976880844521484) (lf 8523341871) (lf 8523341871)) (lf 778273) (lf 3375425)) (node (node (lf 990895282853224588) (lf 9150566947541339553850) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128106595147973) (lf 13556596756) (lf 128106595147973) (lf 128106595147973)) (lf 16846250187) (lf 3449251)) (node (node (lf 1342130966965370924) (lf 141303753916436) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712209) (lf 134148203888666) (lf 1712209) (lf 1712209)) (lf 135805995245751) (lf 7895963151853741735960)) (node (node (lf 12685058213) (lf 17248878696) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 1098989367538106442) (lf 8120901705) (lf 8120901705)) (lf 1056889) (lf 8043681221830785957916))) (node (node (node (lf 927837191354318991) (lf 981879285088993324) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 466993) (lf 107761669537806) (lf 466993) (lf 466993)) (lf 1777873) (lf 3195211)) (node (node (lf 999903581619609742) (lf 1144027563506499662) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 129207314784459) (lf 107756703137814) (lf 129207314784459) (lf 129207314784459)) (lf 130307833036972) (lf 3408255)) (node (node (lf 130303739076749) (lf 141304022384666) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 127554355527716) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445145505848) (lf 9371864807339775852568)) (node (node (lf 3825655849) (lf 1157560360539963508) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 135255768875116) (lf 52232909905947) (lf 52232909905947)) (lf 3375377) (lf 7895963155152276619294))) (node (node (node (lf 46732801187861) (lf 9371900848231422787630) (lf 46732801187861) (lf 46732801187861)) (node (lf 9445588753034933305504) (lf 108856348983316) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 15503777959) (lf 3391829)) (node (node (lf 11544101029) (lf 141296639623180) (lf 11544101029) (lf 11544101029)) (node (lf 114912724082829) (lf 13288128534) (lf 114912724082829) (lf 114912724082829)) (lf 2056435) (lf 7822131135164449013776)) (node (node (lf 104465417232526) (lf 891820489163980868) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135043605) (lf 909834882371895364) (lf 64327135043605) (lf 64327135043605)) (lf 13946297033705294348346) (lf 7526983236581629083676)) (node (node (lf 1531963) (lf 909804095509020684) (lf 1531963) (lf 1531963)) (lf 6241869853) (lf 3277083) (lf 7527109338470707314718)))) (node (node (node (node (lf 109962438312080) (lf 9372026940224896368670) (lf 109962438312080) (lf 109962438312080)) (node (lf 12685058221) (lf 9002893890470824935436) (lf 12685058221) (lf 12685058221)) (lf 14967070935) (lf 3309867)) (node (node (lf 15944730714125) (lf 8043744286519220420662) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663258823) (lf 1098986069003108372) (lf 126457663258823) (lf 126457663258823)) (lf 1080992019110232232) (lf 3441009)) (node (node (lf 97318121824421) (lf 17247158292) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322848423588720590862) (lf 1126007667169984538) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1684415537923154006) (lf 8043483061248158040088)) (node (node (lf 1499317) (lf 1157552661139882058) (lf 1499317) (lf 1499317)) (node (lf 135804250415303) (lf 9002920943954426413126) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711704186634616894) (lf 6863008536317934354460))) (node (node (node (lf 112161730035853) (lf 9372026945722454507560) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819325087) (lf 882783596853755918) (lf 12819325087) (lf 12819325087)) (lf 1056857) (lf 3506497)) (node (node (lf 52228882915351) (lf 9371864833728054919240) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035269) (lf 129749620506644) (lf 128107132035269) (lf 128107132035269)) (lf 68727060930605) (lf 3187075)) (node (node (lf 1417261) (lf 141302814277654) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 16375513114) (lf 7583965261) (lf 7583965261)) (lf 9372063017957968363702) (lf 7822203197156533583896)) (node (node (lf 1499191) (lf 1157562558757945448) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 9224434997425697816650) (lf 14564384969) (lf 14564384969)) (lf 2105585) (lf 927827293467426844))) (node (node (node (lf 10035389090458612408334) (lf 1144008871808827436) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564861) (lf 1745010708) (lf 1564861) (lf 1564861)) (lf 1712289) (lf 3342667)) (node (node (lf 270365) (lf 9372026971011221946454) (lf 270365) (lf 270365)) (node (lf 128657491869899) (lf 135247849275414) (lf 128657491869899) (lf 128657491869899)) (lf 62129722695729) (lf 5829855753602429288464)) (node (node (lf 1062952877965025420) (lf 141298250694692) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1522266157846528083) (lf 107763280150566) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775456441) (lf 9371900836136794882072)) (node (node (lf 3825541145) (lf 76967558938636) (lf 3825541145) (lf 3825541145)) (lf 50033349713947) (lf 3490065) (lf 6862972508620426952734))) (node (node (node (lf 47832447049751) (lf 9371909855430677545006) (lf 47832447049751) (lf 47832447049751)) (node (lf 5704884293) (lf 213012) (lf 5704884293) (lf 5704884293)) (lf 66528037642281) (lf 3440993)) (node (node (lf 30239724216359) (lf 1157532865769537548) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629963) (lf 13556596758) (lf 130306960629963) (lf 130306960629963)) (lf 66528305913909) (lf 7822203192758487072784)) (node (node (lf 3288719377) (lf 1062957275004371012) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716100) (lf 9224281871739832057924) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1144052310303654106) (lf 8855148809891132719132)) (node (node (lf 16845873339) (lf 76971317084172) (lf 16845873339) (lf 16845873339)) (lf 6241755165) (lf 3473693) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 303125) (lf 8043681222930297585694) (lf 303125) (lf 303125)) (node (lf 4094124077) (lf 7231862344203410636812) (lf 4094124077) (lf 4094124077)) (lf 14832804045) (lf 3178789)) (node (node (lf 84628054252200188107210772) (lf 8043618184630142189620) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14228717765) (lf 909817289648668692) (lf 14228717765) (lf 14228717765)) (lf 1621361843598065704) (lf 3162467)) (node (node (lf 127005338443943) (lf 1157559254048997388) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629957) (lf 16509747222) (lf 130306960629957) (lf 130306960629957)) (lf 136905641074869) (lf 9371864802941729341456)) (node (node (lf 7583703081) (lf 1157559257807093828) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716100) (lf 127556503011396) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9372076526007534436538) (lf 8043537106642709839900))) (node (node (node (lf 3020136461) (lf 819747499480105000) (lf 3020136461) (lf 3020136461)) (node (lf 4228341815) (lf 909804096046317580) (lf 4228341815) (lf 4228341815)) (lf 17114587351) (lf 3522863)) (node (node (lf 85837127663781805736280084) (lf 8043681238323460374586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 1062958370958917652) (lf 57729259987013) (lf 57729259987013)) (lf 7315742795) (lf 3178869)) (node (node (lf 12416524455) (lf 17247649812) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 1107994367903711258) (lf 113813078204559) (lf 113813078204559)) (lf 136905775538359) (lf 7600770210677578252312)) (node (node (lf 1482805) (lf 671777) (lf 1482805) (lf 1482805)) (node (lf 135254427492550) (lf 129755660517446) (lf 135254427492550) (lf 135254427492550)) (lf 1153061709118619838) (lf 7379535384781250838556))) (node (node (node (lf 43433863553039) (lf 837764097012875308) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226783) (lf 882783596853772302) (lf 12819226783) (lf 12819226783)) (lf 1827025) (lf 3227975)) (node (node (lf 52228882882575) (lf 9372026965513663807564) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663051) (lf 15838576660) (lf 1663051) (lf 1663051)) (lf 13429788191944845393964) (lf 3416479)) (node (node (lf 7315234829) (lf 141298250317850) (lf 7315234829) (lf 7315234829)) (node (lf 14027448525) (lf 882795692421578788) (lf 14027448525) (lf 14027448525)) (lf 2039929) (lf 7600878297068635340824)) (node (node (lf 93696104730989123407757334) (lf 1126029660020228204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1126027458379579474) (lf 14564368537) (lf 14564368537)) (lf 3416479) (lf 981870488995971100))) (node (node (node (lf 7674638256168252850316) (lf 7896107279136445759534) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548449) (lf 111055640641556) (lf 1548449) (lf 1548449)) (lf 1990891) (lf 3162451)) (node (node (lf 1319065) (lf 9372063014101892137072) (lf 1319065) (lf 1319065)) (node (lf 59929625469003) (lf 882796790993436694) (lf 59929625469003) (lf 59929625469003)) (lf 1153054011328954544) (lf 5829873768000938803216)) (node (node (lf 3154436111) (lf 1157560355171254308) (lf 3154436111) (lf 3154436111)) (node (lf 48933972369477) (lf 11140743206) (lf 48933972369477) (lf 48933972369477)) (lf 2056315) (lf 1143997876692549656)) (node (node (lf 16711622839) (lf 76971317035020) (lf 16711622839) (lf 16711622839)) (lf 1126021967399051466) (lf 3375385) (lf 6862999530218191224862)))) (node (node (node (node (lf 13490135185) (lf 7896161313535881281566) (lf 13490135185) (lf 13490135185)) (node (lf 8389107765) (lf 91268860657676) (lf 8389107765) (lf 8389107765)) (lf 6376087639) (lf 3424553)) (node (node (lf 32437673631771) (lf 8043618185729653817398) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757857351) (lf 1107976775717404692) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136904835915945) (lf 3309923)) (node (node (lf 126455515512999) (lf 1157515273717448718) (lf 126455515512999) (lf 126455515512999)) (node (lf 8117504253868195217548) (lf 882796790993436698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 134706416484532) (lf 1143993478646038544)) (node (node (lf 16174686383) (lf 13288874054) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907539) (lf 135253084520516) (lf 65427317907539) (lf 65427317907539)) (lf 114852675792889672658419772) (lf 9371720694350722990108))) (node (node (node (lf 95118293082253) (lf 9371864816135868874792) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228309023) (lf 1062926485121810444) (lf 4228309023) (lf 4228309023)) (lf 17114587295) (lf 3359035)) (node (node (lf 120957017759884) (lf 8043735281518988918842) (lf 120957017759884) (lf 120957017759884)) (node (lf 12101532535098593321028) (lf 1126008766681628692) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 876619) (lf 3277175)) (node (node (lf 12416524453) (lf 1318932) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 127550328815642) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775440087) (lf 8855148807692109463576)) (node (node (lf 93091568025198314593222676) (lf 141303619682386) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401625) (lf 1044946171204354122) (lf 5973401625) (lf 5973401625)) (lf 2105473) (lf 9150422815860589019164))) (node (node (node (lf 95668115996815) (lf 918828890305691692) (lf 95668115996815) (lf 95668115996815)) (node (lf 516153) (lf 9529671694) (lf 516153) (lf 516153)) (lf 1810641) (lf 3490121)) (node (node (lf 104464343359630) (lf 8855401038958056620110) (lf 104464343359630) (lf 104464343359630)) (node (lf 1486246157188956235) (lf 16509747220) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 132507057627309) (lf 3539325)) (node (node (lf 130304007577741) (lf 270362) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 111061680865316) (lf 16174948557) (lf 16174948557)) (lf 66528306077785) (lf 819738703387082776)) (node (node (lf 16577388711) (lf 17248993398) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 16509747282) (lf 1794139) (lf 1794139)) (lf 3547567) (lf 6715371534432717832222))) (node (node (node (lf 46732801155093) (lf 927837189072076846) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450145) (lf 135247849242644) (lf 1450145) (lf 1450145)) (lf 15638257831) (lf 3293523)) (node (node (lf 1315079681447624741) (lf 2105377) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114897932) (lf 13153894422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007283) (lf 8043483056850111528976)) (node (node (lf 855780697969049742) (lf 1157532867514368038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158293) (lf 891820483862380612) (lf 64327135158293) (lf 64327135158293)) (lf 68727731871803) (lf 6715326497336932417564)) (node (node (lf 12416524441) (lf 76967558955020) (lf 12416524441) (lf 12416524441)) (lf 137453719216330) (lf 3490073) (lf 8043600158137004769310)))) (node (node (node (node (lf 13423018128) (lf 9150566932148176764958) (lf 13423018128) (lf 13423018128)) (node (lf 12685107381) (lf 882782498282045452) (lf 12685107381) (lf 12685107381)) (lf 6376054863) (lf 3162411)) (node (node (lf 1270064576834273307) (lf 9371873831031705026614) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 118211393167559) (lf 1044942872669356052) (lf 118211393167559) (lf 118211393167559)) (lf 136904835670185) (lf 3244397)) (node (node (lf 57727112241189) (lf 17248141326) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 107757643005978) (lf 44535523139655) (lf 44535523139655)) (lf 69827109511223) (lf 6862891440528599253016)) (node (node (lf 11879653521) (lf 111061479604298) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 909835981883523142) (lf 65426781003799) (lf 65426781003799)) (lf 2089087) (lf 9371729701549977747484))) (node (node (node (lf 94568470151309) (lf 9371900844932887904296) (lf 94568470151309) (lf 94568470151309)) (node (lf 8523341855) (lf 129751768203276) (lf 8523341855) (lf 8523341855)) (lf 761945) (lf 3408193)) (node (node (lf 1302559) (lf 981886981670387770) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1098989367538040852) (lf 13490512069) (lf 13490512069)) (lf 137454793089226) (lf 3473785)) (node (node (lf 163834346455084) (lf 137449758998548) (lf 163834346455084) (lf 163834346455084)) (node (lf 5436465229) (lf 135247849734170) (lf 5436465229) (lf 5436465229)) (lf 140204310323415) (lf 756688308603781144)) (node (node (lf 16443220149) (lf 1157559260223012968) (lf 16443220149) (lf 16443220149)) (node (lf 5973286937) (lf 1126010965704982602) (lf 5973286937) (lf 5973286937)) (lf 1056881) (lf 8043699236229295472668))) (node (node (node (lf 113261375897743) (lf 9371927868729675431980) (lf 113261375897743) (lf 113261375897743)) (node (lf 1056825) (lf 9076680867865308987406) (lf 1056825) (lf 1056825)) (lf 2105561) (lf 3244363)) (node (node (lf 999903581619609742) (lf 9150548947436481200212) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119860593524939) (lf 108856348983318) (lf 119860593524939) (lf 119860593524939)) (lf 131957301805228) (lf 3441023)) (node (node (lf 130304812884109) (lf 1157516374705487908) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948497) (lf 129753378816036) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072) (lf 927825094444171288)) (node (node (lf 3825655833) (lf 78074720927756) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 137454792163436) (lf 52232909840411) (lf 52232909840411)) (lf 3408145) (lf 8043537107742221467678))) (node (node (node (lf 30238650343447) (lf 8855401021365870575662) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 111055640674324) (lf 1613893) (lf 1613893)) (lf 1108013067185733798) (lf 3318163)) (node (node (lf 12080971941) (lf 738678858970333196) (lf 12080971941) (lf 12080971941)) (node (lf 121509793849541) (lf 111056177938454) (lf 121509793849541) (lf 121509793849541)) (lf 2007157) (lf 8043492064049366286352)) (node (node (lf 855780697969049742) (lf 107762944720964) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400518164) (lf 111063828348996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204578791611) (lf 7600770212876601507868)) (node (node (lf 4228341787) (lf 9395421196) (lf 4228341787) (lf 4228341787)) (lf 8389369941) (lf 3293467) (lf 7600896314765679738910)))) (node (node (node (node (lf 1155085) (lf 1144001175227432990) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 9076680866765797359628) (lf 12685058205) (lf 12685058205)) (lf 14967070927) (lf 3326251)) (node (node (lf 33537051025429) (lf 9371927874227233570870) (lf 33537051025429) (lf 33537051025429)) (node (lf 126458200129735) (lf 1107993268392067092) (lf 126458200129735) (lf 126458200129735)) (lf 1117020816129196200) (lf 3457393)) (node (node (lf 101716168335525) (lf 107762944606228) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 909835981346619418) (lf 114912858300615) (lf 114912858300615)) (lf 1684412239320891446) (lf 9371648634557661675544)) (node (node (lf 16308953269) (lf 13557309514) (lf 16308953269) (lf 16308953269)) (node (lf 135804653068487) (lf 9224281872839343685702) (lf 135804653068487) (lf 135804653068487)) (lf 14093889002893577273406) (lf 7896026204447548293148))) (node (node (node (lf 918828892453732493) (lf 1144006672785571880) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325179) (lf 891790796242714638) (lf 17114325179) (lf 17114325179)) (lf 1056849) (lf 3522881)) (node (node (lf 34636696870927) (lf 9372026963314640552008) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399365) (lf 671764) (lf 14027399365) (lf 14027399365)) (lf 62129722466349) (lf 3219847)) (node (node (lf 7315267629) (lf 1318934) (lf 7315267629) (lf 7315267629)) (node (lf 5436448785) (lf 16509747226) (lf 5436448785) (lf 5436448785)) (lf 9372063017957968232630) (lf 7895990173451506008088)) (node (node (lf 31339772698647) (lf 17248911468) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 134153975529546) (lf 16711885015) (lf 16711885015)) (lf 3219847) (lf 8043735265026314502172))) (node (node (node (lf 10035389090458612408332) (lf 8043591159733843034158) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1564849) (lf 90162369576980) (lf 1564849) (lf 1564849)) (lf 9445732885817342951584) (lf 3457357)) (node (node (lf 270361) (lf 1144031961553010774) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 137447140966422) (lf 1679437) (lf 1679437)) (lf 13577380161132188794928) (lf 6420151563962208682000)) (node (node (lf 8707709976289488437388) (lf 1157552658589745188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 185823237144659) (lf 9076680881059448520742) (lf 185823237144659) (lf 185823237144659)) (lf 136905641238745) (lf 8043744270026546003992)) (node (node (lf 8120639529) (lf 738667307118788620) (lf 8120639529) (lf 8120639529)) (lf 67626072694811) (lf 3522833) (lf 7822203200455068467230))) (node (node (node (lf 1252047977422454807) (lf 9372026949020989390894) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1459212463857270853) (lf 134148203429908) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 62129453998121) (lf 3473761)) (node (node (lf 161631296618535) (lf 1157552656979132428) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849485) (lf 1098989367538040854) (lf 121509793849485) (lf 121509793849485)) (lf 68727329169461) (lf 7895990169053459496976)) (node (node (lf 7583703087) (lf 1157554859760517188) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315076) (lf 1062957271447388228) (lf 120960776315076) (lf 120960776315076)) (lf 1144052310303654074) (lf 9150296715071022415900)) (node (node (lf 16845889723) (lf 1062926485121351692) (lf 16845889723) (lf 16845889723)) (lf 8389369885) (lf 3490077) (lf 8855274911780210950174))))))
set_option maxRecDepth 524288 in
private def p20914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f445085af08b6114422484e3067a0ce41a28893112e1c0c1898c9780c20cca64ac187031220a4008870299270bbc2dc85bd11422294140889309760b0c4d94c8b83120df61a2805e85df0bbc2dc85bb114616f422b845109a20df41d883b511362244140837e93370f844cd4c6383120d142714c29841e16521bec5bd05de134426985b908a209cc1348c2906fa318c3d2437d86fa12e42dc85bb114616f445088a50b5e0ffc10a8595190e1b1412a81df03c2171c41487510d36138c0098341112130a62dc85bb1146229422b845109ee13e46144c87842a0ffc2ab85950d6231be36386c4937b2674442462389f627321bec5b90b7a22842dd88a308f62244177862309a613441be8309050226be2dc88a50b76228c44d84f919150df62dc85bd114216ec451847d105209b4134837d133b03c40dd45f18b9e17c21bec5b90b76228c452888509f626bc22b845106fa261c44d836d1265188e2dc85bd114216ec451847b112211f4414847905de116c22b84d30c460b1427785bb04e209b4234850b08ea227e07881328c4716f417784d10b7222842dd88a308f6224414084ef0a110bbe44f86230b76119c2588c930a1213dc2dc84b908ae11441bf830905de224a44fc5bb08ce12c43118c930a1212cc2dc88a30b7a228422d8451089209c41348159190e135c637889107ce11ec44f89bd133a0f6c4d146238b7216ec45188a5192e188c27b84f9192a226c64d89b50b7222942dd88a30c4613e444d84f7192a325c25985bd1142116c23e847b105232644484c9d926a15244944c9b8966118c2de85bb08b6126c24c8c9981e231bc26b4623993203ac25c85b90b7a228445285af003e055442181830426052431086230b8e172c34d86cb0b2a10e426f4c99980a322a64bc4670b7216ec45188a5110a142c27d8c8b192b12c4233801f097216e42dd88a30b7a228445285af08ae114464980eb02aa210c26b8183042605241848623070e172c44d86cb09f20fdc2ca4c9384da09a413181bb04020692177c5b90b7a228419e88a5003e16ec228827304d214241778c9181621e92177c3fb0b5e115c22882150b2a1b2c2e5865f05de323e13b837e990f16e42dd88a3114a16f422d845104e209a40ac84d309ae118c23384b309320c3c1408509113613e46434c8d920205044b04c8b926600044834c8988a209cc13480b4990f241c2dc827104d225940ac8141108530162778c04990b2fb43354c83827a2f8a640c5b90856117a3c6c4930ac9081e640820b040e1e32640c78904261ec263fc2630892035263ec4410b3a1b4433c421f843e31ee07280b08e47011c022872298f313b42344c778316057263ac3c307010ace1a4841f18da0acc22f82d318e70f0c14448fd91f623f413a4c718892112c13a4c6f8502101c18744e98b7a13a2636c40108060a22635c72700861cea634c63704b52f8e2308be3026d0ace1a482b308bd317662e825a85670acc1974543896e11a229fc53f08ca150a633c5cf0d0931962e486b2881703942058c63806a02ca630c6c70ce91a062e686810881198610983fb0982052417786250d06198262fc25b0b42317631a86d18da61b422f0c6bf0bc1316e363862898b3026433585f38d5a17ca62bc4970ac923de47c88f704e931560c8821d01e205624b5c4b5061925a64b4896b04e9314e2788468819f038c0674c51896211a232bc6570bc1313e2578136989b12bc1668c01980204e2625c47508d1182632b86089857170c33545d1872a30ac14943918d5a17421c6c391071a1102317c6d30c5d16862d885a0989316cc1ff825b015618dc623c6c70bf5311612d869f0d4218ea261c5b30b6e130a621c6c70d35310635686c0987f13cc23446638da6198a34ac6bd0d2916fe0b385bf026d30f660880fe8d131a242304c3b8c16178e34c85e29873114422483ea986f09c41318170985f0f7c61746498cee192261ac1670275187e18a8c028b8b171430f4c33895e0b44600813a986316f42dd849909360a8c08a829101fe192433b860c985f0e4c616c29518570d8c322c6450caf1afc33445c38d5a195a2e0c5b90b82170c27a857c98530e0444d4c2786d6307a2e1c5c30b82308e27a84688b87170c4d64c0f8b7a303a60bc2fb0511170e2e0846508a211241f485c3180a1a364b18007126119b630386168b870f3c4e68c2306c219b42e1868d182e1182612c38906c5308e1b78930984319dc3374c1d983a118260fc46106c230763468c1b8d3219b260cc2b50931305e60b84a9137d305e2de84d1182b0be4609c301130a00144824c1188c2182435f8688981f0be42684c0d822e0402605c68d08c1181e35e860697c32f8432b4c09827a301e5f2813891030b7c5fe451b8a362202602c5bb0372142a601c68b05a1300630e865b8cee196a5ffc2e3059d2ff634582ce8b7f18642df860901fd2fe600589628d172fac32b45c18b72119c25a85c10b02114422483e88cab0a545f886548ca7194c321c6bd0c85186e03080528b8312c40fa84a3137e118434585c10c3604e45fc813d034203e25fdc1c302012fe609c8bf78286258a5fac461052a2fce3448bf18d7e19125f7c46117c604ea5f6c6ad0c352fae2e08be98d1611825f3c3a30a752f962308be38c362f86356868a97bf005c030831097bb18645edc6bf0c11) (ReplayFast.packedGroup 6 0x11ec23e88bd105e0044383803f01c2224c0788889041e02d43dc81db00261d541dc806b011606bc62d85e8912716e42dd88c90b7a231c2e4847b117a11f441780110e0e1734465845104e609a442884bd12020084449403f8b7216ec46485bd118e172423d88bd08fa20bc00887070b9a232c228827304d213ec44480f110a200fc44945c991361722449c0b50f71172645088930b7216ec46488cb0b7a115c22884a10b9213e446188ab85860e1a2e4c8930b7a16ec2dc88c9105e077c25080eb0b91228644985b901d616ec46485bd09ee226c41784a103be17262dc88a10e0e16f42dc88c7068a061c2d7811b0c1e1724451c69d09c122862de85b9118e061c2dd88c90b5e003c08d87550c220ee42e586b70aad226e098889391fe000449446878d0e1182311c46117c20b322e6c5bd04e209a426b85cd0c46224660281588c4717342de84d704e209a444881590b7216ec46488cb09f2230c31185cd0b7a135c46380f1105e134423e8c9b1369224631185cd0b7a135c2dc85bb1192231c44980f1105e134423e8463093626da311c5b90b76232446588891122188a449c90700062592448c5bd0b76142c23384d08b9b007c2de84d702aa224425c85b9118e16bc26884b1096617343dc802f0e0e03840c48345193122462dd85b91192232c136826909ee13ec0dd8888910b17ec36385e88b9b16e446585af08a21124134826301ba0ffc10a85950d9a17342ff80a904020fb445580931189210e2e5869e905309b413487a589ee06ea3a8c26d04d206ea381c27104d2056a01fc09b027a12f4010803f12011a6e2de85bb136e259409884a086fb155c15786b70d42193201ac5bd0b7616e42d7845708a2229445088a3135e22441a083b508f6226c34d80351086060c25e84e30d3a172432580c981920aba177c0eb037500d62dc869b0b7a22842dd88a3135e224423d82ef114a09b41348c8909f6221401a8893097626cc0dd85bd0b7603c425040c984ee0e1a01ac5b90b76228c649875103c2037c4d78891076a16f44508341105200d401987a50e0606241be85d90bb617242e585eb0c7619fc0648088905316e42dd88a3114a322427d888519261d440f085bd114226bc448847b076a0d04177845b08a209c4134831302be09dc07580f1055e20a43288187023632462e78614991316e42dd88a319261d440f0869b0b7a22844d7889108f60ed41a082ef114a16bc22d84511382155c25d86b71126172c32682af191209dc18949bd826203d234dc5b90b7a22842dd88a3135e224423d8341114a16bc228827304d213dc4de8843030612f410984e30d36171c362859507fe32424dec9bd0b7616f44d7849908ca142c25082ef04e209a464fc0f102b5322600f85b90b7a22842dd88a3135e224423d83b5068216bc0f085570d66172464480df0bb21e9401787030312017a644c01f0b7216f445085bb114626bc448847b076a22942d78c87191212ec38180331125324e22b827304da02324dec5b90b7a228445282ef0b76228c4d7889108f626cc25d8893097a210c27b83b508ae09cc13689bd003e00cc01a87030f4a328c64449bd8b7216f445085bb114626bc448847b114a0bbc4d984bd108609c4134815c913726bc14385b9114a16ec451889b09f216f445089af112211ec177845b08a209b41348c9f11260c4c00f8ca51942270425e8843006600d438187a51926077c0ed89bd10513296228845b05de16e445285bd114226bc4488c9f11260c4c00f85bb114611ec22b827304da26cc25e8843006600d438187a51926328e0f0808d0ea132862de85bb0a12119424c4c9f897609e44bf4c9585020e1a644c5b9114a08541ff85bd11420d140c480e10b76228c2d782731911324e2dc88a5042a0ffc2de88a1068a062407085bb114616bc13984f9076232262ab86b10d66171c2e485fb0bb219f4054805b088203040208c7f0fe126be2dc85bd114216ec4518c9308fa20a445285af192a004c00887510e06037c1a289af112612ec644801f1933017c2ee85cd0d46137a644c5b90b7a228445284bb05de24040118c88935f16e42de88a10b76228c649847d1052004438180130ea2328464a82ef08b6114464c83130502327c4d788430042322664487a4935f16e42de88a10b76228c23e882905de09c4134815f135e03c42884c9f8b7222942dd88a3113613e417785bd114209c41348901120e12f4288884301e2057a64cc5b90b7a22841a285bb11460ee406f845104e609a400f805f0bb2176c2e485cb0bd618ec33f8089192203262dc88a50b5e1124139826307fe0854220825b0192034c3f84c9388ae114464f8c9919260dfa64fc5b90b7632844514c998b7216ec451889b0762229427c85af0aae1adc2e586110d6617242ec85bd1142326425d8893097a210c177845b08a209c41348c9506fa0c4c0af82c301d626dc08d851101e220a21bec01f00661c0c070837c99330bbc2dc85bb114616f445088a50b5e26cc15d82c3192a326434e85c90d66328464f889b09f20ec42ab4c9f8b7216ec45182ef194226cc15d82c30b7a228464a8c990d3a1724307897f193e0ee43a880131052002c08d4ca183be078441480130ea1327e17789b305760b0c2dc85bd1142325464c869d0b921acc2dd88a30b5e115c228855709ee0e1a64cc2ef0b72)) (q (ReplayFast.packedGroup 6 0xee406e86b30d721ad434185d90bde017c045802300da232c14088da871b16e42dd88eb0aa21d9c1dc82b701ba13dc01685af08ae112449489a30aae01b435986b911b61ad434182810cfa17bc4658089067a0ff41c687838746237a2a8c2b701ba13dc2dc85bb11d600b42d7800f00261c3c41f8189068a11f44d189890da626e42a884eb0d66142435a82810bb2232c011805e8da716e422b84490a260e4c362c3a111bd0df61a0847b076a0df233ac92912f60db44d144c189822292302c46b08d117ee1ff87070bf61652053c5bd014e00fa2ffc12101e9172615b8284898316e426085c911bd17ee36685cf8d0617fa2e4c07b128502ce13482630166171e2e0820084f309e43e487b3012a1e0a13cc279100a024445c40b3816611442dc844909de30e42bf84b507d102ce228826904e602cc2dc85c7180a17242e788b90f66024444988048b9f09a4602845104e602cc2dc85cf0f92224c13c45cf84d209c40ac85b904da098c04987cd0f1e15bc485814112d11726134827102b216e447a8955128e050442e88570ade21222e3c5b909da160229ac281062514462e786048903311427142798126023c40d421383f204e20cdc2b7050d00b62de85b908a209cc13485c9005a02d43e540a789ae084c480402d8b7216f4649876511d20ffc10a802d0b76239c1dc81e100d2029a016c02d0b7a16e422b8451089209cc136826301a6207404780911176238c1f6857b0ce900b601685bd0b721124139826301a6207413c88e30122324c3b28077006a1204035888b0a22255425a819b0b0514462dc85bd11d215bc0cd88ba890316e42dd85bd11ce07841dc88e9042a0ffc053c0dd014e17ec2e385e9011509e62dc85bd08ae09cc13685110b7216f41318449005a09cc069881d08ae114403c807711ba00d413c83eb074a12d429a857e84f3120413c467584f21446046876484f316e42de8263089200b413980d3103a115c03c807711ba00d41d2853904f112061348263096a080213cc53508d100b62dc85bd11d208541ff85bb11ce16bc13682690da6171c362802d04f212e42e685950f4a222a13cc02d0b9216f42dc827104da09a4131815f10b209e4240814311ed120613c85b90b7a17241348271005a057c44242798b7216f401686d30b8e1b14474821507fe16ec47385af0b9a1654414888a805b1b4c2e386c50b7216f4474821507fe16ec47385af08ae114401684b90b2a13dc455402d84f21b4c2e386750b7216f447483ff0b9216ec473845b08a209c4134802d062609dc14088d909f20ec41bb806d0eca004c0ae80f4805b00fc2e4827104d200b42408900805b17242de85b904e209a401688c48903057410942798da6171c36285b90b7a23a410a83ff0b9216ec47385af08b6114445f88c311b213e42ca84b9050e0c4c01f82790426261c28880f1090123160ae8858890316f42dc85bb11ce1204250893c9187301445ec45708a20e02442c14710b11b4e2dc85bd01ba16ec47385e919261d941dc81e1011117262dc85bd11d216ec473801f19261d9406f83b903c2172444586d311122212428c0df07fe01ac38346d38b7a16e464987651126207403c88dd0da6115c224889b074917262dc85bd0da6324c3b2889b033a21442e48034915713e41c088d891433274499489b8b7616e423981cf09e614f2308c6a10c2118de06f86368b9316e42dd85bd11ce115c2248943074a17222f5c6b50bd5224e224827304c6034a442c7cb07fe01ac3838885010d18e631c825a91131144139826901611b4e2dc85bd19261d944a088e90b76239c228827304d2214444584fb0da624cc03580b10f951b4e64989410b7216f43b288510b76142c2de85b908ae1124136826309d6074c1d286d290a316f42dc844904e6098c0ce803501a601dc40e482f808e245a416c0df0116017c405c5eb0d6a1762369c8dd00f600d2315c6d30c551ee634185ee8eab264415389b48e0f085405545cd89f630a2240c5bd0b72173423d84808b9b16f42dc85cd117d1c0e2de85bb0932118c26946b188821aae2f586b50cf9172e2e585da8c6f022c44280aa8c531afc3554621837a1482146c98d134a0e4c4e242138b7a16e4109828d11d11206240883c8b9b11f441645c98a322372260c5bb0b7223ac28c88de851b12fc42e42138b7a16e425d84c110b100fe01f85cd0b7216f446388cb042612f438188508427173401f8961000e24aa0edc2c3050906be2de85bb08de04a424d41ad8b9e177a01fcc05007d060e14680c597e6118201fc0c50b7616e446485bd118e00fc417847d136903162dc85bb1192232c4e684f9118616f42dd803f0942115c22888aa807f00fc00f80eb0b7216ec46488cb0b7a231c2d780c5117a0ed41a0847b03062144078888909f6083c0ed8557035a1ac20c1c183097a084c0a484e318861882062c03f003e03ac2dc88cb0b7a231c008870701c206241a2805f0bae171c31080c5111203c442884bd04260522062c5b900261d5400887070b76232446584fb0b7211441398269018a01ac05887b8835b171c31481ac818b16ec2dc88c90772076c465820f0b7a231c1a2818901c200fc00f80eb0b5e11241398263035e18a42e385d70bd218dc02d808704b6010406280d7101500fe07585bb0b72232446585bd118e114413982690b92) (q (ReplayFast.packedGroup 6 0xc41c3876700de236a05ac0590b7216ec475802d118211ec05a8119801a26dc4af85b904da09a427e40b58b76003c2de80b480eb077c08d405981d6003c00685b90b7623ac016845708a201643878075118211ec34d80a7023102d62368498814f0e041434075801a16e42dd88eb005a0adc15d8011023220fc23e89b680b3003c00685b90b7623ac016827308ae114413480a7016a1f3402c82b705760e1c08c88db136e24cc483807508fa0084446883f01e2217202cc27300b2115c136808d002d029e016834503120384007828b0b7216ec475801f00be177c2ed86410d421a1432885ed014e230423d83b50559029e007800d0b7216ec475802d0b5e09cc22b84510892098c15b82bb070e236c1d880c7023224644db898708fa0dc441f844100261d9c0f080a7011104662dc800d08ae11441c388db018e0dbc1be8978818f24cc490836b124d00be17d8038801f16e42dd88eb005a09cc22b844904c6003c23d847d118220fc0c3801300221d9c38780df03c20ee41a2802f00be176c35085ed0112035c40f80790f0500be2dc802d0b7623ac007847b118211f441f80110e1e00bc0908372805f007c01685b90b7623ac007847b118211f441f80130ece11e4138826d026600bc018c00d0b7216ec475889b114100be00685b904e611441368269016a06ec3e6806b1119003e2dc85bb11d6031c1cc80c7030e0ea4161833d0b72003c38780310d4a190430a869f0d421adc2dd88eb0b5e00bc41f801302621d9c1dc83410aad00c601685af09c100be08c80fb06e5003e06383a90586061c00685b90b7623ac139845b04e2019c008800f003e20fc3b381df01be0ee4018863711b6193442e802f0f9a01b421d808b041a17bc44686830ea2184c075811a8c9b16e4465800d005a16f409e84bf09ae27044bf837d125518de006845708a20e1a018c5b90b7623ac1dc801f001a115c2288033006221743e682110d3a10ee03683f90c6d0cf600685b90b7623ac016827308b6115c2288271087610e41a2833d0e1e232c0338011001e00cc018801f107e1d9c42e87cd03be084431b806d0d390ea60638187005a16e42d7827308b6115c2248271058a0ea4270834506720cf438788d51196019c17d832e8753031c00689b7030e16e42dd88eb04da09a434f86a50d42190430a83a90ece004c41f81df023603ac27ec929037606ac44643a98bda1adc47689890b7216ec47585af08ae11240f083b90aaa0224289839b0d89061e01685b9030e062441f80110e1d0df600685b908ae114413b83750d390dce22d844904e2098c33a4341801a16e42dd88eb08ae1144136826903760e1c44684fd11b5031e2dc88c1001a09cc224826301ae207c6498767068226dc48980c712790d062dc8c930ece23042de85bb094204c41b985b90b7623ac0f0800d005a16bc22b845104da09a40dd888d06820df4499827700de1a721b9c5b919261d9c224826304e6035c40f88c1001a1a6c49c80c7121d0d062dc844904c609cc06b881f0356247448680c7818e036c2dc85bb11d60ed4016847b068200342d7845708a211240f0807911be0ea428985550d661adc35c86b50d421a0c33e864d0bde1104157808b06e609dc34ec38711b519d619981770b72235441788828bbb1a8c260c6830bb902ce0c4834500b5029e06b80c7103d0036059847909ee16e42dd88eb0b7a16bc139845708a21124136826904c606bc00682bb0da602d43e680a70ece07841dc85570d661ad42ec869d0cea004424d846b0752074c260467581ba11e401685b90b5e09c4134870f002a06241a28c63026219d402f40a78b7209a422882730da602d43e680dd0166003416184790b7623ac138800f00261c3c41f81df014e0084448885c814f00b41a281890b5e116c228827104d2017c2ee86830c261a8c08d8c6301d612e40af8313014d1b4e059800d08f216e401685af003e1b4c3b3800f0e1e03840c4834500be177434186a309c11b4e00f80b308f213dc2dc85bb11d600b42d780df03c20ee42ab86b30d6a17643698c8b0e1d1b4e2dc85bb11d60ee40f080df09ee02cc23c85af0aae1ae434185ef0112003415d85bd04e6115c224826300c2004406b849b103e11ac03c86c4801b02cc0d7847909ee16e42dd88eb005a16bc138826311820d041da800d19261d9c00b81e100c2155c0bb86b311061ad40bf88a2801b09a405985bd0b76128409885b904e6114413880b50f9a1b4c3b3800d0e1e05642dc885d0e060084480814311f11b4e05985bb194216e446084f711d600b42d7845708a20784647837c8ceb008425c815f10b90e36275853a816709a4228827301620e342dc87cd0b7623ac016845708a21b4c0f083b90cea11ec23e88c1107e0044059870f003e06241a2882d00da0dfc46d4675871a19d2369c5b90aa309cc22b826d0aa119d62dc845708a20dfc33a88da871b16e427b85bb11d600b42d7827308ae09b413b838d11820df40f08551811a1d9a1c6c5b90f9a16e42dd88eb071a0e660ef81e1107e004c3b3438d856e13dc2dc85bb11d600b42d78457089215443b383b9071a11f441f80110e1e06241a2878f0aa6144c1d088df0732232c14088db00da249c3698922873303741fe802300be177c2ed86410d421a142f68441073202223c7c02d068a06242dc85bb11d6) (ReplayFast.packedGroup 6 0x120a363cc2106bd1afe60e86a6851f0a3c35ec2cd05461ad616f82848d5b0adc00b4653859a194c13f46a787ba0d8a350c8430cf91a6629083630b2e0f3c2c340a781be029a2fdc0dd0bf51a5e2d98c868d270374624443b876610ea341c72318d50d061d98340818f16cc06345cd8b6a173233bc0dd0e0d193e2dd878c8c8316ec62b45578b6a155a2aac5b50aa902a606e80a88b3b16c42ce459f8b62167a2ccc5b10b31166e2d8859a8aa716d42a9458f8b66163a02fc0e100bd016e070805a89c716dc271408b81be022a043c0df010d021606f80848113037c04445918b6616422cac5b30b2916362d9858c8b2716cc2c944df8b6e137a313c6410c4d18ce341864e8c071a0c30145f98c6617e22fbc6770bed179633b85e48cbf1a8432f464b8d6a192a316c6b50c5918c636386308beb1a642fa468f8d5a1a5a342c6bf0d2519fe35e86a688c31a3c23044418d0a110233ec67f088119ee33e84408cf319ec220463d8cf2110212dc63d04b518ee31d825a80bb038402e40cb81b6032a19ec5b90679003e073800e8d8b086463b40b381c202ca360c5b718c5019e0748066815f039405740ad81ca02b2069c0e301a5139e2de84e689cb16f427246b7895e0b3a046c0e701191abe2598c0e8acb16ec2b245ad8b7216b22b1c5bb0ac515862dd856081a3038c06840d581c603522d5c5b90b5516a62dc85a88b4f16e42d340b181ce02c234ec405043d102e110840a8c1f1ad4307463f84b61104633863e8ceb050c5f146358c6a096a326c25b0c8218fa2e9c0610075145e030805082f30184027417382e6097c0bc4457872a2fd20bbc0350b7616e422b844902ed0ea625589a08743002c4c24333806a30c214cc6770ba509ce1cd829482ef13cc5f3417587be0d8a084c5490a3d035e34c86ae80b3002c4b7403587520104138826301ae11d4238817700b20e2435c8109006a273a084c0d708e211d4136826303a501661d4804101ae11c422b844902120e941d484750d720104131827102ee11b402c864c821309cc63f40598752010423a826304e205dc35c85bb10f216f443b846d0532016443340d781ae11cc328844908a2118c22d83a90082035c199845708e60e8428b866f05ba16e423281090afe0faa084c3a901ae1124020845708e60e84138826302ea11bc23285bb0d3a042433a469d8346043228bc47308de16f42dd85b9119e234c46889cf136a145c23e8895021220ca328c651139d0d6e08a8c3c81af115c22483a307520d6c35c804104c609c40bb844908b60ccc235827301ae193434e89908b8f09a413185c68c9b16f42dd886b10ee21e43f08045136a1bfc326847b0022219a337c6b713210d6e4e7845708920e841d4804104e2098c0b786b90ca200d40de844908b60ea4020833308ca118c2dd886b10f621e44b98991135a040c18d860d134219dc16e866f079e0d6c1b284f90a12273235cc16712e5194632889908d6f0c6c4d046b38d66266c4a646b387be0f6c4a546ab8b7a00b4470856d11651a7e1e783628d3b26b41ca89408d372fac360469187be146233ac1a11126142c33a845708a20e042dd89b5132226b449889cd0ca20dbc2a488d68ceb115c228838104e609b404684490742264c4d88935128627541b78395101e226403b875a8ca30e4c1cd893a875317041d4464d8b7a16ec33a43a98752193432889d28d170f7c1ca83628ca311cc23a86508ceb21e4411847d10ed1936326847113a609a413182010cea0df429c899112a6250461c89ad07be0e54458467588e216ec2dc845708920e8c29f464d8cea11e41d48477122e118c193864c8ceb19d423589b48ceb0ea44e989b508da19463288991139e0c544a98c2f13591946231864d98720b7228ccc1d06c50ab66088100806b16ec2dc82ad006a145c28a8860806b16e42dd82ad006a146443e46378d221182006c5710ade003230ac2df059d0ea623185bd134212bc30a84d105be1a2c1d4461588a211241f6826904c6080430a837d0b7a26fc1cc8845116612f445b4615895e04f41be8c068bdf224c02b45df895e188a270c4af09c1176e2548c068aa3059c5f1451b84e201041318175058e1144224826904020fb41be851b073222b228dc2c708a211241f68273008231fc1cc87fd0092219227ec1f9180d138616f862287fb24140a389be8783241417489be876b21142b68854875312bc167839992a60f844e9437d92a607e44e9437387c212ac5fe437188c22fcc148434181ba01b40ee808a867b10842d642ad90c6146c43c413597ba04d2106c34d0806117a0c3c5b709c104660c9815c818f08542c940b589e211ac62840b183ca003a055c0e100460ff405540a783c20ee4037c4410d56021a007c3c1011900362dc827308a209a4058800f001a16e422b8451070e236c037806d0aa101be2dc800d08ae003c2288387018e236a02cc47b1369003e00782c3001a115c22880a6801f003c02085b90b7623ac016827308a209a402c88db076201bc23d847d118220fc0088013030e1c3c3b380e1068a01740f085db0d4217b4045806d016302c43e6406f925216e402c88db001a26dc1b789a280b3003445e40318b7a16ec2368c18801f003c05a82bb016a0164007800d0b7216ec475802d08ae1144138826d04d206ec08c888d08fa20fc09982b70026)))) (q (q (ReplayFast.packedGroup 6 0x29645f485c317da058444982cd062a21542318465109204fe30d8a30823b18c44d58bc5134e05840e08475021e044c08a811d023e04fc1718203170104fe23a8161022606f408781150d1218a43428be90d1e170c2b386b7059a04fc2088315053a0a841518389090e1884290854d028a08d4170cc5d0b3d080e343867f0d121a145f48bed135a26ac4d389a905be0b9c1708483097e0a241428bcd02720f0c1bd82a3056208a422f8487090a10342a6854b02fe18fc10181cb18e118c60b084b910661c8c0b3885708c6119445f88c10c622fa45f685c30d6e0b3442483dd117518c63188a4e91830b8c58c846118421a9c1cb8aee917f22ac4498be908c22fb42e18867059a212445dc315117522f65f484610b863084166835f062a22e61c4829a90af059c0b088b910ae0b8c43d8be9062a170c35b83dd149e001445dc61b1401215e58c8be908c2170c61088570d4d22e644988549157293c452c86708c1228e1ee8be908c2170c61087c890ab2fa42e18854914304c415d849c8b07160c32e4179947e05e44f1489b800e2a9244ac007153509162c2857f048a0cf243bc129003521ae0f38560838307045a9878d800e2afa3c1c31b05211af60058695800e2a52148c6bd0521199e61a80950095190e0038aa888ff1a54343438b85760a720e0c1c1001221ac544427f86be19ac33385c30c860b343c1827e85071e341b141c1838221ac5a44205869613920e0c877038221ac1028895028e0a0c1c58b4d141619545288129058611fa141c46f056a223414e83890505225643b81c1040a11bc1c586218d1211845f486290cb62fb4167813702720f3c0b081f5022618841c74877838208144358389072622345a6486b828607041028be917da04dc0b0886188de04a4087470386de0d7a14cc2990c3918be16182868717070410282df10c20e241c98397111a2bd20e0c38b0382165a303c46d05760a7a2cbcb490987002454441fb8386020a0e0c7030716159c0a1868908c22fa4314865b17da1a3c09b8139098605940b181f510d60b3c26383cf07ba082c1c785970c0e14840e081fb0c5e002c4c086348c0f1c0c230865b10d60b3418a838b07120e4c0058b710c0e11b4150486b82861c0c5f48bed026e059c0b084610cb60e2c17482e3143629540308053062a0b441ee8b188e072d141c586b580162d721c5c38b0e05160e2e281368b030ac414e44dd88da0ad414e438f8b06119c2c0438b871e0e2c2308c2109b90e3e1c7838b88c230841c58607058621aa1c5c38b08c2196c303846d056a0a7418a86b50599181e5f48bed0d0e181c3448bdb09ea21dc3d2488d88da2232430c8611045224e16f85c891230adc14f41038386040a301c60304b51a6606b8698911b0ad414f40c5818a19cc445c287110b0d94411487d818a0a4a43dc2e30c450a0e18a828308c11f2e14382850776101c22f42838cb6308416682df0f960a0a336c66d026d21e61b2828690ef045c0a18c0d01de04e40de81a703ea0692424c14705d221e41e782ce903b0a9c149451d8a3e14742d882310da6167a23fc061003110d6102881d10661184610865b0d1218a45f88867164a0e4c147831905920b3c1e783d1086a2cf423f854908c611944244435964a0e4c21a435d837203e2164c2df05920a241b2835c909314742cb857c88ff1f845f4868f17da1a2434284c5109211ec23f8876886b2fa45f6856709da10d423187e110f304e40fa858490ef118461086890d0a121c151886b8f960a1a433cc210cb60f7435b886586c2218e16f886186ca0a22419c4611842196c23a883310ae21763538b1910b3002453e44358fc210d242bc38905420c5416882cd07ba0b8c58c4849827e130c09b8139098a131c0b0822909b6082c0878115090e15242a5854d139618fa419c461184220cc424846108ea196c42ac2cd062a0adc14e443597d21a3c09f8bed0d1218a409b813902c2044c0de84c7041610d2424c2df0f960a22419c47508c2196c1c4839705420c5416883dd15b512fe09e84bf105f045407a44bf85be12fc14282a30909120e16f8289050a0d9415184829053152428148238d8e118232ac31b0caa0b3240fc28505120a8c1b282930c8a0d7a40ec81d0d7e2cea40ec39716091f8609e85fe8f970d941af463187ba2ff2102c2050c6119ce1518292840b08142308c21071e13763538b0c871f0e5c57142058d0e181c5f4868f17da1184610865b0d1218a434285670286130c09c813703ea0584114820507160e3c23184650d3206f4086811501de069c0d2438f822606f4290851f0a92152c005800706be0e3c1b1438b87260e5c57a420588ea044c08781bd022a03bc0058007040a0e2c290851f06be0d8c2a4854b071f0f4c1e883770b3e1b44339438b87120e2c1c7829f05420a8c18a8487090a0b442a684dd09b60f44496863e8c631e945aa44358a42147c2d8822d0a9a07ec31786310c6a1b5421a859e8c43165c31047c98d4e0b441c4831505411ece1ee829d053e0c541c482d118561a9a3d2c00715891e3e1ee86a70f1b30ac35b478385460c5414e475189da1612391c70316d11c3e2a487078d1218a428f470388c2196c6108b1107ba0b3c1b082df05c60d941448b5c8dff08640ae413f89ba04fc26246d38d021b62280c13d01f1120e2a485010976) (ReplayFast.packedGroup 6 0x7e4619426d84e209b4134826305ca0ba447e82e305cb00344bf82e512010e361ee836086e3319433d4319816e058402b4299872e1462025c0b902760a6402543178ff61fac03d8724851b15ac402417785f60b6209bc15b006d00fe2538622805b0a340bb89a1001a116c228802d062226441388269001a057425385bb0b5e24141e088ef0c46051c01f83170632213c1b8884c805b116c224832d134205dc016813686e316242c585490a9e1b4c2cc4137826e264416f83710636245c030888900710dc62538370826f2644253827104c6188c18d89170c3605840b88be917da04dc09e81430bfe258a146c38d139905de4d0802d07ce00340bb828c87cf0034257887d13190e364d0800d07ce263428d853b0b8e003401a85bb0b720e241c6828c8b8f00344d285bb103e0b7c14082830a120f6c27689c88a770f9c28d89a1095e0a1c1b2800d134a05dc230828d0d8d146e00683e712fe002449543e782ee26841f384ef0b7614241b28143094e30144ad896712ba0fb61c9882287cf13bc4d084a7135a2fa42308bed184204e40fa85bb0a120d9400680350b7211a425b85c706c1060e28a8182805b116c1f38449065a00b41518479001a11444c88755137e26844c284a7050a0b7c18883ed023a273a1f6c00d137e129c01a85bb0b7209c413184f10a7614f41c48655122e186c0308171020a0062016c02d13a50f9e4d0854d07ce0a8c1f6862310f60b7c28d45ef8d72245a2e3c3cf071d160e289859c898f32340a1814711f10fb618a803505390f9e25389a0805b0f9c263802d0ad6159c228844904d2098c1f682010d550f9e26385670b7a114422483e70d6623822a6c00d137d131e263800d137e11ec25e85890a9a15ac4e68567001a16ec228844904e209a4602815b07ce214a2a6c00d0b7616e4138826910b6056c60289cc898f268423d85670b76114422483e711ca0f6c4d6447f88fe131a28dc28513090ea633f8686874304140b842cd895e0b32006c00d13a612c41ccc03518450b362c182cc806309a41318200801b15344d084ad08c218dc32d85c5095a00c40b085bd026e04ec09e800d0c2a135a018c03109660e8401a8468806300c41d0803518a2274a018c031130a2fe422d84490a360cc42e38315134200c44c283a90ace18c40aa82cd0cb217d44a9837d0732025c04d8061006d171e22d851b062a00c44c289a10ace16f42288905061e0b9426b813d06fa313228dc5671342171c28d89168b8f194401a85c7103a0a722e3c5c70d7217bc48b45c793420ea441985bd08c218dc32d85c50d6e171c09b4833801a2fba2e3c13d0b8d170663786788063194401889b50ca2268415b85c0905f0f6c1b147e187b61462346cc050d191386008829c874316f423384d1074230544d043a189c216f423384d108b60b1c22483310ca200d4228829d07420adc18743a18b7a119c26981550742258a270c2c70fc20c542de846709c213421d0c651056e0e8240ec10f0022014a3f0c651006a0a742de846709a20adc22d84510c360c3a3c1c5bb0b7a00d4098849a8ca3153432889a08b8f0b7c26b45c18b7a16ec22884490b82171c1cc837d07da22cc45a847b114d19462a68783122e116c224832d0ca2146a3c1c45b0892153419685ee8ca312bc01a85bd0b7212c426884d308d20b7c09e84f1135a19445f2828302720f3c0fa838e8e47048408746af896231e2339c985001224c2318c5bd05be0b9426b815512091886259830105b1153635784b30b7a304c268454b89660b620f3c1e70ac5081623682048a3b0674079450198de31a226ec39706bd081609882bb114203d414e8195040904fe0b3813e897f04f441744358a0204e2173c19102b9080e10e818b04e90476101811d03822fa45f68137027a10d41738b66886b070408e8be917da1f8409b4203823a080c25c872317d22fb409b813d038203d409081c086b704dc09e82e786b603d209fc35b027d080e1ad81c1027f320c07a411d8382058409f81fb04062d9c0b38a59023a0b9a1e8c3c7011904760e08203023a04fc0b081fb16ce2e8425c84610d1219245ed862916060e6c0e182930a3e04041518547022a0a1425080f5069e0aa60ca84e485232fa423085c30c921e0a101c11d04060e4c062846118422172147c13101ed09ce06b860a818b0e4c062420384062fa42e182a88407229459241fb88de080a09fc11d02c20a3c0fd8ba1170221ec18a831b027e29620fdc11d051e05845d08be908c2170c32485e50f0629641398b6705220c5402b8b03016e0e6c0fd42c99462000455f427383822fa42e1811d17421184324878314b2058425c82c716060e6c1398293062a0a8c1438285080e186c090831106a20062155c13d02710a3e1478be908c2170c3248c2105520e4c3538b3b103a2c62154cb25090e2dc2147c1610972159c21a872302ce22ac5f484610d12170c34786491842219c3148b251676253c1c9829305520aac147831505920c6430d86b714020f440a3851d08f61312243c3dd17fd120e3c786a705be19a41428bf10ce50ad61cb81fa823b05840e0811d08da080c31889a9135a2d9c0b38a5905ce137444682b506460cac3e5441186960a72101c123021d04760b08631023a2d9c0b38a5904060b9e5c0887b062a04fe002813e840718c408e8b6702ce)) (q (ReplayFast.packedGroup 6 0x13a43e1838f0306038c229847b0f6a162c2c785930a9213e41fd89c30f7e0c34278828112d616122c5c0e504de117427487c30d7603a43778345077207842d980e30ef603642c58441018202f40598001010d162e1dc844b04c2162c31885a98a2616b21d8c5b301ca03a437780e30ef6060c22580d908ba09bc13089c7076216a413c841b101611e427487c303120b82405c0e301ca1dec20d85b301d21bbc06c85530f8606241a2864d0c7e1aec2c585568aa7117413784e4876316cc07280e90dde036422e8513076211e42aa86bb0c9a125e0c081890f160aa43e143b18a26060c4e385b301ca03a4377845901c6036422e845304de13a44dd87c3031211ec25d864d0f6a0c3435d8553076213dc64a87be838b082c2d980e301ca1dec11580e90dde0dc40c1845904d6036422e826f038a09e424b84e90ac615943e1851309ee06242cd86d50db631bc326859103b20fdc3cd86358a0e1efa24bc0e901ce18d424b80148c6b03a40738016838b112c13085ad041616cc07180e50ef608ac07486ef06e2036422e826f0a2614b43d0807703ae13943e181890c6a18ac0e24183889609842b385ab0305201607480e30de606243ff471781c6039440080910f5d00c607180e500611b4e07180e501ce1c5c04887248ad302cc04e80868a2b1f140478816876b023c1ff881886e3038c07280e70e5a023c38e42978b6a07841dc83710aa9060e07480e301ca117413c87cb0f1e1c140c1818103120ed415488b2830703943d588b707fe085407187fd083608dc073875301d21c142d880d908ba09bc369825b0c9a1b6c35d85a10a26201445984e908f2060c45a8491114e0d0c1db863e830703943d588b707fe15a407187fd0836039c3a980e90e0a16c406c8515077222c4340855706860cec2c488a7030622b414b898a900b036432686a501ce1d4c074870508b209ac1a286410c7e11e41dc856311691b4e07187fd083608dc073875301d21c142d8845904d603640ee81d703c20764415888f116a221c3ed88b3068a20142b187550a2614c445785a111620eb4369480588f2125c0c388a70d460edc34047db88ba09bc24984e88fb301742e5863a8c0701dc0eb860301951f2e07180e50ae215b4134478f81c603942b580318062200a3c1c3930e0504de137826701ca03a409b476f880a11423b5c2a710f90ec61d884f90aa51d560f685070ac91d461bc837b04e11c6e17c82da8b0f13c425885868e2b05d41ef8c588df312c43a846c7828e0ba433f434b8696139a2eec403050e0d342ee46b9837213bc28746b785f60b5a359c36d06c11aae1be841f05b51aa60dc80f68d3703a407180508d1b03a40718687864e0142169c0e901c6039401c82d300a111fe2c4847e8cff1adc2578c008cf717ac31c4673842a1642337c0e901ce045400e4659862a014232ac5770b5507a60f481e3022119460aa80f886ab006c00a83bd06aa09c2320c189068a061a1d5c1e107720224405805c874f0eac22283a68c6307842a9461f87be0d820a9c2fb050905360a9814d0059052e0a581510059185e23a816d009e090c0894615864e0b62208c5bb0822139a0c7c18f098e16ec26245f588e6314a217c39506bd092e0c980f483f7048423781fb01ee17fc088824103c6003206ac24b085e03522bcc4210af216a22f7c3c9078a0a1a2eec41d04e20ef41dd82868a970a74150841d0a95171e2e08590890b121441445bd825e03da2ddc35309cd16e609085af81ea087407b4123824603d22ccc53d0a8a0efc2b2454f885616b22a6c4750225152e1de820c8a77086c63d421983220864016451b81d2039c09080148a0b0e5461644c78696063c27344c588ea0a7225fc46309aa134c1a784e681a310a4068445f83720692228c22118f50ff625a82da873307c432040a987fe31bc623859303f202a21bec2f90a950bae27781b70349080e1e6808c801b003410142b3801a1f2a106c00d041909d600682b284e3003422f402d84ea0036016800d096a0e62134c3e7103100c604887b0801b00344df89d30062162434689cc80630df4006827104d20bac0ad8bf70062211a175c37d13a61294604802d001a0bac16f847f07fa0bec33942eb980a27340068451120a0ff4427813905d6185c4c2867f051203e41b281a70a091146228826918f600f2242cc210d51116e24284bf0989112619382dc806b0dbc60f402d9342153401a82e305be00b42e48984807f106c11b8c7c806b00b42248389006a0a8418a89a1007e1532224c9a1135a1e3c4a943338ef201dc38d432f8ede01e438a430d8f6e202404788a8823b129c08e42d18ed61f6c04987d88597018400b426d872e208a0d7cbe90b86302c60d81af0595098e16881af862a309415040598712187c150402d805a01644da413b83f204ea02cc1af0f0609a4138800d02b600b44d080350b7a16ec22d84510082016428d849904c60b0c18685d304da131c42086f9109605fc1a281870bba017202cc05901f630da131c0350b7a16ec24d8011093106be02c89a108b61124197851b035e03ec138826302de00342de85ef066621b4437898d097a14ea0d7c66f122d016628d81af0b7616f401a849b026216f401a85bb0932255c16180588a770b3425d886c8a3700b44da43e7916e023c3e343c18b121a6c2ba42e587c2) (q (ReplayFast.packedGroup 6 0x39c38883af07721de4177877e818701d404f809501ca038c049844b04c2103c20983d707aa1de40af8278813f03a4071845d04de027c37980c3068a13943ff40c388ba09bc27280750da6030c38b83b901b2038c072809f0ee20fd40c381c504f2104c11741c580ea1b4c0618717077207840c380e301ca027c3b883f501d21bcc06c845d04de071422084e5044d08be22081e101d21bcc113c805041f17c40d6858a838b01d4071809f081e0f5c1ea87fb089609840afc5ad0b5614dc2998997096a11a2061c18701c6027c03a80e5038a057c061840f08261fec1778278830f038c04f85b31005057e071809f01ca1dc403a86d308b209ac1d983af076e1fe43fd87f305de09e40af8805044e061c2b187550a621f9c3f58031041e01ac0ec82310d25061e0af880501c61ffc0e280e90de611e402f84c10d46061a113c0e301d21bcc072877108ba114c00f80230a6a1fd20afc45d04de057a0e2c0e301d21bcc22e826f068a0d0c3ff87f302bf124427440c380ea038c072809f0ee20fd407486f30da6036422e826f0d0219e422086cd0c26311c0d685f101861ffc27487db09221f443f9818503ba16a2061c07501c6039404f877107ea03a437986d303061164135845d08a613640c480c309ee15942b0803108f211ac06384bb097a1fd416881c50ff2057c3f381d910a216a400f85350fe5057e07180e90de60ec4133845d08a609bc0af831301e20a0424e41c581c603943b8826704de01b427f86770fce007c0af80eb01e21f440ee811a8187038c07287710ce6200a04fc09f030602ce1c789d0813f039403a809108ba09bc04f84e50f59027e03a80910896039413085ad0a2602cc38b809f07e61ec204fc0750da60ee40f080e901ca02443758345031216dc04f841501b2099c13782970c7e11f43c28031040e083c64f87988167039404886d30cf61e7403b893e813f03a4072807501221bac36980e304a208dc05f80bb045e09e43ce85530cf61eb438b8345075501d603a845d04de089c07380750ea6071445a83b903c2155407287ab01d21c1407187fd01b206241a280b30142027c051882c8167039c3a980e90e0a038c3fe80a5817e02ec1d540a181860d140c4863f04b6028405284c10f7202cc05c80868187062406140a783120ee40f08215014e030e06180c1017a096c26087b90ad1029e10a83ff068a06241dc81e10c7e110405f80bb035a02cc04e80a6838b155403a80e70ea603943d580e90e0a038c3fe818308b209ac06c8557038a07740eb81d91056223c44387db0cf622cc13c83450836171c2b0839907ce144c45383ff076e00fa2e3c0e70ea603943d580e30ffa036427b8507115e0f9c1fc83b30b8d155603a845d04de16dc113c4e51165071603a85910aae0714073875301ca1eac074870501c61ff40c1845904d60364133826f04b631a431c84c1087a31bc30788a70aaa20ac113856507ce11e424883ff018e046c45980eb068a12f402f8845003e057a2aac0750b22155c0e281830aa9164607187fd01ca08dc11782790cf6223a2abc0e500ea1eac07187fd042a0f9a2aac0e70ea603943d580e90e0a038c3fe845901b2096c6348c6f087a229c1138398887b1ee426083b70b51089e27b83e707fe16420e2c0e90e0a06140c4882b0fb622ca03ac18301d2038c06c80e506e2071404782090dee01d4219843d086e0ecc1d783b7077220444098807102e089c1778279092e14ac326818503121f5c31888148a57116407181dd03b21f5c3f485070731125e22c826b01c61b6c367859d0a26158427b86ba85df112c130852b0b59089e07180e5044e08b43f782298cf609e203ac0e3038a023c07486f704120dc413580d901ca099c11487d7030a077424b82790aa620542db834508f6089c3f7867b102e11f42aa882d00be01ac2ec87e918ca183c2ab807509ee0bba2aac1dd030a038c072826704de007c010809d05a2022c0af85ed01d6184403a447b83ba061412d847b0982155224bc37103ba03a4071808f0dee061410480d908ba09bc2d8822d08f6096c04e84c100be0d143da422981c6071404780e90dee0dc40c180d901ca125c114824f03ae07843f788170fb620541a2867b04f219042898531102610642ce86d9076a1a02320c0e3011e03a437b820908b209ac2b1886b076a206423c84f70b221b2c42186408cf7112c130852d0b5908a60e2808f01c619ec11482270fc61fbc082826f04c205c233dc1c5011e03a407186f708ba09bc33d81890f6b139440a467b838a023c24b80e901c61bdc10483710306116406c864d0c72096c36785eb098216a4403867b102e0e6427b83b50d77164440c467b838a023c071837101d21bdc06c8497041218e42f5825b098216a44038631102a193436781c50412023c0c180e301ca099c13783b51032031c2c884fb097a1fa464f82d08c631174137849509d116a61a1858b8116155604e805e892f038c2db85b5102a1f6c40b41c581ca07143e3447b830a19ec04543b1803e017a0e2c0e301ca1dec11580e90dde0dc422e820b038a1f140f083b9076211ec23c8497071e0ee40f085b308960364130864d0d76155223dc1e107720ec41c785b301ca03a4377844b01b21174137826109d21f0c0c4864d04b61aec26087b908f615562d4855488f71b3c072826f08ba) (ReplayFast.packedGroup 6 0x41436681d30b9a1e6c0cf853908d1028602d80a304d2039407486ef03021e2c03a89510f56062423f84cf0f6e0fec12984b90bd231bc0508592815302e406086b10111029e2f580888147028c072805b0f562544071877b045603a437780a708620284054827903b201742ea81f70da2160a0fbc0a101ca016c3d58269041616cc071877b0456039c38e80750972116413580d90bae1304637825b0b1e078427b856107550766054838f01c603944a880a100b61dec05c89448153039402d844b04c202a43dd854f0b5613c414640a981ca016c13480a701c610c43d5820b0b66028c3bd822b01ce1c7407486ef01b2011430187a10cf60eac0f087d8814f09a405380a18ace112c13080e301ca2544134805b01421eaa053c0e500b61eac10585b30146038c3bd822b01ce1c744a880750972116413580d90b261b0c36686cf0da219340eb81e103b21e841d5879b0cf609e420d859d0d02144c1d986350ac1028e072805b0f56038c3bd822b01ce1c7407486ef12a201d425c80d904de10fc21c833f068a0cec186847f0f76133c13482070146164c367864d03ba07843c383ab09260d2a051c9510896038c07282610ace02862b6808f8b5609e202dc95100b6028c04781f70141023e071895100b6023c2d98818814703a4071895100b6023c37b807508960394130818103120b4423f84cb014616ac2d680a589e21612051c0e901c6254402d808f0dee062423f807501ca060416884cf1012008c1da8269099605f43f18371097209ac133838f013e031c48486cd02aa173c113885108d21fa427781ba8143038c4a8805b011e08241b880d901ca02842198437075e0ecc1dc83b7102620441d5880705de14ac13c864d0f96125a050c0e312a2016c047837100ea12e407280a103ae07843f783ab0cf609e413483b50f96031c36686c30da2028c20c88130a620f9c320847e814703a4071895100b6023c37b80d90d020d142ce847f0a260f9a050c0e901c6254402d808f0dee08241b880d90c7631a412d8843087a028423d895100b6023c07187d7100e01d425c845d04de137c23f849509cd028607480e312a2016c04786f7041201d425c80e5067e0d14186847f099e09a416880210151016e0738753014e0eac1dc85b5014613a4074870501c61ff44a880d900b622cc0c48345014a0282055c4f118a1016e0738753014e0eac1dc80a300b601d422e826f0156052623c84e6815712e434b88b6814f028c02d84e901d21c14073895100ea12e422c826b01b2164405388f10aca11e424088b30c9e0f52053c9510b22028c02d84e901d21c14073875301c61ff403a84b901b2039437c818704f216c423e88b30312028432684370d9e165445b40a380b613a4074870501ce1d4c07187fd12a201d425c80d901ca095c0eb81e103b20a5c1d588870cf609e420d80a30a0e09a445783ff076601b42ca85fb0d9a00840118681108a0c341a284cf1165028e073875303c20eac0ee882b04aa1164135864f1166028c134405b916e02ac1d584f9115e13ec44380e70ea6078405380e90e0a016c4228021030213dc274895100ea12e422c826b04ce114c0dd838701d60a040a488a7087a1892055c4f701d21c1402d88450302028c45985b309d2039c3a9895108b209ac06c85650b22193c248882b114e077421e825a814f13dc074870500b621140c080a31166116413588a9014e0eac2b2864f092219bc41540a781d21c1419f805b108a00840c084f708b209ac133845309f613e444388af03760e1c07582770cc1016e27b80e90e0a1164135826704d2016c0c28189105622cc32783ab09f62674443405b84d20ffc074870501c61ff403a84b90896117405188b3099e22a419f8023014e172c32f805b05da010402284fe814f03a4382807504d2028c45984cf115213a4073875308b2114c2fe80ab00da0e0445740a387fe16cc27480e90e0a039c3a980e30ffa254403a84b908b209ac06c80e5014e0d141d585650b2211e436086a30d4a210c260864d0146075c4158297073219ec4538279076e106c33e44ff858e0cc445644e9842a22da26cc595067e1702240c189068a120225ec3450d421b021ebc951097601d437c84f70972038c072818704f2038c0728771046e105407486eb08b209ac07380310f1e0fcc2c686c30d961b44421859d0a26158c23c86c107ae1eb225dc0750df213dc4a884b908b209ac07480e301ca039c04980950dce061c13c8571082608b43c0820b0b1e1b0c36586d110861674289856308f21b041eb877c88ff038c07287c3011e205223ec3b107cd028e0ee805f014619321f3c45904d6158c07480e707af124c1eac49100390ec622e826f0ab2139a1d5c951075622d2134c95101c6039413443ab81c6039428a429792a2038c072888f0fd602443ce428d80ea09462588584845f11cc234422788ba09bc13084e708de05c20e2c4b306020b6a0c3c44b04c216aa0c1c0e501d200bc22c845d01ce1a34165801502620b120afc0e901ca00da061c3db17f902ce252847e813f027c2b7856d1035027e14687fc80eb25440c180b301ca01d404f809501c6024c229878104160fcc06180e90dce154c3be8345031216dc0c1844b01b2117413085ad0b56057c27885850cf219f425a8c6f0b96164c25d877507620c420afc0e501c6))))) (q (q (q (ReplayFast.packedGroup 6 0x394130807512a2008413c85ab0b5a12c40524021810a254402d80210126038c07380e5012a1c440f083b901d21b9c2da8075097203642b88413045a1e041f9820b0b261b3436786810c9a0cfc1a281810eea1df426782d08043016c4a880250122038c072807500421be40c3827908260fd427b80850da607841dc85b509721174137805f0062052434b405f81c603a437980d90ffe201405f405d80da022c1bb8c610bd1009607180e512a201d401086f9030e09e402d8771082a03a437584f7010a1b4c0f083b90b6a12e406c802500be1eb402e825303021e2426787a909b200c202ec0e501b21b4c07486eb01c61dc420a805f0f5a08dc02e878f0141017e0c4834500b900964a880a900b50086042895100b61b4c0f083b90b6a03a406c80e50042105404886eb004a1eb40c4834501520172012c0e500b625440108091082a021436983b90b6a01d422580e301b2098405480a30f0a027c2208681035a1b3402f8789004a1ea4053808f0061017e05480e5097209ac13380310b9a26743cc402581d203943758181004a017a053c0a90972039426782070b2600c204fc05b12a2008404880e501461e1407486eb06861e9c24a809e814701d44a8805b01ca021436981e1077216d422580e304c200c4051808f8ace15ac04740a38122039407486eb01b21b4c20a80a901460cfc3d48031099e081c0c284b90142164c05d80a70d9102a61f980308147061402ec0a9088206b402e40a181d2039437584b901b210e419f87a9099e081c018864d0d9e164a010c08512a2016c36981e100ea116407480e301ca114c3798771014209e408d878f067e0d143fa87ff099e0b441c782110042242421d8309070e1fe2050c0e301421f4407486f3010a016c4a8807508960984051833f068a1fd43ff85ad0b56132405240a38da6038c07486f3030a03943b883f503c20ee42da84b901b2083c367844107b2031a050c0e301d21bcc4a8807501ca117413780a1100a060416884cf0fea0cfc08d80c909cd028602d80e301ca1dc41fa80e90de602144a886d303c20ee42da80750972036405082790826028c3f980c10f1e046c19f834506761fd43ff87f7099e131c16880310fba08442c982350a01046e4a8805b01c6039413c878f08261dc41fa80850da60ee42da80750972036434086cd018f031c01840c181c603a437980d908f2125408d40a38686028a050c05b01c603943b883f501d21bcc04289510da607841dc85b500ea12e406c80a1018211e4064811b897a1ffa064c44b04c2122c2d680ab0b55030607180e50ee203a4379845d04de030427387fe8183036405fc3450147083c22040a181c6016c03a844b04c2103c3fd85ad0b5614cc128409f88ba09bc273408580b6254403a84b908b209ac07480e301b20394073808501220fd404986f30e4a200404f80a30732159432787f308f202843ff8805076e16dc36086a3087a1a040eb841304520a5a051c09f00b62544042809101c6024c400845d04de028c402849309cd028e27b808512a2016c049809101c62004018821507ea01d425c85950d96210c36186d101ca1be40c382790f1e104c04f80e90de6116413580a3049e1674289856308f2124c05084e30ffd028e27b808512a2016c049809101c600c410a83f500ea12e42ca86cf01ca1be40c382790b62027c06c864d014608c414b40a38b62038c06c826f04c2193411a83a10fb9027e02d8951010a024407180931002039c39283f500ea12e407287d1013e13dc37c818704f200c43c782150b2a1b242f583410ff2141c3f3806b126d027e4a8805b010a024c07380e3012203a43798185100201d425c845904d603942b0856508d60284051805f0042008c16887f5099a11a401885230a4e1494278809f062e2512051c0e301d21bcc13584590aca028423c80e70e4a061422985d9098217ac32586a30682138c3fc87ff09221fcc1db80c881430d141a187ff09221fca042c05b12a201d425c845904d603a407280a307ae159405080c10da61bac04280bf068a0d0c3d684910f4d02fe07480e50dd61e140c2817d00b9021607480e50dd61e140c281dd01c61dc413584590aca11e425c80d904ce02e405f819f0f5a16dc36084810d461a943dc8c91010a046c07581a903761e620cfc0e901ce0f520bec0e901ca1bac3c2818504d611642b2847901ce130435184e307aa1eb2060c26b08b2016c1eb856508f2254407480e301ca039c04a876901820f543be40c181c6039c072895100b6025438880e90dce06140ee807509720d1436086a30d4a1304648805f0006046a050c95100b6028c135845907ae159423c8075097202841cc817d01d2039436986eb0f5a03043d3417d84d6116402d83d70aca11e44a88075097203a407180e501ce025437387110efa1dcc060c189068a1b041db86a3098218cc02f8005055d028e07180e50e2e02543bf40a180b6116413580e501421ebc1eb864e8143016c4a8845904d6038c07280950efe12ec327405b92a2116413580e901ca016c3d586ef014606140c4878708fe02841d5864f09260ec42b140a180ea016c051895101ca1eac07486ef031211fc13481810f16133c3db83fb067e132c0c2878702fa1e4c12a825901c61dec073871d097209ac06c826107720284044807700f202f43d087c10d02) (ReplayFast.packedGroup 6 0x107413842a786a613420f4c34903d101761fc805c807f16c401f42a5895e2eea0cfc46d033d0a362ee828882db11cc0b64213895a084a13ec4a9065509ae254833a83bf11c4192413b800a09aa09ac4ad0275029e25980a6818311141f440bd86a60aa205dc46f02520442054c32705410166004805914d502662578b9a811712d427681de80b3002402c8a7c810312a4563405980b20a3404040598012026404084b50946016413e8aa28103002c0408005070e02a41b5836d095203045634081801202041c3842f0cd22fc41538ac5013211bc6114081870e02642b3842f0cd217843148009026a09cc1528acf151a0e540e182b50a42147c04080bd0176022a09ac009085e19a45f882a7013204d4562408b8116167a1c3c00900b22aa209ac46b18a503fe07b80f9022a04f409a80fe82db07440b68112869f0d3c1c3438b854606ea1c3c19909c90c361c9835e851b128c054427b87be0c32117c4eb0ab214220bcc4eb045d02660048099150612b402c8a7514ba02a61ca827b1045026604c800901520e540bc8ad084f71a245f8827b037505e6256869081530024538891b095a0f7c0fc8c1f08c22fa46138365051a17dc5f68c41012e04e42ba86b914be050c0a080a88133002402c8aaf14ca07e41ef84ad00b22fa42f98bed013204ec05b80b902c200140bc4383895a12bc5cf427d87ba09f460f437587be2e7a13ec27d17f904260dc86a901f204bc0a581ff039a028a02cc38300b211b42388475001201fc5468acf158e2b141cb800b151200144f480c100b6045408440c193d22a241bb8acc80b30e0c02c800910b2030423484f309ea2ad45678ad1063e0e5c0fc8a4301721c52060c07f158e12cc55a4059895e228c257838300b211a4277800906ea030202cc009095e01fc53d84b100b22a0a1bac37514fd00f60e2830102aa00f4328438587ba19c432e87c887070024535433d88ca1be42bf84bf04be0cf21bbc1b90ca10da628585bd06d10d160b38a5883bf143c285814903bd07861a286f8811707840454369878a158a1b3c4ad17a10d6625684af176d0cee2568bd6865712b42578bbc863b2b442558ab480b30f6c02c87e084ff12ac1ed8c2683bf0f141bf407f801601fa0bac4270b55035e610832a80ff0024544800909520d8442c807f08ea2a345f485c3090e2fb41c88471159e118c06b8823183e0e5c1e78a6705ba0c541938a4302ce199a06bc07f08ea2a343448bdb1816035c60d85e308e22b3c42c836106ce09fc1cb82b5038605d4290851f017602f404081010b3e077c045c08b0be21b6a13fc36106d60d9435c8a6c842312d416e41e9889e111c1a683eb05ad01fe03f84c300122a3428d81e8840b168406585110db501fe0048a7d06c2130c03f800906ee2b44108836506d61ae456641af896a314a03fc07f0676002452e40c189e62a0203fc36109860cec1c1800905c6129c25c828b04fe0da41b3827b040a2fa42308689035e0304311868f0bca1a141e9835908b616dc26d831d0cca198c2f5863d01b601fa102c20515890e0e0048a7686770d8419d800915690dd61b5826c8677129c171833a833f04c415d8375033d0b3e1f082ce86ef12d46114375812a127a0f4c5b90e4604842ff811101ee062c12081e9005908161028a88817f2d3c05f8b5886e307a4006436180122afa1a2c57d068708fc2d640c7896a031a195c38902e9086e10d80ac86470cac191827086830e7c19582a0867f10a402841a987be307a063c1a907ca0f8c063427f84fe0e2414f82a105460c54329433b87ba06ba0d4c2dd03520b6a192c39d05720a7a18fc615064e1a342a582dc862f0dbc1b0429380120a4a186c3950a310bfe0038a6285eb0e5435342a7854e06ea177c36b07190bb6004800513c9095e0058256849f02e412742d18012279a157c00713cd0a5e21680d28527281c135c00304d5079600581e4851b0db41b58a6c84f30dac217427383761914217426b80022a12134c269000a0004531426993e600244ed425b84b600140008aa084b7288400489ec84b312941e04257800a00244ef425586da0dac56442539616001c539425187860f1c165424f8736020a11cc695168d08b60038a98845712a40a184fc845312a45c4422798760ad2108c3df094a307a03fc07f0106075c045408f80c2023a107c3751795023e165808f0031082e0468014841312945e4420789522e9a101c1cf0a8107ee030861b00a207de12380d283cb002452f41d9872a1afa0e0c36f104506ee1ca8292811b02341e58018835b110c22683a2818f031c138831f05b106a619280c6833f0aec00d418983da159201ec69d0079061e11c802c818f0bd4063418583ca02320abc157029e00b20c0c3dd059d05f60038a428293100420382da8213070c08082730211046e18a869f05b903661c2844d070503261ed84ab183d031e17f82708137026c09e803c818312bc09f405d8766017201fc0db007d02fe25381c0815308542fd4085868e0212053c2f90d550296259871a814713bc22f40a188da0e2a04fc51b03f502560f98202812708fc2bc409189de06e422f81f50869023e0f7808c810b0d24142406b90be1e4c035874080eb0fc422183ee80bf13bc286405b82aa03d2018c0fd0112071c31585e6804b118c178828506920b62010c44b01c6)) (q (ReplayFast.packedGroup 6 0xfdc170414f8126053c2768509096230fc197852904e903060f684ed005a061c11f82750a8a158c22680c0854f0654273423184620d34153432f88060fa4223830e82af07fc0ab42e18cf231bc2c64087875a021a0f0c44308060782162c249001908c61e482c482d305a4118880d008621a2118c045008e1f7a0b4c70902d21bf2071c6830dc21b7402486de80f7038c197807d00f61c42102c7bd0f9a1e043ca87a304620812049c4b109da11a425884d309da142424482e10b0a15fc294809285c306841a941d5834215fa0e8c1d505c1024e2588093067907261608287078e005a0dbc1d1039200b20d9c1b3036e00b2166c2f918e60b3212ac21303f20952095c1db0c5e0b0c4de828f026200cc00e81eb07a103ce016814b025603ca0fbc061052d043e23a810e81d304c416180e880a301440fb805280f301e403d87ec846708cc10242e18b620b821aec417083220d20f9c3cd03e6158a11ac095003905a638686f50dc61c0411a80770409021e036808681fb03f40b44237846e16721a4c44708aa0e8a140c4b502ee054c60b834905010d4e276850e84eb13b4258857c814f029c13a832106f90b661d48828807700e43b7803a851b0c8416c420383760a8c43c842e831712ac14641758b5e0572010c465022203dc087802101e9048e239816d075600b2083c3150bbd04160c58105020e03d2082c18b04920d4c08f81050b5605d42d384450406048c1ae8564820b041412483e303160fc2082c249023e0d4c0c58105036a00b41f8c18d01e90fbe59b8b31023a2caa082c1a5020a14721f5c0011521062e124811f031600b40a6814b0d8a00341a981a5020a16ba1f1c1fd005a047c0b843cb88ce11c41508545085608fc32a41d787960f1c22a844d050e0c3a043c1d700f6021a1ebc14d097d085e11d8218830f085c0c343d5883e0d1c0c143d3879215821dcc42504c10af6303862f0b9202841dd8407084a0af40c143b18736054c008802e86e30bec2e44281896a09d414083e505b50d565f8838a81e30b0c078862e82170714310841f06020b340428289078631b40c1401b80360f4414340218216008219dc475022108261048bd086670ea428142d5896a0b520e3c1d501fa071a037c0df07f201b403742058836012410241698b420cec0b4432583e200b2191c199092a16ea110c5d3044200e218cc3cd03e61582178c2f106321cd403e8732863301dc03c882485e31f54390807b0f9d090610b823b00590086120802083470df405281a305990b760d182da85ab0f8c16d42558c3a17dc04b420f85ba0b5412a820e85bb2dfc5c5836f15310b5654c82551579049e0c58170824b0494093802c857b0d1c15e8284851b0f6c6014271851a09c4270805085a712d418f402180420dc2159c0210649061e0108186854b00841d8410980420422146c0210645031e01080c682af00840ab427580421d420a5c02102950536010814c84e300841aa426f80420a3210cc02104310036010800c84c30084159420d804208320d1c02104e906160108c8083070084138402d804200b20b7c2b105e20a120afc02105360c9416e4137856a0c6408140f18176061443b40e981ea03dc1428287099e1274250846b078a141c0f6856081cf11cc61f40e5896217d2071c3330f3d012e25482a480470be425984d08043012c01080e501d200bc011406b86ca09ca025c92f0002240a010c3b907ae1174229802100460c3a010c3d500d60f3c01081f507ae24fc18082d512fa04dc16e84a9062a252428d818312da24440b3804a80d725dc1e988fb00d6008e011815e80d723ec169806b01ca038c3bd80e70e5a1164229891f06fe01b4408406b81ce03a400a82d308b20394229891f06fe01ac37286ef00da1c2a035c15f0346244416980e504de09840738043000e256428d80f102de01aa0d1c2d3004224fc22c844b01c6039c346897507460e543af881300ee068c44e42d387d60b4c48843eb82be04f41eb830112fa04dc25480e901ce146c00a896d07cf04542df43d781d203941eb83e7007223ea1f3c3d307af001407480e50072002447943d591f60f4e000891e865b12cc26a42cd85f20a12133c57b18f102ce17481470165056e0b38c3c8047056c28d815b04ce0554225845d07a60cb434d826f04c205c409e80e901ca267c166898f12e22454481831b02ce1e4401186fa859b0b344c7426784ce09bc0ae80e901ca00e416f844b08ba0f4c196869b027a263c166899e87a703a4073892f00121ab44c1415b84ce09bc0ac815b01d2039401c415b877209bc133815b02b20c244ac8007123d0f062388c3e87730164004892485ab099c13082d5096a080401042cd922a0c6c166816712e1098e610865b04c507be11f8200801f07bc00743b7880e0e0208fc11f036203da1dac5ef0ac5017e0dc805e849704ac125801c876303dc10c80f8875704440c68112830b0f1c0c243a181e2143a1cec4910b750e6e204845086eb0e6458f8375172d0e661c88ba307c22c821c8c3dd07b62ca21c3c19302b1078e09580f4830f078c0c3436d89621be42bf842108020fa21b5c36b06da0f741ef8b7c86db2e141f08b7486d72c7458b83db1629072e0e5810c852f013c14b805286a713cc27a85a68677189c36d432b89da143c28483c903da158a192c4010776) (q (ReplayFast.packedGroup 6 0x54c17d82dd02ed00960a98c1702ee00940a44239801608e2131ca2300022aa2130c003055d040e0e181030c1611942318c1b0d3109261ca87e084830b64591423f872e20ba11ec401071d08de27a8c50846708cc60f423587b60324119c36511020a22118c28706f2023a117c1bd0559089607e8b0c844301dc43180c8830b069c077405588e6150402a8349030a098203dc471056e01ea10ec47100f70a7c03d839f04c107be29e857703dd08562538c0a83070b040c14017878e0f0c00b420182fa294209bc39717e217845ed8295062a04da019c23b006608020b4c32102d108162218445070107ce5808af90a922bfa0f6c21d02b9079e0c886fe80c70afc031801683c30c1414241dd828616fa0d5c39703560dbc242870283070afc0c141d5856609ba0e8c001153d071e0048b1a836f06dc0008005152906de1688a1681df12a40a1866d01dd029e0308220814b0be416680a5051231b40538380835b2b0408e8abc832f0a1c1db828483270644192418f8c8e19ac10140ef828603ba0adc11702b5061e00389e281070e540414185877a0e8a099c25f026505fe2618b4908c600940bd815305f605dc0bc82dc82f72a240008a0a82f3305c0a98177029305241e181698652060a0afc059169105660fc825882af09b4593414f97da084c55d4133832e0a5a07ec00714f9038e0038aa681c312b42578b7c81bf00045064039873600e206ec3dd062d036e0038a9e809f01840fb823d009d033654b80011431032e0038aa08187098c230405185420cfc02840c1893e0d3c24c409d94aa059c5ae40938a16143c1e281e6811305ac0db8122810f11d403ec891056e01ec1dc829c80f702142c0407986da003203bc4ab018501be193815e80db11c41a0405d89da142a02ac541084e14f2024c30902aa0112023c18f021d011607a82850646135a021c5450a7a06b41a48429077e060a020c059153500fe0038292806709940b84019857e0c0c142400d89da1424049800d032a00643578489069500661a98093001a0654276850903da08740168041030e08f4019801906ae1abc24484e68067024c2768509001a06541ce401989da12c41a98093043a14240f6800d032a00b40188019008e010411f8225097213dc2b384e70066113c19a851302f2227c02284690a5e14ec04a82f1007e010c2cd883b107e0d7419e404786a6024c10e84ed0a1207b40068195005a010411f82750912099a020c4b109da15fc2d28033091211a2019c4e708aa158a018c249047615fa00cc11509da08d4284400d89da0d4c258850903da00c4117846909a201042af800d0afe024c10e8047058a00cc00c400d8962134427685090062157c1178041008e0d4c0f68093043a0034019846900331234024801880670d440c9803300ce060c01680cd00ad012624786ae808f0d1c1ea818504e9011606d80e10de1010625884ed03c1003611d800c80630d4c276850903da01040188563088a0d0c25884d101260d4c27686b90a1200c40f68563088a113419581f3043a16141f4830118aa0e1c00e404189da1424018832b03e6024c020819103260072020c4b109da15fc1a98093043a14240f681ff005900c625884d106a6024c10e84ed0a1207b42ad806d008e00b42d2827508060fa42768509012a0d4c2768509012608740f684b109a2156c0368047005a169413a857f083a10340bc889f0816100c1ea823d0482061c1128513097213dc2b38041006200fc021859d10761ce441f8835107a0ebc06f805c80871b5436b8c6f0bd60cbc41c82050e6e021c413403f906e1f4c4108233106100c62898567007e077402180450112179c368859d0fe200c43f24045875e0ecc407404383ba010c02282370dae17ac04483af07662332022c1dd11a621c444b83af0061010e0ee8043008a012406586010bd618b404481c7075e0ecc44c40458f2e220c43a887f0b660ecc19c806e808708dc11986d70bd602241d783b310e500fe01f87110e261c64119871e807f015401f873d0eba08cc394403f81ba0fe40218045007e0eb43b182330e7d015606e87570eb21cec3a3821502f60742022c3390eca08cc3a1403f85c200fc3b3404380fa1caa020c35309da1424049821d03da12c4268855b00da011c01685a504ea15fc20e80c108e2103422382410816100c1ea823d030e08940bc8513097213dc2b3807b01ba010c019806718aa0c3c02082f104ee011402a807900ee01f6398872f0e4e0ce419e40798ec61d843a5873f02fe03f203bc07d075a1d1c3a7874d00bb0ce417040558e921d6c03e8728808b077402e8079101e01dc44c404381260d4c10e84ed0a1207b401684b10afe102c11e818700f609d420183d5048213dc02180550742016c178830f04ee011202ac15902660c24118801c80870d4c276850903da12c42bf824101260874016823d081609d41e7818705be01540fa813d02ae010c33f8a4080db0bcc17e818307ca168c13a404789da14242ad84b109a20d4c0a783070606060c2d181d4808b038c0b481dd00b9010e02a809d1492038c0b4804300da011c022409d80aa01ec1a68a4f013a275a021c0e302d201b43bb86ed00861e42022c76d008a1ba21a6c0e300da05a2023c0e302d20124023806d0dcd0cf61d682e0829f12c40a784d0865f0fdc2c642e18b66) (ReplayFast.packedGroup 6 0xb1c02a8089057d026e1ee8296811301541038059058e000c2308c21026e0e5c26e836306ca0f3c04482250d4e2e6a044c3fd04220ca45b8828705ee060a02ac2c700aa000c02c8089044a026c0238aef03b206ba04dc225046e039405780a7013502be06280a9895e0a32044c1a303b501b623981cf022604440fe811703e2022202ac059058e000c0548055044a012c03684611842036c0b68473039e0444089812502c207f433a82eb041e10bc576406d815e01b40e7811302c219d401f88a515f502be239806d807e22945804055896a039c036811b00a902a61c980a9044a012c2308c21015e1a9c0d740af88c230845f485c3007e014457e40a9800612d402c80a90452046c09d40a9896a099c13a40a7895e2f0204dc4610c9230845838395037610bc17a82a306ca0a1c160406d89522f5202ac00714dd01460c083dd10c9011e2578b76807f0e5423088230c9200fa011c0c1054e008a001c0470006013635e8b52808f021c001803b8f1a0b2a007c3e1015e0b7c04d4003800611d402880fd007601b40b680e7039e13cc2d584b7067614f42a281f1001e01342cc400f82da073c19d81f1005a0efc007854d00da034c27984750ab206cc1758047042e135c287840704e100ee02c800300760144121822506d601545a4847505420e1406a85c5027101565ca829915e5014601d800308ea07dc19380a9098a0ef40f4805103320e94221841d05ae0184189403b810e000e00181db058d000e01d800300aa0dd41c1823280ab00ec5cd800380aa088402a803b165a0f7c16380a714ce07e41ca87150a0a000c05b83150a2e2792053c007058d015601d8055048622945a0405585622d4201fc36507160a1a01dc2c700aa0b3401f80a70246071418080610075048e02c81f9028608b2053c05904a5015605280a704d6048c0c3826705f6305c231846700aa0d940ab83df0c3e19ac2f98bed0135055e0ab8ad6830f048c0c382c682470294053826b0246099c17d8c1702a6118c23382a300aa06a204dc1f90426026c04b41a986ca09cc0d483ed15b9048e13a82c6814f0b1c162825705a901560e78055022207c4053812284af054c1518c1706ca09cc12b42d585260b1a0a1c1430bb50b4602c822c859f187c6428212859b0164065413983f204e450d42cb84f62d2a163c27b16990b160038aae85832ee43b58b7a82370e5460584571836046a14ec29d09390afe0038aac857713d46254199864e13140e780110675011e23a804703321042037c2b700fa066c0b7846300dd09ee13d8596851702dc32c427b84f62d3c5a98ae3072a120c586423788de08da035c153182e0a8c035427b85160b1c13d41a3814a068a0c7cbed031d09ee5a7827b010a0ae62568b5a85670f7c01a427b969e02145a98b4d161a2d6c13d8ae2828312bc15b8285050e0d9416f88bc818711c40614139828204e20b5ca870002282205dc0bb142905565168001157504a65158001156d02ee0008a92814301840aa86510ba600dc185821e809b181c15d80a1009a02ea087c3e103f21b1a07ec16b01fa043a058c4ad172101360948861016201320c6c18d169d090e25782b283ef12cc18f40d588ea01840288617062a07dc0b082e4809b013400e40cf81aa033c1218544856b000455a42b3895a2f0a158c00715750a761e9849a8527000c51d425794e2001c57241e1856207820f7c1c30e1d05661f0815883cb286c0008a9a83a3074450f40df81be2a2a09dc1e505fe2b8201fc03f04ae04ec4f0418d89562d6a099c2df06e5045e23381ee81fb063409940c185f20cb2057c4ab059d02ae20280ae802f03ac3c680fd002e0304149839507ba02aa00bc0c10526005c1128007022e08e40208aa900f62b3a11cc39717f618243534017802e1e92060c2930182001c52e84af1149083615182ca815712bc28c408f80c2082a031c251011d005e0558063041a000c00389e700c218bc1618017011d083611c806380c608340ed829d03ba03f214ec00714d5083614e820c855f001c53a429d857a190a106c063044a12bc0038059041a2a420edc059112904de0038a648183016417f4063853a04dc0558085000e076c317840705862ae4278846b18a203042ae83d100c62f7a09bc085053e0a7415e80ab010a2e6c3178365026d0a8602c8b76853f001c5584137861a19a409b800714cd0a7604281ae844f002c5ba41dd872a120a0becaed023a2bc20b3c393072a2bc2076c003145102e60b380ec81570894042828d0156001c5218007053d02ae0be8007157e001c14e811714d602e41138aa9159e13c423884690156128c0ee8ac6853b021414e828d000e002c53480b905420e5c15a86570d4d0a8614e8ba5170e01ec5e94227844e2fea14ec085053a05f40038ab5053f2afc00383dd04ca29aa14ec00b000e190c15e8a9a852f129c11942958c122fea076c0ed18790a4e042828d800e2ad2132c31b0a09083615d846d0f6506be0058b7680f313b403c417f88da08da0bcc2b9041905de23881ae810b12d404284f502fe11a20a4c4b505f60b6c1f282d504c9021613a84b504ee05dc042817904ea12d40a48277800e002c54d42758006001c4f4424f8386093a137c327088a07ea076c0ed0aa1099e17d828d02f109960c18152830f000c0c34103872e040a012c0250293)))) (q (q (ReplayFast.packedGroup 6 0x7c0088029006a016401a8ac3036e0ddc02482e3157901260dc80f914f204f4072403583722a5455080f914e604f416783650d7100a6004801f037213bc008802900560ddc35480f9022a0dac09e803500922c745798239172a11c42a14049895e00e456a80e301862c6a01ac1b909de03e42858095027a2e4401c8b1315aa09942e8820d149500ae0008a1a805300445c2801f037213bc07c8075162e0dac09e850b04aa0254024401f803e0164034401f803e00d4034401f80d201640148069002200ac55083db095e007c0758be900ee062c5f68c41066e29cc0fc811b026900ae0158b8c80e30f7c596403580222de454980e106d600d2015c36f095e0dac60f402980d2004401482ed002201a405d802980520024015800513d500ae13f800513d900a603889e1154201dc1ed8029005609545394071822e0dbc064825a80d300440138abe808b06c42de402780122e02009c6a9037213bc03840118026009c03484ef0d5206e407c813d00220114038c0710a1501165968aa3173e0dd401cc2cf00e60952008c1b90d5213bc09880450d5204bc09881b901f204f4277839904c60544079850b076a073405181f50cfe0b7c1428289002200e2034c069012e02ae0f08099856e066c0cb820504a20eec198829a812f01a40138097057a01f415b85c90336065c203836508aa075c188824b165a12fc09e82cf02a9025e03482b70b92066c0cb82df0776041c14d4069804e004c1c1806915462e741ba803480d3026411a8bad072200d2013c013004e13bc35481b901f204f4285809500e201a45cb407183e20af415b821d076901a603a8aa517460e64062804980d201c43a2404580f60da40cd4027804e02cc009804506b2044c53c8aa515860f8444085c8808b02cc087812680270114009804904fa025c01f8afc812f08d4452803f15bd01160228013009209f435481b909de03e428581f102a2064c09583b5039a028c0fa821700db03fc0278344808b004c013c04904fa009c5da8999176e26545d8863717d216242e28c4115ee2cac0fc81350426033c12c857302c605940a281c3037e0f6462f402797a218dc23085f90b8a196c0078b328027009c0dc80f9027a004c59680b300da2aec0228a6680db009c0dc80f9027a004c59680b3000228b44fa8045831e084a009c027037203e409e80750026025c055804515060774538404580da0f6c0228a5c815727b403689da812f004c0dc80f9027a000409b89ef13f2084c433861c802706e407c813d0026279c5618a7907c20116072802904a9004e0dc80f9027a1aa40008a3513fa0f84072825505be01a4038828500261d12013c04501662cb409480ab13ca2aec18e83df03f22fa409d85f3004e025a055c00101560acc51640b38272289a022c0b3008a03b425788a5095e08d454140ed824612bc60e80ec808b12bc0898ac3008a29e2089c001095e28d402289fc81db03740768b40816709f40598b2d0226000409d8147156504ee5f48001029d04e60008ab08227289c5168a2b05662792059c13b021e02cc452800114f502ce45280b3000229fa059c0b300022a0a087c139021e044a09dc127114a280c4ff8215114a306c4ee80ed1409043e0878001157904e659c8b3501662cc209bc39500da120c5024127946a28cc517815913f9049607c81e701ed048e0008a38808b2fa41b98bed05be084c09e80448237058c08d8212805b00b40a681e2823719842ba40cf8c6e0ab42e28115019d0466016814b03c5045e08b8a1d001227aa08bc00500022a72089ca3500022b0a088c11113c600245094111800a0faa07ec13102ea26f2046c4b5064e112430a83cf07ca05e445c8362802b04c44de828f0b5e005408c81eb011902c6058805906cd03c615a8a2881df000451d40ed87b60c5a029c3270d0e014c1238126815712b4055401581ea16bc08c801481cf0d1461e40e583f20f8433f40e3852a08fa06dc4b508d2079c02e85290afd0356174818081a7059c1b140d1813a30f2067c2ab01e9007624f83190039006e09882c300350316590837504a9030607c80f7027a0f9a05fc0ed02d502be13a817a8007000c02640a796a609ec5a680a7169e165c1b8817a814f05042cb408781a2033a036c4ab049101360268b5300da01340af406d809a09ec0438b4c809b002c44a806d014e001c0268a42815712bc51640a7800e2afc0368007014e03c401140a781020142052c4af176501b60368642813308d4557406d810e2252028c03f14d50136003804d095e2ad2026c291156900962548a3680470064011400d88c60092001c003009a12c415d800c809b02640268099014a0b44001800d00a202942fa84f1039e01b42a6833b034a058408a8184814b02640af40518132029402880a700162dfa053c051014a0264001800d08ea0b4c113800b023a2e0a052c003001a11d4169804b014a228c11240a580a2000c006847505a606bc04cc08700190146006800308ea0b4c05f8b5680771184003865b18420144551400d801a00ea044c2450349015610d80ab0b09003600182c700aa0224072823717522bd41cb80a7014a089404c800d08c230843538b99154606ac5ce400d8132221400640a780b22dc2044c055058e000c27a808908e6073c073806d0222044c0d2811502c2069c07780e28113) (ReplayFast.packedGroup 6 0x6c00380bf14ce2aec0308395002607e4616828b0e29006e00b88a500332cb40038a8304922972007c29f002a098400b8be9000e17cc5f685c3001e2b0a00ac00714f1004e1ed807080230024163400d815e00260068009002206e400981a30115004e27a81b90a1601e40ff80f703e20a92008c009002600f4008801500b20792009c00900220364006801302fe0a3c09881b500b602d41d380ad033a06dc02c811104d207440b381c30f3e22640398a9a80270024008801300b6045400c80a100b203ec02380d08033002402d8115014a02840734013802200240068013002a0164023811704d203340e8839703dd004e25884f500aa004c0ff85a50afd00560db80118012068c008800d09ea002462884b101f603a402284770b92066c15b8307040a0edc1e3824b07ae07fc1f4858480270114016814d03fa06d41114011801a002427a84b10c0a011400c8011036a01240ce81a1005a16942c381d50a7d004607c8013029900260068011096a002463c81b909ea03ec00d8177002a1aa407c801d00b208a40608045006a031c0a5826f03fe027452b8103148d0076004800d0022006c00a8bc900fe2e0200dc011001a00240dc84b518f203ec00d828f08ed006e0068011001200cc00ac1b9096a13d414080f901ee049406d808880130054012801b002a007400480591816306c0068011011a019a004c01b003a0054008800d01f6002431b8c0b0b8a306c046809d06b5007600a801d003d006e00d8abe804b08a40048080803f010455f401d80360054004822916e22e340e0839515dd006e0138015802200340a4801f002a02040378abe802b0054008800d02920004012800d0292007c511803f13ed0056008800d02920b22008c011005600a4008804b033e00dc00a846118422f045df8ab50f062e6a00ac011008a006c006828f036a00dc00e8131005203ec00a808f023207fc02c817d013a040c5c7403780220034235828f036a011409884f501f60054047811902e6021c0ff81cd0b4a0932017c19d039a052c07c402b83720a3a014c011001a00a40cf8131137a011409e8bb304160fbc0d6801b002a01841a28c4f0c3200242f08b8314a62bac1278b6e803b26f4098802b053a03f415480bd00ca0072015c12d01ea065414e40298022003427a80fb08d6067c1478131137a0114014825f039a16940f68043011e05cc0154029802200a44de4011805e003400881b909ea03ec02286a901f200d40a581ff0126028a017c00d002200bc019c1b9002613d402286a901f2086435c850b0146156c296823d06fd00be00680110372012c00980fb01f203dc060819102e200bc08486ff0146017435c852d06f60e3c1f48423083e015c521402f81f6003400881b9002603e407b819102e2012c06081090dfe028c02e86b90a5a0dec1c783e90846107c02b800113ad004600684f501f60044019804501f203dc0258115006a052c0ff802e806b0b9c0f3825d03a60692019c00d0022012c00984f5008a03e407b8115043200be11781a4805301140a582c8802713d40ff81cd0349004600681a7036a06c4014802f0232004c025801117822efc55a846118420dbc19984dd03e5004600681b5036200bc08c804b002600a40d3800d006611846108011015600d408e820f071a29ea01acacb00fe2a7a008c461184200445408aad05ea29ba019c00d006602ac2308c21006a0474107838d09ba2b6201ac035038d00ce2308037184200cc59e886707ba01a201bc03708c100ce3c18032806f308459f8867006b0f7406e86b31725004601a8a7500220bbc555403587261a9c53e403386de0374120402f809600a4078802f08c2196c53e8ac701aa27a2017c001147211841b78c21071a2802014c1b1001a06d4164811900262ecc0068bcf023a2f22009c1ff09ea07342d2859908c615fa008c461184222943538a9107262a7a006c013001a0ddc00884ef037203e428586a903e2054401c826b032600bc02c80fb051e00d42b181cd014607d401980ff009e0272006c011005200bc009800d01f60164058813f14aa018419381fb00a600dc221821f01f1019e09f8a3c8053004c008803d04d600bc00680591816306c0338aef16e21a2c58c400d801a01f4014402b834206741264013805e004c0208013005600ba009c06d037213bc017801101f6004c07c80f7027a04540c881a302ba0494285825d05d61ae42f781bd06ca0dec0b8826b018201d453e82cf15a101d603a8083016e00044ec816900ad020e080860d0bca0004512808313f101d616781010c1a3084000835f13f60e544f7406d805e0044036801f00820044017806d003e00aa036c02f00da0104017806d00570164015406d80da2b44036802f095a01be028826280db00bc07784ad08c21924610800104c6080c4fb40698d660c5c0698b7280cf2eac5c88bd904f22c22024c5ef031100be01782c906ee08240dc84ef0a1600e435481f1037203e40a88193051e158c0e680a303ea08ec0364039878a1ae201ac3b1182d00be1b08011059200bc1b88b80805f0b240088b810053305c0a9820518ea113c63684090d6e325c017401f82de0adc037819b032e07241e3824b00cd0046008801f005200d401c8059156100e6008801f0052002401ac1b916ea2a4c5be80f906d62cb409e80388053)) (q (ReplayFast.packedGroup 4 0x1c1a00dc005111500660028090802f00144114015800a2fa2009c3890017002c3814011800a09b2003c005000d003e0868161000a2f8a005c005183900265b3805916b90016002800b0012021400b84af169d002e002800b001202a40c6400b84d6001400480a7095a002c007810b0525003e25680ca801700240054005801e09ac0028011009a128c090802101ee06740d0810d020a15fa008c00f000a000c090811f0b5e03d407b819d011e31dc086400f800a003c001400b80160ae2007c00f000a004404f802301610046251800509ea048400880310395003e257804b001e0012008c11f029a17fa007c0030242016c0784005801e00145ae400f89522da425781a316c900162548b69095e2d940058005014e00f4507400d9422000454740078026002c00780130022003444a8015056e0dc414282df002e02e40038a4500ee290200ac2b700c6066a008c00f0026005c130801117020adc15e8371165e2f1c1428133175d00461308b81002e0adc1b88285060a026411883450c6e056c2e28010802700240534011949a04d452d400f8012003c05380b900120802007c01104ee003c0d18013055e005c0038aaf04562a9a009c013000e0142009c00f002a005c0d18007158608ac55e400f801e226c01d82ae801f003c00b80090032) (q (ReplayFast.packedGroup 3 0x3c1ca8009000e2d941ee82830d4e0b7c33483550509002e0038a0e800b002c003800f00b2001406f400b800a001c00589f100022982005c005001e001c03d819b06ca00440064005800e001400485c906122da2004c007001100160078059000e00145738ad306e2026c5b24005801e001c002807b056e2db41cb801a800b003c02c8007161e2a2c35a8b43008a067c0028b5f0782077c017800b0146042400c83cb16c2035c30e400b88e213cc003800f00b22a2c5b5856500261502002c3970016005c00a8b6b06ca2fb400c805f037a151c002400f800e2d9c001c0030242000c07a80f7027a06740074005800a) (ReplayFast.packedGroup 1 0x6001c5888007000a2d8c0038a8d000e2ba4004800100150026004800f00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20914 : (runProg 6 (evenMask 217) (s20914,get4 s20914 0) p20914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h73 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20914 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5265,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R (R Z6942 u55 55) u77 77) u119 119),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2375 112),Z3463⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5585,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1749,(R (R Z7200 u74 74) u77 77),Z1749,Z1749⟩,Z2648,Z3762⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6084,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1960,(R Z7375 u75 75),Z1960,Z1960⟩,(R (R Z2967 u50 50) u57 57),Z4842⟩,⟨⟨(R u32 Z1215 32),(R (R Z6553 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z7750 u55 55) u105 105) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R Z3154 u126 126),(R Z5071 u126 126)⟩⟩,⟨⟨⟨Z261,Z5333,Z261,Z261⟩,⟨(R u96 Z1559 96),Z7000,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2430 112),Z3528⟩,⟨⟨Z678,Z5704,Z678,Z678⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7256 u74 74),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R Z2680 u114 114),Z3830⟩,⟨⟨(R u68 Z1018 68),(R Z6196 u74 74),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2007,(R (R Z7454 u77 77) u105 105),Z2007,Z2007⟩,(R (R Z3025 u51 51) u57 57),Z4921⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R (R Z6616 u55 55) u119 119),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R Z2236 u105 105),(R (R (R Z7778 u55 55) u105 105) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R Z3236 u55 55),Z5133⟩⟩,⟨⟨⟨Z300,Z5422,Z300,Z300⟩,⟨(R u96 Z1603 96),(R Z7045 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2471 48),Z3620⟩,⟨⟨Z739,(R Z5788 u126 126),Z739,Z739⟩,⟨(R u68 Z1859 68),(R (R Z7276 u74 74) u105 105),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2754,Z3869⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2047 48),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3049,Z4974⟩,⟨⟨Z1369,Z6680,Z1369,Z1369⟩,⟨(R u112 Z2275 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322,Z5178⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5526,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1646 96),(R (R Z7175 u74 74) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3677⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5864 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1927,(R Z7310 u75 75),Z1927,Z1927⟩,(R Z2865 u55 55),Z4743⟩,⟨⟨Z1148,Z6384,Z1148,Z1148⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7596,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3101,Z5043⟩,⟨⟨(R u32 Z1432 32),(R Z6907 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2315,Z3424,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5280,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1522 32),Z6951,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2387 112),Z3500⟩,⟨⟨(R Z590 u4 4),Z5624,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7211 u55 55) u74 74) u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2659,Z3767⟩,⟨⟨Z971,Z6098,Z971,Z971⟩,⟨Z1969,(R (R (R Z7394 u55 55) u75 75) u119 119),Z1969,Z1969⟩,(R (R Z2993 u114 114) u126 126),Z4876⟩,⟨⟨(R u32 Z1221 32),Z6580,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R (R Z7759 u55 55) u119 119),Z2189,Z2189⟩,Z3163,Z5091⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5362,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u32 Z1574 32),(R (R Z7012 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2434 112),Z3564⟩,⟨⟨Z695,Z5720,Z695,Z695⟩,⟨Z1824,(R (R (R Z7261 u55 55) u74 74) u119 119),Z1824,Z1824⟩,(R u49 (R u21 Z2688 21) 49),Z3848⟩,⟨⟨(R u68 Z1025 68),(R Z6212 u74 74),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2018,(R Z7460 u77 77),Z2018,Z2018⟩,Z3030,Z4930⟩,⟨⟨Z1324,(R (R (R Z6638 u55 55) u105 105) u119 119),Z1324,Z1324⟩,⟨(R Z2240 u75 75),(R (R Z7792 u55 55) u119 119),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3260,Z5139⟩⟩,⟨⟨⟨Z320,Z5463,Z320,Z320⟩,⟨(R u96 Z1607 96),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2475 112),Z3649⟩,⟨⟨Z743,Z5815,Z743,Z743⟩,⟨Z1873,(R Z7284 u74 74),Z1873,Z1873⟩,Z2763,Z3876⟩,⟨⟨Z1121,(R Z6310 u77 77),Z1121,Z1121⟩,⟨(R u112 Z2061 112),(R (R Z7527 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3054,Z4995⟩,⟨⟨Z1395,Z6688,Z1395,Z1395⟩,⟨(R u112 Z2285 112),(R (R (R Z7823 u55 55) u105 105) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333,Z5186⟩⟩,⟨⟨⟨(R u2 Z470 2),Z5559,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1651 96),(R (R Z7182 u74 74) u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3699⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5871 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1934,(R (R (R Z7328 u55 55) u75 75) u119 119),Z1934,Z1934⟩,Z2892,Z4754⟩,⟨⟨(R Z1173 u55 55),Z6398,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2141,(R (R Z7623 u55 55) u119 119),Z2141,Z2141⟩,Z3107,Z5057⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2343 u77 77) u105 105),Z3433,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5293,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1533 32),Z6969,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2403 48),Z3512⟩,⟨⟨Z622,Z5671,Z622,Z622⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7248 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2671,Z3774⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6130,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1974,(R (R (R Z7419 u55 55) u77 77) u119 119),Z1974,Z1974⟩,(R (R Z2998 u114 114) u126 126),Z4904⟩,⟨⟨(R u96 Z1238 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2202,(R (R Z7765 u55 55) u119 119),Z2202,Z2202⟩,Z3181,Z5107⟩⟩,⟨⟨⟨Z288,Z5390,Z288,Z288⟩,⟨(R u32 Z1579 32),(R (R (R Z7018 u55 55) u105 105) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2456 48),Z3591⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5738,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1845,(R (R Z7265 u74 74) u105 105),Z1845,Z1845⟩,(R u113 Z2712 113),Z3859⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z2027 u119 119),(R (R Z7469 u77 77) u105 105),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3035,(R Z4935 u126 126)⟩,⟨⟨(R u89 Z1335 89),(R Z6648 u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2254 48),(R Z7798 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3274 32) 48),(R Z5146 u126 126)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5480,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R (R Z7091 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2479 112),Z3660⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5825,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7289 u55 55) u74 74) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R (R Z2781 u114 114) u126 126),Z3880⟩,⟨⟨Z1138,(R (R (R Z6334 u55 55) u77 77) u119 119),Z1138,Z1138⟩,⟨(R u112 Z2071 112),Z7545,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3074,Z5001⟩,⟨⟨Z1404,(R (R Z6698 u55 55) u119 119),Z1404,Z1404⟩,⟨Z2300,(R (R (R Z7829 u55 55) u105 105) u119 119),Z2300,Z2300⟩,Z3385,Z5197⟩⟩,⟨⟨⟨(R u2 Z476 2),Z5565,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1656 96),(R (R Z7187 u74 74) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2615 113),Z3706⟩,⟨⟨Z920,Z5943,Z920,Z920⟩,⟨Z1951,(R Z7360 u75 75),Z1951,Z1951⟩,(R u113 Z2930 113),Z4768⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6434 u55 55) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2154,(R (R Z7737 u55 55) u119 119),Z2154,Z2154⟩,Z3121,Z5062⟩,⟨⟨(R u96 Z1457 96),(R Z6919 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2347 u77 77) u105 105),Z3439,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R Z5305 u126 126),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1547 96),Z6995,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2407 48),Z3519⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5687,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1797,(R Z7252 u74 74),Z1797,Z1797⟩,(R Z2675 u114 114),Z3823⟩,⟨⟨(R Z1014 u4 4),Z6160,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1988,(R (R (R Z7449 u55 55) u77 77) u119 119),Z1988,Z1988⟩,Z3009,Z4913⟩,⟨⟨(R u96 Z1245 96),(R Z6603 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2208,Z7770,Z2208,Z2208⟩,(R Z3232 u55 55),Z5116⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5406 u126 126),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7031 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2462 48),Z3616⟩,⟨⟨Z735,Z5746,Z735,Z735⟩,⟨(R u68 Z1853 68),(R Z7270 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2734,Z3863⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z6240 u75 75),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u48 Z2038 48),(R (R Z7473 u77 77) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3045,Z4951⟩,⟨⟨(R u89 Z1342 89),Z6668,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2261 48),Z7806,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5164⟩⟩,⟨⟨⟨Z353,Z5505,Z353,Z353⟩,⟨(R u32 Z1640 32),(R (R (R Z7154 u55 55) u105 105) u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2483 112),Z3666⟩,⟨⟨Z777,Z5849,Z777,Z777⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7302 u75 75) u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2840,Z3885⟩,⟨⟨(R Z1142 u85 85),Z6362,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2084,(R (R Z7562 u55 55) u119 119),Z2084,Z2084⟩,Z3080,Z5035⟩,⟨⟨(R u32 Z1425 32),Z6900,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,(R (R Z7850 u55 55) u119 119),Z2311,Z2311⟩,Z3394,Z5211⟩⟩,⟨⟨⟨Z519,Z5574,Z519,Z519⟩,⟨Z1723,(R (R (R Z7195 u74 74) u77 77) u105 105),Z1723,Z1723⟩,Z2628,Z3758⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6048,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1956,(R Z7371 u75 75),Z1956,Z1956⟩,Z2958,Z4804⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6544 u105 105),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2176,Z7745,Z2176,Z2176⟩,Z3147,Z5067⟩,⟨⟨(R u21 Z1486 21),(R Z6931 u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2361 48),Z3449,Z5261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z5266 u126 126),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1519,(R Z6943 u77 77),Z1519,Z1519⟩,(R u112 Z2376 112),Z3465⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5586 u126 126),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7201 u74 74) u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z2649 u50 50) u51 51),Z3763⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6086 u55 55) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1962,(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),Z1962,Z1962⟩,(R (R Z2970 u50 50) u57 57),Z4848⟩,⟨⟨(R u32 Z1216 32),(R (R Z6554 u55 55) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7752 u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,(R Z3155 u126 126),Z5072⟩⟩,⟨⟨⟨Z262,Z5334,Z262,Z262⟩,⟨(R Z1570 u126 126),(R (R Z7005 u55 55) u119 119),(R Z1570 u126 126),(R Z1570 u126 126)⟩,(R u112 Z2431 112),Z3531⟩,⟨⟨Z679,Z5706,Z679,Z679⟩,⟨Z1818,(R Z7257 u74 74),Z1818,Z1818⟩,Z2681,Z3831⟩,⟨⟨Z1019,(R Z6200 u74 74),Z1019,Z1019⟩,⟨Z2010,(R Z7455 u77 77),Z2010,Z2010⟩,Z3026,Z4923⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6632 u105 105),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7781 u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3249,(R Z5136 u126 126)⟩⟩,⟨⟨⟨Z308,Z5453,Z308,Z308⟩,⟨(R u96 Z1604 96),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2472 112),Z3632⟩,⟨⟨Z740,Z5801,Z740,Z740⟩,⟨(R u68 Z1860 68),(R (R Z7277 u74 74) u105 105),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2756 u50 50),Z3873⟩,⟨⟨(R u21 Z1102 21),(R Z6288 u75 75),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2048 48),Z7491,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3050,Z4975⟩,⟨⟨Z1380,Z6682,Z1380,Z1380⟩,⟨(R u112 Z2279 112),(R (R Z7814 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324,Z5183⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5529,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1647 96),(R (R Z7178 u74 74) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2511 113),Z3680⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5865,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1930,(R (R (R Z7316 u55 55) u75 75) u119 119),Z1930,Z1930⟩,Z2866,Z4744⟩,⟨⟨(R u21 Z1149 21),(R (R Z6388 u55 55) u119 119),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7601 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3103,Z5046⟩,⟨⟨(R u96 Z1440 96),(R Z6908 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2329,Z3427,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5284,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1523 32),(R (R Z6955 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2389 112),Z3503⟩,⟨⟨(R Z591 u4 4),Z5649,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1765,(R Z7217 u74 74),Z1765,Z1765⟩,Z2661,Z3769⟩,⟨⟨Z980,Z6100,Z980,Z980⟩,⟨Z1970,(R Z7401 u77 77),Z1970,Z1970⟩,(R (R Z2994 u114 114) u126 126),Z4884⟩,⟨⟨(R u96 Z1229 96),Z6582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2192,Z7760,Z2192,Z2192⟩,Z3175,Z5097⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5368,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u32 Z1575 32),Z7013,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2435 112),Z3572⟩,⟨⟨Z697,Z5724,Z697,Z697⟩,⟨Z1826,(R Z7262 u74 74),Z1826,Z1826⟩,(R u49 Z2698 49),Z3852⟩,⟨⟨(R u68 Z1027 68),(R Z6216 u74 74),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2021,(R (R Z7461 u77 77) u105 105),Z2021,Z2021⟩,Z3031,Z4931⟩,⟨⟨Z1327,(R (R (R Z6639 u55 55) u105 105) u119 119),Z1327,Z1327⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7793 u55 55) u119 119),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,(R Z3261 u119 119),Z5143⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5477,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1608 96),(R Z7072 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2476 112),Z3654⟩,⟨⟨Z749,(R Z5816 u126 126),Z749,Z749⟩,⟨(R Z1892 u33 33),(R Z7285 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2764,Z3877⟩,⟨⟨Z1133,(R Z6320 u77 77),Z1133,Z1133⟩,⟨(R u112 Z2064 112),(R Z7532 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3060,Z4996⟩,⟨⟨(R u89 Z1397 89),(R (R Z6689 u55 55) u119 119),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2286 112),(R Z7824 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335,Z5189⟩⟩,⟨⟨⟨Z471,Z5560,Z471,Z471⟩,⟨(R u96 Z1653 96),(R (R (R (R Z7184 u55 55) u74 74) u75 75) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2603 113),Z3701⟩,⟨⟨Z883,(R Z5872 u126 126),Z883,Z883⟩,⟨Z1943,(R (R Z7355 u75 75) u105 105),Z1943,Z1943⟩,(R u113 Z2921 113),Z4757⟩,⟨⟨Z1180,Z6400,Z1180,Z1180⟩,⟨Z2144,(R (R Z7627 u55 55) u119 119),Z2144,Z2144⟩,Z3108,Z5058⟩,⟨⟨(R u96 Z1451 96),(R Z6914 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2344 u77 77) u105 105),Z3434,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5298,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1534 32),Z6992,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2404 48),Z3514⟩,⟨⟨Z628,Z5679,Z628,Z628⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7249 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2672,Z3794⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6148,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1976,(R Z7444 u77 77),Z1976,Z1976⟩,Z2999,Z4907⟩,⟨⟨(R u96 Z1241 96),Z6596,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z7766,Z2203,Z2203⟩,Z3182,Z5110⟩⟩,⟨⟨⟨Z289,Z5391,Z289,Z289⟩,⟨(R u32 Z1580 32),(R Z7019 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2457 48),Z3613⟩,⟨⟨(R Z721 u77 77),Z5743,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1846,(R Z7267 u74 74),Z1846,Z1846⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z1037,(R Z6224 u74 74),Z1037,Z1037⟩,⟨(R Z2028 u119 119),(R (R (R (R Z7470 u55 55) u77 77) u105 105) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3037,Z4940⟩,⟨⟨(R u89 Z1337 89),Z6656,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z7799 u55 55) u105 105) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5147⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5500,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1633 32),(R Z7130 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2480 112),Z3661⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5827,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1899,(R (R Z7294 u75 75) u77 77),Z1899,Z1899⟩,(R (R Z2782 u114 114) u126 126),Z3881⟩,⟨⟨Z1139,(R (R (R Z6336 u55 55) u77 77) u119 119),Z1139,Z1139⟩,⟨(R u112 Z2073 112),(R (R (R Z7548 u55 55) u105 105) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3075,Z5007⟩,⟨⟨(R Z1411 u75 75),(R (R Z6700 u55 55) u119 119),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2306,(R (R Z7838 u55 55) u119 119),Z2306,Z2306⟩,Z3388,Z5201⟩⟩,⟨⟨⟨(R u2 Z477 2),Z5566,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1657 96),(R (R Z7192 u74 74) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2616 113),Z3707⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6034 u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1953,(R Z7361 u75 75),Z1953,Z1953⟩,(R u113 (R u89 Z2934 89) 113),Z4773⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6436 u55 55) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2155,Z7738,Z2155,Z2155⟩,(R Z3127 u57 57),Z5063⟩,⟨⟨(R u96 Z1458 96),(R Z6922 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2351 48),Z3445,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5306,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1548 96),(R (R Z6997 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2411 48),Z3521⟩,⟨⟨Z671,Z5692,Z671,Z671⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z7253 u55 55) u74 74) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2676 u114 114),Z3827⟩,⟨⟨(R Z1015 u4 4),(R (R Z6171 u74 74) u75 75),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1990,(R Z7451 u77 77),Z1990,Z1990⟩,Z3018,Z4915⟩,⟨⟨(R u89 Z1281 89),(R Z6604 u105 105),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2209,(R (R Z7772 u55 55) u119 119),Z2209,Z2209⟩,(R Z3233 u55 55),Z5122⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5407,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1600 96),(R (R Z7033 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2465 48),Z3617⟩,⟨⟨Z736,Z5749,Z736,Z736⟩,⟨(R u68 Z1854 68),(R Z7271 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2748,Z3864⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6268 u75 75) u105 105),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u48 Z2039 48),(R (R (R Z7475 u55 55) u77 77) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3046,Z4971⟩,⟨⟨(R Z1359 u74 74),Z6670,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2269 112),(R (R Z7808 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5167⟩⟩,⟨⟨⟨Z377,Z5507,Z377,Z377⟩,⟨(R u32 Z1642 32),(R Z7157 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2484 112),Z3668⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5852 u126 126),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2852,Z3886⟩,⟨⟨(R Z1143 u85 85),Z6368,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7563 u55 55) u119 119),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3081,Z5036⟩,⟨⟨(R u32 Z1426 32),(R (R Z6901 u74 74) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2312,Z3395,Z5217⟩⟩,⟨⟨⟨Z522,(R Z5575 u126 126),Z522,Z522⟩,⟨(R u2 Z1727 2),(R (R Z7197 u74 74) u77 77),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2645,Z3759⟩,⟨⟨Z936,Z6062,Z936,Z936⟩,⟨Z1957,(R Z7372 u75 75),Z1957,Z1957⟩,Z2959,Z4818⟩,⟨⟨(R u32 Z1206 32),Z6548,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2179,Z7746,Z2179,Z2179⟩,Z3151,Z5068⟩,⟨⟨(R Z1489 u25 25),(R Z6937 u77 77),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u48 Z2362 48),Z3452,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5267,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1520 32),(R Z6945 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2378 112),Z3467⟩,⟨⟨(R Z586 u4 4),Z5597,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7205 u74 74),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2651 u50 50) u51 51),Z3764⟩,⟨⟨Z967,(R (R Z6088 u55 55) u119 119),Z967,Z967⟩,⟨Z1963,(R (R (R Z7384 u55 55) u75 75) u119 119),Z1963,Z1963⟩,(R (R Z2971 u50 50) u57 57),Z4854⟩,⟨⟨(R u32 Z1218 32),(R (R Z6556 u55 55) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7753 u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R Z3156 u126 126),Z5077⟩⟩,⟨⟨⟨Z263,Z5357,Z263,Z263⟩,⟨Z1572,Z7008,Z1572,Z1572⟩,(R u112 Z2432 112),Z3533⟩,⟨⟨Z680,(R Z5707 u126 126),Z680,Z680⟩,⟨Z1820,(R (R Z7258 u74 74) u105 105),Z1820,Z1820⟩,(R u49 Z2686 49),Z3832⟩,⟨⟨(R u68 Z1021 68),(R (R Z6206 u74 74) u105 105),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2014,(R (R (R Z7457 u55 55) u77 77) u119 119),Z2014,Z2014⟩,Z3028,Z4926⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z6636 u105 105),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7783 u55 55) u119 119),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3250,Z5137⟩⟩,⟨⟨⟨Z309,Z5459,Z309,Z309⟩,⟨(R u96 Z1605 96),(R Z7052 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2473 112),Z3644⟩,⟨⟨Z741,Z5810,Z741,Z741⟩,⟨Z1865,(R (R (R Z7279 u55 55) u74 74) u119 119),Z1865,Z1865⟩,(R Z2757 u50 50),Z3874⟩,⟨⟨(R u21 Z1104 21),(R Z6290 u75 75),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2050 48),(R (R Z7497 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3051,Z4986⟩,⟨⟨(R Z1383 u25 25),Z6684,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2280 112),(R (R (R Z7819 u55 55) u105 105) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328,Z5184⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5537,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1649 96),(R (R Z7179 u74 74) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2512 113),Z3683⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5866 u126 126),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1931,(R Z7319 u75 75),Z1931,Z1931⟩,(R Z2890 u119 119),Z4746⟩,⟨⟨(R u21 Z1159 21),Z6392,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2136,(R (R Z7608 u55 55) u119 119),Z2136,Z2136⟩,Z3104,Z5053⟩,⟨⟨(R u96 Z1445 96),(R Z6909 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2335,Z3428,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5285,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1531 32),Z6961,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2401,Z3505⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z5652 u126 126),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z7223 u55 55) u74 74) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2662,Z3771⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6104 u74 74),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1971,(R (R (R Z7407 u55 55) u77 77) u119 119),Z1971,Z1971⟩,(R Z2996 u114 114),Z4888⟩,⟨⟨(R u96 Z1232 96),Z6584,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2193,(R (R Z7763 u55 55) u119 119),Z2193,Z2193⟩,Z3179,(R Z5100 u126 126)⟩⟩,⟨⟨⟨Z267,Z5381,Z267,Z267⟩,⟨(R u32 Z1576 32),Z7015,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2436 112),Z3575⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5727,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R Z1843 u4 4),(R Z7263 u74 74),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u49 (R u21 Z2699 21) 49),Z3854⟩,⟨⟨Z1028,(R (R (R Z6217 u55 55) u74 74) u119 119),Z1028,Z1028⟩,⟨(R Z2024 u119 119),(R (R (R Z7464 u55 55) u77 77) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3032,Z4932⟩,⟨⟨(R Z1329 u25 25),(R (R (R Z6640 u55 55) u105 105) u119 119),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2243 48),Z7795,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3262 u119 119),Z5144⟩⟩,⟨⟨⟨Z336,Z5478,Z336,Z336⟩,⟨Z1624,(R (R Z7075 u77 77) u105 105),Z1624,Z1624⟩,(R u112 Z2477 112),Z3656⟩,⟨⟨Z770,Z5817,Z770,Z770⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7287 u55 55) u74 74) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2770,Z3878⟩,⟨⟨Z1134,(R (R Z6324 u77 77) u105 105),Z1134,Z1134⟩,⟨(R u112 Z2067 112),(R (R Z7535 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3061,Z4998⟩,⟨⟨(R u89 Z1399 89),(R (R Z6692 u55 55) u119 119),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z7827 u55 55) u105 105) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337,(R Z5192 u126 126)⟩⟩,⟨⟨⟨Z472,Z5562,Z472,Z472⟩,⟨(R u96 Z1654 96),(R (R Z7185 u74 74) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2604 113),Z3703⟩,⟨⟨(R u2 Z895 2),Z5930,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1948,(R Z7357 u75 75),Z1948,Z1948⟩,(R u113 Z2924 113),Z4760⟩,⟨⟨Z1191,Z6410,Z1191,Z1191⟩,⟨Z2145,(R (R Z7628 u55 55) u119 119),Z2145,Z2145⟩,Z3109,Z5059⟩,⟨⟨(R u96 Z1452 96),(R Z6916 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2345 u77 77),Z3436,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5303,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1535 32),Z6993,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2405 48),Z3515⟩,⟨⟨Z634,Z5681,Z634,Z634⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7250 u74 74) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2673,Z3810⟩,⟨⟨Z989,(R (R Z6154 u55 55) u119 119),Z989,Z989⟩,⟨Z1977,(R Z7445 u77 77),Z1977,Z1977⟩,Z3005,Z4909⟩,⟨⟨(R u96 Z1242 96),(R Z6601 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,Z7768,Z2204,Z2204⟩,Z3184,(R Z5113 u126 126)⟩⟩,⟨⟨⟨Z293,Z5396,Z293,Z293⟩,⟨(R u32 Z1581 32),(R Z7021 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2460 48),Z3614⟩,⟨⟨(R Z723 u74 74),Z5744,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1847,(R (R (R Z7268 u55 55) u74 74) u119 119),Z1847,Z1847⟩,(R u113 Z2724 113),Z3861⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z6228 u74 74),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2030,(R (R Z7471 u77 77) u105 105),Z2030,Z2030⟩,Z3041,Z4946⟩,⟨⟨(R u89 Z1338 89),(R (R Z6660 u55 55) u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2259 48),(R Z7800 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5152⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5501 u126 126),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1636 32),(R (R Z7133 u55 55) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2481 112),Z3663⟩,⟨⟨(R Z774 u77 77),(R Z5837 u126 126),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1905,(R (R Z7297 u75 75) u77 77),Z1905,Z1905⟩,(R (R Z2785 u114 114) u126 126),Z3882⟩,⟨⟨Z1140,(R Z6348 u77 77),Z1140,Z1140⟩,⟨(R u112 Z2074 112),(R (R Z7553 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3077,Z5028⟩,⟨⟨(R u32 Z1418 32),Z6704,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2308,(R (R Z7844 u55 55) u119 119),Z2308,Z2308⟩,Z3392,Z5202⟩⟩,⟨⟨⟨Z478,Z5571,Z478,Z478⟩,⟨(R u96 Z1658 96),(R (R Z7193 u74 74) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2617 113),Z3708⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6044 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1954,(R (R (R Z7366 u55 55) u75 75) u119 119),Z1954,Z1954⟩,(R u113 (R u89 Z2937 89) 113),Z4777⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6534,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2156,(R Z7741 u105 105),Z2156,Z2156⟩,(R Z3130 u57 57),Z5064⟩,⟨⟨Z1466,(R Z6924 u75 75),Z1466,Z1466⟩,(R u48 Z2352 48),Z3446,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5309,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1556 96),Z6998,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2428 112),Z3524⟩,⟨⟨Z676,Z5693,Z676,Z676⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7254 u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R Z2677 u114 114),Z3828⟩,⟨⟨Z1016,(R (R Z6172 u74 74) u75 75),Z1016,Z1016⟩,⟨(R Z2002 u55 55),(R Z7452 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R (R Z3020 u51 51) u57 57),Z4916⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z6608,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2223,Z7773,Z2223,Z2223⟩,Z3234,Z5127⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5414,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1601 96),(R Z7043 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2466 48),Z3618⟩,⟨⟨Z737,Z5760,Z737,Z737⟩,⟨Z1856,(R (R Z7273 u74 74) u105 105),Z1856,Z1856⟩,Z2749,Z3866⟩,⟨⟨Z1095,(R Z6272 u75 75),Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3047,Z4972⟩,⟨⟨Z1360,Z6672,Z1360,Z1360⟩,⟨(R u112 Z2273 112),Z7811,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112),(R Z5170 u126 126)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z5508 u126 126),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1643 96),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2485 112),Z3670⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5859,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7305 u75 75) u77 77),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2853,Z4734⟩,⟨⟨(R Z1145 u85 85),(R Z6376 u105 105),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7593 u55 55) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3087,Z5041⟩,⟨⟨(R u32 Z1430 32),(R (R Z6902 u74 74) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2313,Z3397,Z5224⟩⟩,⟨⟨⟨Z531,Z5576,Z531,Z531⟩,⟨(R u2 Z1730 2),(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2646,Z3760⟩,⟨⟨Z941,Z6064,Z941,Z941⟩,⟨Z1958,(R (R (R Z7373 u55 55) u75 75) u119 119),Z1958,Z1958⟩,Z2962,Z4819⟩,⟨⟨(R u32 Z1209 32),Z6550,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2183 u105 105),Z7747,(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R Z3152 u126 126),Z5069⟩,⟨⟨(R u89 Z1499 89),(R (R Z6939 u77 77) u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2363 48),Z3455,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5272,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1521 32),Z6949,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2385 112),Z3488⟩,⟨⟨Z588,Z5603,Z588,Z588⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7207 u74 74),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2652 u50 50) u51 51),Z3765⟩,⟨⟨Z969,Z6092,Z969,Z969⟩,⟨Z1967,(R (R (R Z7393 u55 55) u75 75) u119 119),Z1967,Z1967⟩,Z2988,Z4875⟩,⟨⟨(R u32 Z1219 32),Z6560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2188 u74 74),(R (R Z7755 u55 55) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3157,Z5083⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z5361 u126 126),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u32 Z1573 32),(R Z7009 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2433 112),Z3543⟩,⟨⟨Z694,Z5712,Z694,Z694⟩,⟨Z1821,(R Z7260 u74 74),Z1821,Z1821⟩,(R u49 Z2687 49),Z3842⟩,⟨⟨(R u68 Z1023 68),(R (R Z6208 u74 74) u105 105),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2016,(R Z7459 u77 77),Z2016,Z2016⟩,Z3029,Z4929⟩,⟨⟨Z1307,(R (R (R Z6637 u55 55) u105 105) u119 119),Z1307,Z1307⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7787 u55 55) u119 119),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,(R Z3259 u119 119),Z5138⟩⟩,⟨⟨⟨Z310,(R Z5462 u126 126),Z310,Z310⟩,⟨(R u96 Z1606 96),(R Z7058 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2474 112),Z3645⟩,⟨⟨Z742,Z5813,Z742,Z742⟩,⟨Z1871,(R (R (R Z7283 u55 55) u74 74) u119 119),Z1871,Z1871⟩,(R Z2759 u50 50),Z3875⟩,⟨⟨(R u21 Z1105 21),(R Z6296 u77 77),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2058 112),(R Z7524 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052,Z4994⟩,⟨⟨Z1385,Z6686,Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R Z7822 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331,(R Z5185 u126 126)⟩⟩,⟨⟨⟨Z403,Z5545,Z403,Z403⟩,⟨(R u96 Z1650 96),(R (R Z7180 u74 74) u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2515 113),Z3697⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1932,(R Z7322 u75 75),Z1932,Z1932⟩,(R Z2891 u119 119),Z4751⟩,⟨⟨(R u21 Z1160 21),Z6396,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2138,(R (R (R Z7614 u55 55) u105 105) u119 119),Z2138,Z2138⟩,Z3105,(R Z5056 u126 126)⟩,⟨⟨(R u96 Z1446 96),(R (R Z6910 u74 74) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2342 u105 105),Z3432,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5292,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1532 32),(R (R Z6967 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2402 48),Z3510⟩,⟨⟨Z621,Z5658,Z621,Z621⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7225 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2663,Z3773⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6116,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1972,(R Z7413 u77 77),Z1972,Z1972⟩,(R (R Z2997 u114 114) u126 126),(R Z4903 u126 126)⟩,⟨⟨(R u96 Z1236 96),(R (R Z6586 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2201,(R (R Z7764 u55 55) u119 119),Z2201,Z2201⟩,Z3180,Z5101⟩⟩,⟨⟨⟨Z287,Z5389,Z287,Z287⟩,⟨(R u32 Z1578 32),(R Z7017 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2437 112),Z3589⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5733,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R Z1844 u4 4),(R Z7264 u74 74),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u49 (R u21 Z2700 21) 49),Z3855⟩,⟨⟨(R u68 Z1029 68),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2025,(R (R Z7468 u77 77) u105 105),Z2025,Z2025⟩,Z3033,Z4933⟩,⟨⟨Z1333,(R Z6644 u105 105),Z1333,Z1333⟩,⟨(R u48 Z2249 48),(R Z7797 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3264,Z5145⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5479 u126 126),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),(R (R (R Z7078 u55 55) u77 77) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2478 112),Z3658⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5824,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7288 u55 55) u74 74) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2776,Z3879⟩,⟨⟨Z1137,(R (R (R Z6333 u55 55) u77 77) u119 119),Z1137,Z1137⟩,⟨(R u112 Z2070 112),(R (R Z7542 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3066,(R Z5000 u126 126)⟩,⟨⟨(R u89 Z1401 89),(R (R Z6696 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2295,(R (R (R Z7828 u55 55) u105 105) u119 119),Z2295,Z2295⟩,Z3339,Z5196⟩⟩,⟨⟨⟨Z475,(R Z5564 u126 126),Z475,Z475⟩,⟨(R u96 Z1655 96),(R (R Z7186 u74 74) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2605 113),Z3704⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z5938 u55 55) u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1950,(R (R (R Z7358 u55 55) u75 75) u119 119),Z1950,Z1950⟩,(R u113 (R u89 Z2928 89) 113),Z4763⟩,⟨⟨(R Z1195 u85 85),Z6412,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2146,(R Z7734 u105 105),Z2146,Z2146⟩,Z3115,Z5061⟩,⟨⟨(R u96 Z1456 96),(R (R Z6917 u75 75) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2346 u77 77) u105 105),Z3437,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5304,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1546 96),(R Z6994 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2406 48),Z3517⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5686,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1796,(R Z7251 u74 74),Z1796,Z1796⟩,Z2674,Z3813⟩,⟨⟨Z993,(R (R Z6156 u55 55) u119 119),Z993,Z993⟩,⟨Z1978,(R (R Z7446 u77 77) u105 105),Z1978,Z1978⟩,Z3006,Z4910⟩,⟨⟨(R u96 Z1244 96),(R Z6602 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,(R Z7769 u105 105),Z2205,Z2205⟩,Z3211,Z5114⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5402,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z7027 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2461 48),Z3615⟩,⟨⟨Z724,(R Z5745 u126 126),Z724,Z724⟩,⟨(R u68 Z1848 68),(R Z7269 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2731 u85 85) u119 119),Z3862⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z6230 u74 74),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u48 Z2032 48),(R (R Z7472 u77 77) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3042,(R Z4950 u126 126)⟩,⟨⟨(R u89 Z1340 89),Z6664,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2260 48),(R Z7802 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5160⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5502,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1638 32),Z7135,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2482 112),Z3665⟩,⟨⟨(R Z775 u75 75),Z5840,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7298 u75 75) u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2786 u114 114) u126 126),Z3883⟩,⟨⟨Z1141,Z6352,Z1141,Z1141⟩,⟨(R u112 Z2076 112),(R (R Z7557 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078,(R Z5034 u126 126)⟩,⟨⟨(R u32 Z1419 32),(R (R Z6897 u55 55) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2310,(R (R Z7845 u55 55) u119 119),Z2310,Z2310⟩,Z3393,Z5203⟩⟩,⟨⟨⟨Z518,Z5573,Z518,Z518⟩,⟨Z1712,(R (R Z7194 u74 74) u77 77),Z1712,Z1712⟩,(R Z2626 u119 119),Z3756⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6046,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1955,(R (R Z7370 u75 75) u105 105),Z1955,Z1955⟩,Z2946,Z4779⟩,⟨⟨(R Z1199 u119 119),(R Z6542 u105 105),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2162,(R (R Z7744 u55 55) u119 119),Z2162,Z2162⟩,Z3146,Z5065⟩,⟨⟨(R u21 Z1480 21),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2360 48),Z3447,Z5260⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z5312 u126 126),Z247,Z247⟩,⟨(R u96 Z1557 96),Z6999,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2429 112),Z3525⟩,⟨⟨Z677,Z5701,Z677,Z677⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7255 u74 74),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R Z2678 u114 114),Z3829⟩,⟨⟨Z1017,(R Z6194 u74 74),Z1017,Z1017⟩,⟨Z2004,(R Z7453 u77 77),Z2004,Z2004⟩,(R (R Z3023 u51 51) u57 57),Z4920⟩,⟨⟨(R u89 Z1284 89),(R (R Z6614 u55 55) u119 119),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2232,Z7775,Z2232,Z2232⟩,(R Z3235 u55 55),Z5132⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5417 u126 126),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1602 96),(R Z7044 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2468 48),Z3619⟩,⟨⟨Z738,Z5785,Z738,Z738⟩,⟨(R u68 Z1857 68),(R (R (R (R Z7274 u55 55) u74 74) u105 105) u119 119),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2750,Z3868⟩,⟨⟨(R u21 Z1099 21),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2045 48),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3048,Z4973⟩,⟨⟨Z1368,(R (R Z6676 u55 55) u119 119),Z1368,Z1368⟩,⟨(R u112 Z2274 112),(R (R Z7812 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320,Z5173⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5516,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1645 96),(R (R Z7174 u74 74) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2487 112),Z3675⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5862 u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R (R Z7306 u75 75) u77 77),Z1924,Z1924⟩,(R Z2864 u55 55),Z4737⟩,⟨⟨Z1147,Z6380,Z1147,Z1147⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7595,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3092,Z5042⟩,⟨⟨(R u32 Z1431 32),(R Z6903 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2314,Z3399,Z5228⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5583,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7199 u74 74) u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2647,Z3761⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6080,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1959,(R Z7374 u75 75),Z1959,Z1959⟩,Z2965,Z4820⟩,⟨⟨(R u32 Z1210 32),Z6552,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7749 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3153 u126 126),Z5070⟩,⟨⟨(R u89 Z1505 89),(R Z6941 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2364 48),Z3456,Z5264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20914 ok20914)
