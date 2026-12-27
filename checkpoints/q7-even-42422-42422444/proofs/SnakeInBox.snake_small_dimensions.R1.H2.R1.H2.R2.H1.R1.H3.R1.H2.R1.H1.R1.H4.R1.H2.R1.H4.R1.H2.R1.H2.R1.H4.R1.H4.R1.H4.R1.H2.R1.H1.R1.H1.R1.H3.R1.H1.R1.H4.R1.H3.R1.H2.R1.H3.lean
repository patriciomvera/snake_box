import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s15348 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 9076743930354720194596) (lf 188431) (lf 188431)) (lf 1663051) (lf 3260709) (lf 141296639590412)) (node (lf 12550643867) (lf 50033349713947) (lf 3178869) (lf 1157560355305472038)) (node (lf 1425580) (lf 7181279277) (lf 8043591150937750011934) (lf 8560090969007209201678)) (node (lf 855785096552530086) (lf 69827377979451) (lf 9371864822732938641460) (lf 909818389160312854))) (node (node (node (lf 10671497359) (lf 7748542329347709157414) (lf 10671497359) (lf 10671497359)) (lf 1663119) (lf 3244351) (lf 1157562552718147598)) (node (lf 17044242358287) (lf 8389369941) (lf 3342715) (lf 1157555960211685458)) (node (lf 8781505959783715618958) (lf 139654084812974) (lf 9150566932148176764958) (lf 747678904554274836)) (node (lf 67623924949019) (lf 2089087) (lf 9150503894947532996662) (lf 1071972167417741334))) (node (node (node (lf 1220629) (lf 9003083062545895768114) (lf 1220629) (lf 1220629)) (lf 1745107) (lf 3162451) (lf 141301337702422)) (node (lf 1319071) (lf 1777873) (lf 9371648634557661675544) (lf 945832893064855564)) (node (lf 102816619602099) (lf 16309182643) (lf 9371783751342576058408) (lf 9076536755975767752724)) (node (lf 12685058221) (lf 3187075) (lf 9298276008120105762874) (lf 8781388854094412939290))) (node (node (lf 2080579607) (lf 9003002018649834406036) (lf 3539297) (lf 1157536165915082788)) (node (lf 1324087980348211239) (lf 62129453998121) (lf 8043591149838238384156) (lf 6051225688587089690638)) (node (lf 134702322573477) (lf 2023543) (lf 9150503889449974857772) (lf 9224443974938138624020)) (node (lf 2105535) (lf 3522833) (lf 9298140914424935563348) (lf 9002758795676143108132)))) (node (node (node (node (lf 1376400) (lf 9224416962136467374116) (lf 1376400) (lf 1376400)) (lf 181426532859979) (lf 3260711) (lf 1157555955514064908)) (node (lf 14698373275) (lf 104576584825608357357895706) (lf 3211639) (lf 1157552659529269298)) (node (lf 4094009381) (lf 8389238829) (lf 8043600158137004769310) (lf 9002920913168100835342)) (node (lf 1107989974220161190) (lf 138005018534075) (lf 8855419039062914973748) (lf 1098969576328445974))) (node (node (node (lf 10035244966473436872716) (lf 9224281855247157641254) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 7583965257) (lf 3473729) (lf 1157515274120101908)) (node (lf 52228882882575) (lf 14832853197) (lf 3441021) (lf 1157555961688080488)) (node (lf 7583703057) (lf 1153054011731804368) (lf 9298239963929923944478) (lf 1044916484389912596)) (node (lf 16845856947) (lf 140204578889967) (lf 9150666024534118629430) (lf 1099005860212703254))) (node (node (lf 1243022086335823893) (lf 64327403610195) (lf 3342675) (lf 141303753916438)) (node (lf 1351717) (lf 2900074) (lf 9297969744653746339864) (lf 6124985643284297842702)) (node (lf 133603213631667) (lf 68727597867061) (lf 9371927866530652176424) (lf 8560036929110215540756)) (node (lf 4228341791) (lf 3318163) (lf 1144026463994478664) (lf 6567788572444494970906))) (node (node (lf 10330573028833030774804) (lf 16510550226) (lf 3260771) (lf 1157559255659610148)) (node (lf 12215238823) (lf 1621361843598065704) (lf 9371783744745506291740) (lf 6567779558648170446862)) (node (lf 9002857885867424759972) (lf 16577880247) (lf 9371927868729675431980) (lf 1071941381091704854)) (node (lf 2105521) (lf 3424537) (lf 9298239996915272777818) (lf 7748434241857140441124)))) (node (node (node (node (lf 42333143965709) (lf 9224471005331995918372) (lf 42333143965709) (lf 42333143965709)) (lf 5167996941) (lf 3162419) (lf 1157516373229092878)) (node (lf 85837127663781805736280084) (lf 120410684874907) (lf 3408249) (lf 1157562555134066738)) (node (lf 846773498580074636) (lf 1639378441197944876) (lf 9371765731446508404766) (lf 9224317870850037137422)) (node (lf 12416639157) (lf 1135045111048782010) (lf 9372026952319524274228) (lf 1071954575231434774))) (node (node (node (lf 7674638256168252850316) (lf 9224317884044176670758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1974481) (lf 3424585) (lf 1157555956050935828)) (node (lf 87971601793166) (lf 14832738461) (lf 9371630615761105649680) (lf 1157559260625666158)) (node (lf 11879686313) (lf 16846332147) (lf 9297933724652820332584) (lf 6125012668180596998164)) (node (lf 4094074909) (lf 2105473) (lf 9372062982216054931510) (lf 1126030756914511894))) (node (node (lf 14295441557) (lf 64327672045589) (lf 3539291) (lf 945844442769276954)) (node (lf 99517413531813) (lf 1908965) (lf 9298140881439586730008) (lf 8781316789903305113614)) (node (lf 64325255864371) (lf 1675407239156768820) (lf 9298275998224501112872) (lf 8560090972305744085012)) (node (lf 17114325179) (lf 3482023) (lf 1144046255204073544) (lf 8781397861293667696666))) (node (node (lf 32437673631771) (lf 1777877) (lf 3211625) (lf 1125990077601628196)) (node (lf 57727112241189) (lf 909419) (lf 9298239962830412316700) (lf 9002749776382260445198)) (node (lf 9002857885867424645268) (lf 66528305946681) (lf 9298276000423524368428) (lf 909817289648668694)) (node (lf 1736908) (lf 3375389) (lf 9372081016405773746266) (lf 7748542328248197529636)))) (node (node (node (node (lf 112711552868493) (lf 8560090982201348735014) (lf 112711552868493) (lf 112711552868493)) (lf 990906280989769868) (lf 3309875) (lf 1157552657113350158)) (node (lf 6936696433977169445004) (lf 1126020867820241050) (lf 3506553) (lf 1157559258209747018)) (node (lf 12819226791) (lf 1648386740367253610) (lf 8855355976573503766558) (lf 9076870019049658892302)) (node (lf 12416622761) (lf 114852675792889672658288700) (lf 9297996782744185028662) (lf 1071967769371164694))) (node (node (node (lf 1466523) (lf 9002920932959310135346) (lf 1466523) (lf 1466523)) (lf 22683484243) (lf 3162443) (lf 141298250317846)) (node (lf 270367) (lf 8523603999) (lf 9371765723749927010320) (lf 1157562559563251828)) (node (lf 1466419) (lf 16577880275) (lf 9150404808059149271080) (lf 7453223277486374420500)) (node (lf 12685107381) (lf 2105599) (lf 9298140900131284402234) (lf 6567779565245240213530))) (node (node (lf 99516339658901) (lf 14295916693) (lf 3440993) (lf 1157559254988521498)) (node (lf 125356406538405) (lf 1876133) (lf 6641539521041959993372) (lf 945833992576483342)) (node (lf 64324987412501) (lf 9298276040563618513108) (lf 9371765739143089799212) (lf 8781596016378737475604)) (node (lf 17114325167) (lf 3178765) (lf 9298239989218691383372) (lf 7453232293481722200100))) (node (node (lf 1270046982769180699) (lf 67626206978123) (lf 3244399) (lf 1157540564095877158)) (node (lf 128104447402149) (lf 7449960523) (lf 7527046288075924013086) (lf 8560036925811680657422)) (node (lf 65424633258007) (lf 113643749955257345633878072) (lf 9371765743541136310324) (lf 1098968476816801814)) (node (lf 1477237858288402505) (lf 3490077) (lf 9372081032898448162936) (lf 9224281854147646013476))))) (node (node (node (node (node (lf 319503) (lf 9224317882944665042980) (lf 319503) (lf 319503)) (lf 1486246157188956235) (lf 3309861) (lf 1157509776025010188)) (node (lf 14698127515) (lf 67626072694811) (lf 3277173) (lf 1157562554328760358)) (node (lf 1523884) (lf 8389533773) (lf 8855247890182446678046) (lf 8781451897892126474254)) (node (lf 9076653869361651925158) (lf 68727731871803) (lf 8855392017465150701620) (lf 945847186716147734))) (node (node (node (lf 11745239183) (lf 8560199068592405823526) (lf 11745239183) (lf 11745239183)) (lf 1958031) (lf 3350935) (lf 141297176461332)) (node (lf 52228882915343) (lf 6241820701) (lf 3375485) (lf 1157559258746617938)) (node (lf 3288703017) (lf 7584211049) (lf 9298140884738121613342) (lf 801722100888027156)) (node (lf 16845873339) (lf 69827243729007) (lf 9371864823832450269238) (lf 1098993765584617494))) (node (node (node (lf 29139004497941) (lf 9224444009022999085138) (lf 29139004497941) (lf 29139004497941)) (lf 1794259) (lf 3227987) (lf 141302814277654)) (node (lf 1319069) (lf 2105561) (lf 9371657641756916432920) (lf 7748380185467472363532)) (node (lf 12282405043) (lf 9224480056519836713138) (lf 1144006672785145896) (lf 6567788569145960087572)) (node (lf 12684992669) (lf 3219847) (lf 9372062984415078187066) (lf 9002749782979330211866))) (node (node (lf 30238650343447) (lf 1777875) (lf 3162467) (lf 1157540563961659428)) (node (lf 100617059377319) (lf 66527500509225) (lf 9297969746852769595420) (lf 8559982882616152113166)) (node (lf 134702322573461) (lf 69827109511223) (lf 9298077842039919706156) (lf 738675003700232214)) (node (lf 1548473) (lf 3293461) (lf 9298239993616737894484) (lf 9076545771971115532324)))) (node (node (node (node (lf 1376408) (lf 9003083054849314373668) (lf 1376408) (lf 1376408)) (lf 14698520779) (lf 3457321) (lf 1157559254048997388)) (node (lf 981886983952629915) (lf 138003542139091) (lf 3252619) (lf 1157555958064201778)) (node (lf 3020201997) (lf 1639378441600843852) (lf 8855256897381701435422) (lf 8560235084195285319694)) (node (lf 8120639541) (lf 1144052860663513306) (lf 9298140896832749518900) (lf 909824986230177814))) (node (node (node (lf 82209907429036952849072140) (lf 8560235097389424853030) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7583965201) (lf 3506497) (lf 1157522970701611028)) (node (lf 52231030431767) (lf 16980353243) (lf 3506557) (lf 1157559260223012968)) (node (lf 11879702701) (lf 9445818464106941382832) (lf 9372026940224896368670) (lf 1071938082556788756)) (node (lf 138001260109979) (lf 140204310388927) (lf 9298239977124063477814) (lf 1108013059601661974))) (node (node (lf 1243039680132481045) (lf 64327672045651) (lf 3424597) (lf 141304022384662)) (node (lf 160531650773029) (lf 1990885) (lf 9371765728147973521432) (lf 7453151216593801478158)) (node (lf 16308986035) (lf 66528305913909) (lf 9150666016837537234984) (lf 8781397857995132813332)) (node (lf 8523341855) (lf 3350935) (lf 1135023662652096584) (lf 7453232287984164061210))) (node (node (lf 14563877013) (lf 8120901717) (lf 3309923) (lf 1107975676205760545)) (node (lf 1384489) (lf 136355549880548) (lf 1144000075715379228) (lf 7453223274187839537166)) (node (lf 9002857885867424759956) (lf 1144050661371822262) (lf 9150666019036560490540) (lf 1098962979258581014)) (node (lf 2105505) (lf 3473689) (lf 9372026973210245202010) (lf 8560090981101837107236)))) (node (node (node (node (lf 42334217805837) (lf 9224480012531250675748) (lf 42334217805837) (lf 42334217805837)) (lf 14027432139) (lf 3195187) (lf 1157522970298957838)) (node (lf 85837127663781805736280076) (lf 138003407790235) (lf 3424633) (lf 1157540566511796298)) (node (lf 1433647) (lf 1957999) (lf 8043618172535514284062) (lf 8781695092272004923406)) (node (lf 12416639145) (lf 1144052310303523002) (lf 9298276004821570879540) (lf 1098976173398310934))) (node (node (node (lf 1269909) (lf 8781695105466144456742) (lf 1269909) (lf 1269909)) (lf 1712273) (lf 3457353) (lf 1157559254585868308)) (node (lf 104464343359642) (lf 16980353181) (lf 9371648630159615164432) (lf 1157560360137310318)) (node (lf 11879686289) (lf 16443662547) (lf 8855247895680004816936) (lf 8781343814799604269076)) (node (lf 8389107765) (lf 1056895) (lf 9372080996614564446262) (lf 1108019656671526934))) (node (node (lf 12147990677) (lf 102762974726248130400632852) (lf 3318163) (lf 1157540563290570778)) (node (lf 125905692598437) (lf 15638241445) (lf 9298239960631389061144) (lf 738668406630432782)) (node (lf 64325524299827) (lf 1675405039931916340) (lf 9150395803058917769260) (lf 8781559987581718446100)) (node (lf 12819292335) (lf 3514795) (lf 1135043453861691464) (lf 9002758790178584969242))) (node (node (lf 50029859676187) (lf 2040025) (lf 3178861) (lf 1157562554194542628)) (node (lf 10920724719606218145828) (lf 1007723) (lf 9372026939125384740892) (lf 6567788565847425204238)) (node (lf 1499191) (lf 113643749955258445950943320) (lf 9372080991117006307372) (lf 945846087204503574)) (node (lf 1867980) (lf 3391773) (lf 9298276037806919712880) (lf 8560199067492894195748)))) (node (node (node (node (lf 112711552966797) (lf 8781451911086266007590) (lf 112711552966797) (lf 112711552966797)) (lf 1712331) (lf 3326259) (lf 1157555955648282638)) (node (lf 8117414157133615939732) (lf 1126020867820175514) (lf 3187075) (lf 1157560357721391178)) (node (lf 11745419407) (lf 1648379043718709294) (lf 9371864810638310735902) (lf 9224443971639603740686)) (node (lf 12416524441) (lf 139105067049149) (lf 1080963973643829302) (lf 1098989367538040854))) (node (node (node (lf 1728667) (lf 8560235103986494619698) (lf 1728667) (lf 1728667)) (lf 185823505580115) (lf 3244363) (lf 141298384551958)) (node (lf 270365) (lf 106390194915959185433296928) (lf 9371900831738748370960) (lf 1157562559697469558)) (node (lf 168228903354419) (lf 16577880243) (lf 9371765736944066543656) (lf 7748371182666264117268)) (node (lf 12685107373) (lf 2105597) (lf 9371927876426256826426) (lf 7453223280784909303834))) (node (node (lf 117108525703317) (lf 14564368533) (lf 3473761) (lf 1157560354500165658)) (node (lf 125356406571173) (lf 1908841) (lf 9371657643955939688476) (lf 1044913185855029262)) (node (lf 64324987297813) (lf 9298276040563618513076) (lf 9371783753541599313964) (lf 8781695095570539806740)) (node (lf 96718788214909369626001440) (lf 3408145) (lf 9372026965513663807564) (lf 7748380198661611896868))) (node (node (lf 1270064576834273307) (lf 52232909905995) (lf 3285391) (lf 1157552658723962918)) (node (lf 15637749925) (lf 8255266891) (lf 9371720695450234617886) (lf 8781397854696597929998)) (node (lf 65424633159703) (lf 9445854497302812360920) (lf 8043618184630142189620) (lf 1107975676205760534)) (node (lf 180326886998089) (lf 3359007) (lf 141302814277665) (lf 8560235096289913225252))))) (node (node (node (node (node (lf 319511) (lf 9003056033251550101540) (lf 319511) (lf 319511)) (lf 181426532745291) (lf 3326245) (lf 738678858970333196)) (node (lf 12550660251) (lf 67626072629275) (lf 3309941) (lf 1157536166854606898)) (node (lf 1523886) (lf 8389533741) (lf 9297969747952281223198) (lf 9002812826777043746830)) (node (lf 1107989974287311026) (lf 69827243499579) (lf 9298113875234985246772) (lf 1044926379994693654))) (node (node (node (lf 95668115996815) (lf 8781559997477323096102) (lf 95668115996815) (lf 95668115996815)) (lf 130855844003982) (lf 3375425) (lf 1157509776561881108)) (node (lf 52231030431771) (lf 8389369885) (lf 3391869) (lf 1157560358258262098)) (node (lf 3288702993) (lf 7584211025) (lf 9371927861033094037534) (lf 909808493555531796)) (node (lf 12819325107) (lf 69827243663455) (lf 9371900852629469298742) (lf 1126015363751493654))) (node (node (node (lf 46731190542357) (lf 9224444021117626990696) (lf 46731190542357) (lf 46731190542357)) (lf 16309248211) (lf 3277139) (lf 141303216979990)) (node (lf 1319065) (lf 2105553) (lf 7527046284777389129752) (lf 666610811652964366)) (node (lf 12550840499) (lf 2007157) (lf 8855392010868080934952) (lf 7453232284685629177876)) (node (lf 16980091053) (lf 3252619) (lf 9372080998813587701818) (lf 9076536759274302636058))) (node (node (lf 84628054252200188107210772) (lf 2023641) (lf 3195235) (lf 1157552658589745188)) (node (lf 11678318759) (lf 1621361844068098120) (lf 9371765730346996776988) (lf 8781343811501069385742)) (node (lf 134702322458773) (lf 205616728432694) (lf 9371864818334892130348) (lf 801725399422943254)) (node (lf 2105533) (lf 3375385) (lf 9372026969911710318676) (lf 9224119724561060380708)))) (node (node (node (node (lf 1155085) (lf 9224443983734231646244) (lf 1155085) (lf 1155085)) (lf 14631403723) (lf 3522857) (lf 1157562552583929868)) (node (lf 15944730714125) (lf 121510733373595) (lf 3277175) (lf 1157559256599134258)) (node (lf 11068316686594672459788) (lf 1639378441600843820) (lf 9150404802561591132190) (lf 8781596013080202592270)) (node (lf 8120639529) (lf 1144052860663513274) (lf 9150666023434607001652) (lf 945853783786012694))) (node (node (node (lf 10035389090458612408332) (lf 8781596026274342125606) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 12396716465226405969936) (lf 3522881) (lf 1157540562887917588)) (node (lf 86441664369572614550798358) (lf 14832804045) (lf 3359103) (lf 1157560359734657128)) (node (lf 11879702673) (lf 1153054011328954544) (lf 9372080983420424912926) (lf 1098959680723664916)) (node (lf 16845856923) (lf 1153061709118554302) (lf 9372026953419035902006) (lf 1099009158747635734))) (node (node (lf 10537345173) (lf 64327135158293) (lf 3359067) (lf 1157522971104264218)) (node (lf 160532187643941) (lf 1982692) (lf 8855355973274968883224) (lf 7748299121773691174926)) (node (lf 1089973376620331187) (lf 68727329169461) (lf 9298239969427482083368) (lf 9002758786880050085908)) (node (lf 96114251522628260181950494) (lf 3416479) (lf 1117024657037197384) (lf 7748380193164053757978))) (node (node (lf 972878685320454292) (lf 8120901705) (lf 3342691) (lf 1107975676944629796)) (node (lf 26940786663461) (lf 1117024664621449384) (lf 9371864809538799108124) (lf 7748371179367729233934)) (node (lf 9002839869819446395028) (lf 2039929) (lf 9298239971626505338924) (lf 747687700647411734)) (node (lf 9445588753034933305504) (lf 3490073) (lf 9298276025712291807322) (lf 8781451909986754379812)))) (node (node (node (node (lf 1207006484530167821) (lf 7453286337776762372134) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 14832738507) (lf 3227955) (lf 1157536164438687758)) (node (lf 85837127663781805736230924) (lf 1126020867820241098) (lf 3449251) (lf 1157552661139882058)) (node (lf 61026049777679) (lf 69826572574827) (lf 9297996769550045495326) (lf 9003056021156922195982)) (node (lf 12416639129) (lf 2072701) (lf 9372080995515052818484) (lf 945866977925742614))) (node (node (node (lf 1466517) (lf 9003056034351061729318) (lf 1466517) (lf 1466517)) (lf 1728595) (lf 3490121) (lf 1157560354097512468)) (node (lf 855771900802187406) (lf 8523604059) (lf 9371657637358869921808) (lf 1157562559160598638)) (node (lf 16174686381) (lf 16443662515) (lf 819747495990444072) (lf 6125057704176870785044)) (node (lf 4094009373) (lf 1056893) (lf 8855419042361449857082) (lf 1126034055449444374))) (node (node (lf 14295474325) (lf 12544308438262711230484) (lf 3375457) (lf 1157552657918656538)) (node (lf 125906229502117) (lf 2007269) (lf 9372026936926361485336) (lf 801718802353143822)) (node (lf 29140480991253) (lf 1675407238955171892) (lf 9297969755648862617644) (lf 9002920916466635718676)) (node (lf 17114325175) (lf 3547567) (lf 1144052852273938504) (lf 9224119719063502241818))) (node (node (lf 50031738724379) (lf 1777817) (lf 3244397) (lf 1157522971909570598)) (node (lf 10920940896786848227364) (lf 876619) (lf 9372080982320913285148) (lf 7453232281387094294542)) (node (lf 30239992635415) (lf 113643749955258445950812216) (lf 9298276001523035996206) (lf 1044925280483049494)) (node (lf 1867988) (lf 3440925) (lf 9372063014101892137072) (lf 8781559996377811468324)))) (node (node (node (node (lf 112161730035853) (lf 9002812839971183280166) (lf 112161730035853) (lf 112161730035853)) (lf 1958097) (lf 3391797) (lf 1157559254183215118)) (node (lf 8117414157133615939724) (lf 1126020317460381850) (lf 3219847) (lf 1157562556744679498)) (node (lf 16040452263) (lf 16175194287) (lf 8043735266125826129950) (lf 693635708220522516)) (node (lf 1531963) (lf 1153060609606975676) (lf 1116992771199664182) (lf 1126010965704917014))) (node (node (node (lf 1728691) (lf 9003056040948131495986) (lf 1728691) (lf 1728691)) (lf 22683533395) (lf 3293515) (lf 141299189956630)) (node (lf 270361) (lf 1810641) (lf 9372026932528314974224) (lf 8781316788803793485836)) (node (lf 168229171789875) (lf 16846315731) (lf 8043618178033072422952) (lf 8560027921910960783380)) (node (lf 12685107357) (lf 2105593) (lf 9298239979323086733370) (lf 7748371185964799000602))) (node (node (lf 117110136316053) (lf 14832803989) (lf 3490145) (lf 1157562553523453978)) (node (lf 1368103) (lf 66528037642313) (lf 9371720694350722990108) (lf 1071934784021905422)) (node (lf 93091568025198314593337364) (lf 9298276040563618382004) (lf 1144008871808401452) (lf 9003056024455457079316)) (node (lf 1564861) (lf 3440913) (lf 9372062994310682837068) (lf 8560036937906308562980))) (node (node (lf 1270064576834289691) (lf 52232909905947) (lf 3482023) (lf 1157555957258895398)) (node (lf 8560118009301034123428) (lf 7584178221) (lf 6715425577628246376478) (lf 9002758783581515202574)) (node (lf 101717107957927) (lf 2056315) (lf 9297996781644673400884) (lf 1125990074983677974)) (node (lf 1477237858288402505) (lf 3178789) (lf 141303619682337) (lf 8781596025174830497828))))) (node (node (node (node (node (lf 1245328) (lf 9076843009546522525732) (lf 1245328) (lf 1245328)) (lf 1486246157188956235) (lf 3211559) (lf 1157515273583230988)) (node (lf 14698143899) (lf 104576584825608357357961290) (lf 3342709) (lf 1157540564901183538)) (node (lf 1417261) (lf 7583932461) (lf 819741998432305182) (lf 7748542316153569624078)) (node (lf 1107986675685277862) (lf 13946297033705294348346) (lf 9371900851529957670964) (lf 1071947978161569814))) (node (node (node (lf 1187857) (lf 9002920926362240368678) (lf 1187857) (lf 1187857)) (lf 5436448841) (lf 3440961) (lf 738678859507204116)) (node (lf 34636696838159) (lf 14832853205) (lf 3416479) (lf 1157562557281550418)) (node (lf 7583703081) (lf 111225898279995991730552880) (lf 9150666011339979096094) (lf 945837291111366676)) (node (lf 12550824091) (lf 115457138711704186097745982) (lf 9298140897932261146678) (lf 1071984262045827094))) (node (node (lf 46732801155093) (lf 1744981) (lf 3293523) (lf 141303619682326)) (node (lf 1319057) (lf 1153042465383121056) (lf 9371720692151699734552) (lf 6051198666989325418510)) (node (lf 12550856883) (lf 68727597867093) (lf 9298140890235679752232) (lf 7748380189865518874644)) (node (lf 16980091037) (lf 3285391) (lf 1135019264605519944) (lf 9224110711864247484442))) (node (node (lf 10330573028833030774806) (lf 2023635) (lf 3228003) (lf 1157555957124677668)) (node (lf 12215189671) (lf 1621361844068098088) (lf 9297996768450533867548) (lf 6125057700878335901710)) (node (lf 6936804533563976614036) (lf 205617131085878) (lf 8043735273822407524396) (lf 1044919782924828694)) (node (lf 2105529) (lf 3408153) (lf 9372081013107238862932) (lf 7453286336677250744356)))) (node (node (node (node (lf 24740957921293) (lf 9076897052742051069988) (lf 24740957921293) (lf 24740957921293)) (lf 1679437) (lf 3391789) (lf 141296773808142)) (node (lf 85835946946058649289785356) (lf 138003407855819) (lf 3342711) (lf 1157560356110778418)) (node (lf 11611185293) (lf 1639371844128178220) (lf 9297978755151535980574) (lf 9002956941965119864846)) (node (lf 8120639513) (lf 1144052860663316666) (lf 9298239976024551850036) (lf 1044932977064558614))) (node (node (node (lf 9731956877) (lf 9002956955159259398182) (lf 9731956877) (lf 9731956877)) (lf 1712333) (lf 3547567) (lf 1157552657516003348)) (node (lf 855771900802187406) (lf 16980353229) (lf 3383707) (lf 1157562558757945448)) (node (lf 16174686383) (lf 16577896691) (lf 7527046293573482151976) (lf 6051225691885624573972)) (node (lf 9224227824150620029082) (lf 1153061708850118846) (lf 9298276005921082507318) (lf 1108016358136594454))) (node (node (lf 12147957909) (lf 64327403610133) (lf 3440987) (lf 1157536165243994138)) (node (lf 160532187676709) (lf 16443580645) (lf 9371864807339775852568) (lf 8559955861018387841038)) (node (lf 1482805) (lf 1675407239156768852) (lf 9372026945722454507560) (lf 9224119715764967358484)) (node (lf 12819325111) (lf 3449251) (lf 1135039055815114824) (lf 8560036932408750424090))) (node (node (lf 1269787) (lf 8120901657) (lf 3178857) (lf 1157560355171254308)) (node (lf 31338833174565) (lf 136355549880488) (lf 9371927859933582409756) (lf 8781388847497343172622)) (node (lf 9002857884217955877012) (lf 66528440393833) (lf 9372026947921477763116) (lf 801730896981164054)) (node (lf 15369674957) (lf 3293467) (lf 9372063002007264231514) (lf 9002812838871671652388)))) (node (node (node (node (lf 112710479126669) (lf 7748434242956652068902) (lf 112710479126669) (lf 112710479126669)) (lf 13758980237) (lf 3277107) (lf 1157540562485264398)) (node (lf 86322065875085) (lf 990912328639266970) (lf 3473785) (lf 1157555959674814538)) (node (lf 11879702695) (lf 69826572574767) (lf 9371783745845017919518) (lf 9003083042754686468110)) (node (lf 16711622839) (lf 8389615733) (lf 8043618185729653817398) (lf 1044946171204288534))) (node (node (node (lf 1728661) (lf 9003083055948826001446) (lf 1728661) (lf 1728661)) (lf 185823505580115) (lf 3539273) (lf 1157562553120800788)) (node (lf 104464343359630) (lf 6376087583) (lf 9371720687753653223440) (lf 1157560360539963508)) (node (lf 11879653521) (lf 16846348531) (lf 8855256902879259574312) (lf 6567779561946705330196)) (node (lf 8389107741) (lf 1056889) (lf 9150566947541339553850) (lf 6125057707475405668378))) (node (node (lf 14295670933) (lf 16443416787) (lf 3408225) (lf 1157555956453589018)) (node (lf 125355869667493) (lf 16443547813) (lf 9372080980121890029592) (lf 909805195020648462)) (node (lf 64324987412517) (lf 134706483601589) (lf 9150404810258172526636) (lf 9224281845351552991252)) (node (lf 12819226783) (lf 3383707) (lf 9371900864724097204300) (lf 8560090975604278968346))) (node (node (lf 50031738740763) (lf 1794139) (lf 3211631) (lf 1157536166049300518)) (node (lf 11342766245) (lf 8255299691) (lf 8043537107742221467678) (lf 7748380186566983991310)) (node (lf 65424633258023) (lf 113643749955258445145505848) (lf 9372080992216517935150) (lf 1071946878649925654)) (node (lf 15302557900) (lf 3473693) (lf 9372081028500401651824) (lf 9002920925262728740900)))) (node (node (node (node (lf 1171471) (lf 9076599816266155704358) (lf 1171471) (lf 1171471)) (lf 1958091) (lf 3424565) (lf 1157560353694859278)) (node (lf 8117414157133615890572) (lf 8389369947) (lf 3244411) (lf 1157552661676752978)) (node (lf 16040452239) (lf 17114718383) (lf 8855419026968287068190) (lf 738671705165316116)) (node (lf 34638576115739) (lf 1153060609204125884) (lf 1144014369366540342) (lf 1044950569250865174))) (node (node (node (lf 115460667555988) (lf 9224416969833048768562) (lf 115460667555988) (lf 115460667555988)) (lf 14698586323) (lf 3293521) (lf 141300800765974)) (node (lf 270353) (lf 2105565) (lf 9372080975723843518480) (lf 801717702841516044)) (node (lf 168229171806259) (lf 16846315699) (lf 9297996775047603634216) (lf 8781388850795878055956)) (node (lf 16980091067) (lf 2105585) (lf 9372026955618059157562) (lf 8560027925209495666714))) (node (node (lf 117110136348821) (lf 16443416725) (lf 3514795) (lf 1157522971775352868)) (node (lf 30239724216359) (lf 66528037642281) (lf 6862999529118679597084) (lf 1098956382188781582)) (node (lf 93091568025198314593222676) (lf 9298276040562678857908) (lf 8855355984270085161004) (lf 9003083046053221351444)) (node (lf 1564857) (lf 3457297) (lf 9372081008709192351820) (lf 8781397866791225835556))) (node (node (lf 10671595675) (lf 67626072694859) (lf 3506545) (lf 1157559255793827878)) (node (lf 12550791341) (lf 8389484589) (lf 6862999530218191224862) (lf 7748434229762512535566)) (node (lf 135801968418983) (lf 69827377979483) (lf 1135006070465953844) (lf 801731996492808214)) (node (lf 1477237858288402505) (lf 3227941) (lf 1157506477490077708) (lf 9002956954059747770404))))))
set_option maxRecDepth 524288 in
private def p15348 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x146c01780a10c31017e17683bd077217741df85db05a603540f481e70b920b742fd822904da0794088800d0776177c1d881eb03c204e402f8167009e010402b8053000e175c2768643016600bc15181b7095a146c054861880bf03540f281e905a60444006805f077a0ee42ee83bf0bb6172416e86ab0bf6199413683bb0bbe0ec42c080ab0366062c0aa83790c5e124402a83cd09da0fcc45a42ed81aa0ef41dc85dd077e176c0f385c905ba19940f28033007218bc0b3868902aa160206ac3bd077217741df85db01aa0b742e442d387720efc2ed83bb0bbe03ee182856481f30b4c1df83bd01f20bb206ac3bd01aa0b4c1df80fb05d903561de83b90bba0eec2ef83bf0bb60c142b281f305ae035435583490b01111643884450471118e23182c8894f0b2442f8204885300ec130405f877a0ee42ee83bb0bbe079c0f2834506920d1c2c085d702e2010402f805d09da133c05d82a5036e0254137818f081b01a41edc3f3094e0f9a1afc0fb05dd049e1de83b906d503d623e843281570d7c165835c80b70efc1dd83b90b6616b42ac83b9077e16b41dd85b311820ee41de85b100b6132c0c780bd0b3e09b41df85ad045203d4006801b0032139425c8129117e0f6c1ee83df079a0f3c1e883f307d210a422d80ab00cd03d61dc83bd0b620eec2d985a3069215e402d84cb031e0efc2d6859f05ba09b411481e903ca044406480d103fe14ec21b812701ea0f5420645a387720ef42d8805b0996063c1df85ad0b3e0b7413682290762028e1bc849707a210cc0ff405b8b4a0ee41df85ad077a16c42cf82dd04da0eec2d983b103d207942d188c3113e010402e805b0af213940d9818b06f2028c2488111079a032445548c38b4a0ee41de85b1077616cc1a4857900ba227a2d1c3b9077e16b41dd85590b65028e00683b9077e16b41de85b10b3e0b7413683bb0b66028c18184b90032168a44fc2c303d6079c03645a587720efc2d683bd0b62167c16e83bb0b6616941a3889783ea227c16a86aa8a230b540fb40a387760ee42d981b7054a0efc2d6822b025202fc1de85b1076207ac1bc849109260f341e783f307ba1164049802b057601bc051801f016a1442055c3bb077216cc1d881eb03c20a940db82bb0126076c055806f112d22fe0068019097202fc45f48c18606168a45fc22b005922f614286929177124425384a491730b244488462916f0e0c32e48b5854a0252459c88d092122c624d8462813f0afc0f581e5013e00cc04e48af83ca07841c481ae82c30b5c19a81608a5f0b7c29745138142144a456c15b019d228e0ed83771146109a256c4ad012902d60f080b4915710740af4629866e0612196c3bf0659189e314862703d922a6191831a884b10940ed48a7865e0daa452c3d508c1038e071818091470f3c24944ad85760fcc25384568563030c158801b013911761e9845d0575109621284af0959228610582969007200c14087f8913f0b440fa460784be05a2302c6070c0a07b2338c6710ce607b244ec337059902be06080ae855f0abc1cf489b8786110a44cc03d006a1cea44ac1a90209223625383f29117122c24f487f85ae0b32239c49b08e521de1e084730615119623282c88b5707ac0f08087016510ee15f803d00720a6220bc3bb077222521c4c389077e0ee4190811f10ed104e1df83bd05c20b8c2d44405867a0b321e1c48b08750e261dd83b907120e3c1c582cb06620cdc19e833f033a10141e186870d4a21cc445841687870674202888d078621fc347817b82f618f21e1c19d080a078406e81e70306226c11e8239082616ac1e180030442184a2d5c8990d19104e20983c30d320a0432c44138d0a0a0432643c3877e0eec09f8413078612241b38365068e216c18a85aa91371a3c44cc2f110b5225e05985108ab30c142ac44058d161ac43598177027e104c1e184890d660efc1de836506de0bac35443cb87961012446c88b08890e26121888d0712225c13b82cd067e223c345488d84860e2444b827701ba0efc1dd83b903d2079c0f282cb05b20b54168838d01fa06a4345865f02d21a3434482f1064603c4299888d0a99225e1dd83b90d0e225619f81a90719224e10b81f691230f041fe80ce888f114c223488d869a11a6164823b08d219be23d84448713090c15f82970cde0e24446488f85e20f1e1648469078e111411e488d81ba07a40f08105110b0884090466f848609dc1de83bb07720e340ce82cd110a05cc0bb836b0d661a94337888b878e222623488548cdf0ef41dd8417088a04f411d814f048e0d7435b886305b219ba442c88510b5221e2238453083122161e482f10d410f2609f84190792220e223823c91030014320487f82ee21d243ec17710b70b2442d813e90f706041b54879808e18ca43bc003000a183a43ac1750c9121ce0bb813e90e30f1c437c469059121b6431886b819e1044434c49b07f9219e431886590b60b22431c15702790f6624d83d890c30bd4429485f909a10ea42ec159059204f442dc46910b311ec20b4161877a0eec0b0835a90a32144104443d88a610f2330c66101e21a5242bc46710ab0bc41644853840e21461e2843a811b03ac0704015821608440468014878b0f14427c4670591213624584669097001c0178218880f12742034849877e0ee408e8320908f07a40f380e301f9) (q (ReplayFast.packedGroup 6 0x3c0f580b30a5601c42df83bb0bee06dc15283bd0bea0ec416181e5012e06bc1be828f007e01040b285e500ae01442c884d50692062c1378399094a09a40d9c3cd06c212441ba416587760ee41df85f7036e0a941de85f507620d1c13583990952057e1e7844b04a9025e1df83b9058607ac0f38147006a016c036809682bb06dc15283b1057e0d1416a82570b59025e03184d4801f025c1dc83bf009a07940f4800f022215bc0858638801f003c0a1c2d903e9019610c84e500bd003e1dc83bf028601940078591008613540f581e700820b0c0364065877e0ee41de85f50a360bbc321400f828601040648065079a103c1dc83bf058607ac0f380d10ade003c080806d0046001a092c2c3057e079c086c1e502ca05aa007c3bb07720efc2fb81b7009a0b140f581e9006212f400781250219050e0648065079a10741dd83b9077e17dc0db83bd0bea035c2c880570c45035e1a4818b02bd01961dc83bf01760ef42fa83e700ca1354137818f00cd01961dc83bf00ca164416181eb03ce013c03640ad858607ac0f3805100d901961dc83bd077e17d41f3806509aa0b0c0f581e700da0eec1dc83bf0bee0ef42fa8349029e191c02880aa812f01343004065831602ec137804300c901361dd83b9077e17dc1de85f5001a013426a80bd04de063c06b8591012e0f6c04b83b9077e175c295804d09aa02f415f81eb03ca057404d806f0102050c2df84a3010607241eb85eb07f60adc056415d812e0eec1dc83bf0bee0ef42fa80d70b220d24265864682870eec1dc83bf0bee0ef42fa80d70b220d240d983b1010216fc04185eb053e0e0c1cc409787760ee41df85f7077a17d406b85910692175c295804d09aa063c137800d0762079c0f0806300b6050c0c2836106d20dd424883cd07e60a84279815d012e00ec2ef83d4854302f415280430a7505761dc83bd077e17d402684d5031e09bc1d883bb0bee035c2c883490bae14ac031805b03ce07840a1818506c20dd424883cd094a10740d982bf03d6079404d804102ba132c02a86590bca0a841cc837d03420bb219dc073116d035e06b8143828603cc01e855882cb00f413040f3877a0ee40bf833b06d5035e0b2814303ce079407380f3068a0f440b382d7021e035a1e8c3b9077a0efc2fa804d09aa09bc05e83b103ce078402085a481e70ee41df81650a9e050c06e83bd0bea013426a818f04de02f40f381e502d605a402080c900d20fac08783d10ade102c09180f282cb079c0b2814303ca03dc0b441658bfa059430345a5830a0d842d24607877a0eec16a83790acb095c2b283588bfb050c0f381e501ee059a2edc3bd0772229a12bc3bd0776095c19983588baf175c0f581e1007202ca2ebc1e703c2175c2ed81848bbb19a431981550d19176e1dc83bf03c207ac059803300de0d841de85f5009a13540c7826f017a00341dd85f7076201fc01d84f307aa0a940db8345012622cc1ba45d787720efc02684d5077a175c1b5832f06720f54019835a87ab0eec1dc83bf0bee0ef42fa82c3057e079c0f2816b04c20f521edc4f3054a010c29d83db00c9175e161835b0b6700ec134435b83d60784059407f857e07ac0f2807f01350bb60d785be82870ee41df804d09aa07ac0f381e503c216cc2eb85db05da049c0a1816a824f0ef41dd82c303ce078416b81610bba06041ac8241024d0bb62eb83bf077a0eec1dc859105da0b5c2ee835a85db0eec1dc83bf0bee0ef42fa8349057e07ac0f282ec8bb70ee41df804d09aa16cc2eb83bb0bee0ef42fa82bf03d607942ed8591069217f4176c63305da010c01c809b09e517f602685b307720efc26a85d70bb60ef41dd85dd0bbf0b541ad45dd85860cbc19982688bb70efc1dc81eb03ce07940f081670287050c01c805b0166018c29545d7877e0ee40f581e703c200cc01a80b3030214ac031805a8ba3079c0f28169006a05c21eac5e507aa16422d9c63b0b66000c30745c985a20baa2d9c04d092700bc0034427877e0ee419043e9807a05aa1eec0bd00d200b41f4849507b90fb605e849309320f3c1e983dd084e0fb401581db014e01922d8c3bb07720efc2fb83bd0bea0d1c1a485e500ba1642026c00d03d6079c161806d00820eec1dc83bf0bee0ef42fa83b1057e0784019803700a2013c02680b30bca164405584f30a560a841a381b30bfa14ec32c83f900e60f4c2f584ab0b5b0a641be83988b4b063c1ba80690932168e22f83ec8a7706dc04a42ed8d1a19fc0f381e10c8e0604176451b877e0ee428d82dd0a75146e1df83b90a3617421efc3d107bd167e01b8035035e0a5c1c54489893a12221e0c3c107fa032a2c0c3bd07760ee4197836b06b605cc0a785798472221c09d4565865e15661618268824f049c134451183ce07840c044e5877e0eec1dc84e50a2217da2a1c3bd07760cd40b1835a8a770b8c2a7451b85be150a288c3070ae513961df83b909c913b634788750d01139618183090add133e1b0826889970ef41dd805500a602aa25cc25f0a2112b60f381e103090f561a4887880bf017c16881f286f3079c0f2860702cd0bb60ba805a85a7046c07240fb87aa0f8206ac1e901aa0ee41dd85df077e176c0f2811101f5017e06a82d303ca07a408883b9077a17741df85db03d607842e482dd05da195402f8689006a227c32180b3000e) (ReplayFast.packedGroup 6 0xeec1dc81eb058a0b0c15f81e903ce079401384bf00620b640a181f304c200641f480da804f07ac01382c3019100b6137822b025202fc16e802d03fe0f842178436811f07ac0f080b680cb18bc0b8815b0b29013e0908576805704a4115802a80270ee41dd8013068a0ef42fc800f076207ac16181e70baa013c0c7806d09ad013e11482dd04da028a009c01304be013c1de80d707761592027c4b900820d141dd83b9077a17e400781eb03c2003400c801b097e13d4094822b006600dc059852d0ab20cbc03285e706ba09ac02784d7031e0f72032c0370ab20d84007822b025201041dd83b9077a17e41d8805700a2165426b818b036209bc1f6837480270d140098033008200341dd83b907620afc0f581e503c2132c01b8035016601942b984dd036e02ec152809507f20f4c255839906fa06bc14c80d080cb003c1dd83b9060a13d42ac832f07760ee40f081eb0166003c182852d077a17e425c80410026003415f836b02e614440868065011e194a086c3bb077207840f580b3001e0c1429682bf0c9a023e03988a10be101961b081b501760d141d88065011e0fcc1e688490922049416d82cf06e609ac2c0406580e601c41e44013821a016c0f381e1002600e40c2832f00c90436086812785aa095a086c1730bb6156206ac32f0b02091c1ac40b588be0fe2009c1e503c2004c05a81af066a019205ac33100cb0b541664013857e07940f5809d07760ee406a801306b6019432e80b509ea13bc1c184e880cb019427784e900ee136a05ac0d5002604340828103001e0ee416282bf03d607a40f281e104320444110821f016a048407c812500cb019428b80730b75049632b83230ca9043615f81e503d6027400783bb0772017c1068125060604340484125801e0eec1dc830309e904362f880750b89035e0f481e505ae044206ac3bb07720cc41c64013857e0a64199810310fe004a068c3bb077215cc27d85690676156a064c1e700da001a04bc00f077a0ee42e182df0a81019603a80710a490136191800e802707a40f28110802319ec35681770d11003e02683b9077e003c04f84f2801f003c02682c5057e035406b80bb07760ee41df85f7054a06dc04b85e502ba0324049806509aa0ef42fa826f031e06cc0218591009a0b140f581e903ca004400984bd0ade00c408880d105a6049a06bc3bb07720efc2fb82a5036e025c2f2815d00ca13541de85f504de063c0d980430b22010409240d584320352064c0c907720efc1dd85f7054a06dc04b85e502ba019426a83bd0bea09bc0c781b300820b0c15f834503ce010c086859081930fcc1e6849107720efc04b85e500ca13541de85f504de063c1d88375009a003c1df83b9012e17940ae82bf058a086402f809106c20b0c2d940918c9e0844301406582ba003c1dd83b9077e17dc0db82a5017601341de85f5058a0b0c15f81eb03d2079c0f2806d00ba01042c8809107ea0f3c20f80d701920444032415d801e0efc1dc82c3057e07ac0f381e100de02cc295807100e616fc2f5829702ca135412c806c812f003c1dd83b9077e17dc0db82a5077a17d41d882c3057e07ac0f381e1068e09ac04b806f016614ac03985eb05360a5c1be8235073212a41e7844b04a60104022815c812f0ee41de83bf0bea09ac1dd85f7068e06dc15280bb058607ac0f3816309aa01b4020809102be0fd2007c3bb07720efc2fb81b7054a0ef42fa82c303d6079c04b806f001e17940b184d5006601b20b1c26b0176063c0228162801f025c1df83b902ce17ac007829105260efc1dc82c3057e07ac0f381e1087600cc2d5806d04c214ac26a82d500c6016c0c283690599059e1dc83bf03d607840b382b70a56088405b4167812e0eec1dc83bf0bee059c2df8383007209520b3c097034e025c037816700660efc1dc82c303d6079c03681c909a9059e1df83b9058607ac0f381e5008201b426a8043008a16442f2816702d60b5c1ab82cc84ab025c037820107760ee41df85f7036e0a9405d83bd0bea0ec40f381e5051211341eb83f1094602441cc8041068a0d240b5859082bb01b426a40978402003c1df83bb077207ac0f381e1016614ac04b85eb00e6057426a806300b60724021859104aa19741c7838b028218a212ac3bb07720efc2fb81e503c20df41c185bf028206ba0e4c3b9077a0efc2fa818f04de0eec2fb81b7054a06ce05d8163881a02420aec3b9077e07840f580b30a560adc03983bb0bee06dc15280bb0586079c0f2806d008216c4048865907e20f5c226828906fa0e0c2df81af05aa150a04bc3bb07720efc2fb81b7054a02ec16181eb03ce025c0b184d500da01042d880910cb20fe41e984ab02b9058e04b83b9077e078400781eb016614ac1dd85f7077a17d416182bf00c6016c0e481630bca08fc14c826906d20e320b1c18f04de06dc15280bb077a0eec1d881e703c2091c1a380450cb2024431280ab02c60fcc0d981848393003c1dc83bf03c207ac059852b00c60ef42fa826f012e09dc1dd85f7036e0a9405d819d02ca17941a380450cb2024431280ab02c60fd432683cf0792112c129416587720efc0f0800f03d602cc29583bb0bee0ef42fa83b105860afc137818f00c6016c11f826905320d841b4837d059a05941a4859105b205041bc4165836e0a941cc88bb06e9025e1dc83bf03c2))) (q (ReplayFast.packedGroup 6 0x7d41238475052a17b413f886f0d420eb41a786a310920b3407e835701b511d612382fb024e118c1c2834f0d62109c424811f08e319fc001861c88df0bec23683f987f20c42236c20f03e505861798161072e1a64093886f03ea1a4c337824704710586191869705e60b741be82db077a0eec15f82e101ae21bc23183d1075a11cc0fa8247069e1a6409382950bda028c0f9820f0622041c23680db02c2053c09e868488db07a40f3884901f911ae19b826885c30ef41dd80d105c20b742a8446782b60332013c267057e0a54013829688c3212408f84598d06000c31041ab871a0e2c0d5829683670dbc34c409788b2025c05181b288bf0afc0f281e1010206bc01a809a88b70efc1dd853105be15b222cc3bf077a0eec22c80a306fe16f42e082df0a7d11661dd818b08b20b7c2a383810a7911661de83bb0bda0e042db433d85f6129a12bc33d04ad1156110845488af041c06544558c36000432244538002192a226c0eb01e2039433c444b820a03a40f281e10896051c0d7444b87760ee415f81e703c222540c2838b04ce0a5a21fc3bb07720afc0f381e503c2002c2cf8058887718fc0028676886f00143414435910219e2219c865027510c6346864702ea19fa18ac447062910ae1b4842a885f1a941d186a6885b1abc1d186ac862b0c54164442b8586079c0f08185068209a2212c0f101d6039433e435f863e0d7a0ebc1d7015d108e19183f9061d10861b182e6883f0dbc173441d806a1d1a20dc17301cd104e3c880051035103e41680050f411036329865103d9102e0bb813a87fb0dbc1a840bf884a02fa1fdc447076907563a680330fa506261c681d506bd061e0c481df030d0a2e14582c687f311cc23143f585aa07ca1f9c24d04710fc613b820687df05cc07580e687db0dbc1a943eb80021bc21f4c17301d10826140820911360ed21f3c1c506e50f760aa83dc87c709340ac857887c3083c12381f087bb21ac09d43db88ca12241b243d782f2097a1eac2d903ed0f4e1088204876b0a0411e43a786ce08f41d082770725038e0c980e286ef0edc1bb40938176024a05fc3b3074d00a605f802880cf02f40334399876a0e621e8c423083508b6229822c879f114c1f743cd88a60f8a1e2c49508610ebe257844c875b11ec24141cd891607321cfc48b08e90e7624e8470870b126c240437b893611ba164c46b05910aee23082ba86f3116c15d437588ae0aea157c455057508b621f822c83b710ac0ed41cd88420732032c0c700c901660628058805702fc01540c387760aba04dc0c3013500c606380308133030c04c409d8186027205bc0c1016d02ce06080b286570efc1954329877e0ca2036c0c500d90dce1dd839e86bf0ee41d7435d877a0dea058c0c101610d6e1dc83ac86b30eec1ce42b183860ac219dc39507210cd60ed82bb114a10b2193c27f0412226c11e43138592213423c42ed8c9600043104289851219f2171c85b0d0d07260e480ca85a70684179885a85270ef41dc836b02e60a4a150c2f910a101361d1804c853f046c0744293859211ac42d84530146220a148c389004f06b41dd83b9004d0a3e1cb86aa8023003c191801085131a2c0bb86b284a7094c30f426b8002192212fc36f06c9095e1dd83b9051e0e2a12ac47b0919094e001868084530a4c1c441ff8d661a2c0bc864483d70a4c1c541c9859222c41fe41b5836a22f432941b5850609fc32741b3877a0ee400785ef05be15220d8c2bf053600ec14a40c98192028c1dd805b01920e042d3418b877e0eec00785e9070216d20bdc2f7072e21541c3888b08cd059e245847882cb0bec4284163878a127a0afc2f101ad057633e868b02ea19120a1c1430c7613b40bc867481a30efc1de83bb01a104ce1df83bd0266104c2cd82df0b39050e276817702f504ce1df83bd0a6e14e416e8534824b127423b401183ce07840c1801100b5043635b81270d49035e23682c881a317cc2a682e30b9d03261dd805b0b2e0dfc2cc40a3870a0e0c009409184020244142809584221832034c0030ced0196099803080b309d40364027866e0e32009c04f004e003c1dd83b9077a17e42ea82dd00260b0c15f803d006a01941308142804f003c1dd83b9077a17e42ea82dd00260b0c15f805905b2050c01380330851009e00783bb07720ef42fc85d505ba009c0f381e503c201a445781af0cf6046c166862901d101a632a8689004e0eec1dc85c503421abc1c4867b00bb046c082402787760ee41de85f9001e009c027861905ba175202cc0130d5619941dd83b903ce07940b4868902ae1652013c02707760ee41de85f9001e175411482dd04da07f4219847d07d6013c2fd80650082016426b818f00d101661dc83bb012a1654013800f077a17e42ea82dd009e01942fd822904da07f4218849508b20ec40f581e100ba016405b86430bce13d429680a905460aea04ac00f07760ee41de85f90baa0b74027802700ca01042fd80130d5608a413681fd086611f41f5818b069601a42f3805109ad019600986ab0cca0eec1dc81e703ca0192027c3bd077e1722013c3bb07720ef42fc800f076207a40f085d504520b7413681fd086a117c23f80950c32009c25f8009025203dc193867b062604540274027804e07ac16281e900620b640a181f30032015c06d4095877e0ef41af40278026) (q (ReplayFast.packedGroup 6 0x9c06883230bf6015c009832505e20ec413681fd01ea213c0a183c30d5e080c1d2827906f1034602b82d9077e0ef41dd85f30a9a06340c183610b9e03441368377092e03d40e485d905aa04ca0e4c22703f1060e02b802705a2004c16583bb07720344216808981120e2a099c3bf077607bc16880d10306178a02bc2d901a6009c17883bf077a0b4416a81c900ae1a5434c83970d3a04cc34d836f0a9621bc3308255046e19da099c3b907760b2c1c6819d071609dc06983bd06d6099c0b9869302660f2434240578392003c16a802700ae07ac11486b883d70bc41d1837f0d6e099c1e386a280af009c16c82d105aa07240f582f1072e08a4339884f08c6059c1bd88a902260efc1de82c3057e039434180f10a96107c1a383490d761514299826700ae0982114c3b907760b2c1c58277054107ae06982cb07760ee435583970d5e0e340d683890cf6096407241c985aa0b44069802705e20b2c1dd83b906460c0c34a86ab072e1abc1c5827710a5022606982cb07760ee415f824303620a5c044838c83070eec1de83bf0be61aac1a585d10b1d058642c813a82870ee41dd82cb071609dc1788852804f050c35980270d6a034c34b82f5064e0502013c3b90596034c1dd80270715050e16886a901a61a5c17a82cb077e0ef41dd83b905b20b5433386b106de118c1bd814302c20c241cb83030d6a15ac173838d01fe10920b0c0d30d2e0b4417a86a905b2199c231838505aa1ac41fe815b02ae18c401a868a82870b4435480d30d2e0bd442783c305aa1ac41b783bd0776050c35a839705c2174a0a1c0d30d2e0bd416583bb07720fc41c540d385b207940f481430222034c10b800b015a07c2069c21f02c2050c069866701d6060c35a82f3020e07220c1c21f0286041c0b082cb07760ee41c5838d0452105c0ce80ff0cfa1a2c074817301ca04fc07580d308220f043334143843e05841df83bd0776079c0f282d905aa199c358814303061ad420b868b02d2055c2c9858d060a154a0c1c14302c20b5435882d90cce0ef41dd82f3072e213c2b8888b02160a4c10b86088287058416a86b105a21aa416c86670202040c0a182cb077a0ee415f836f0d660dac42381830d6a0e5c22d810b0c12085c167418385960eec1dc81830715058e1a4889082c3050c0b0825f02c60e5c16a86a282c7097c0a1816306460b4434f416382c209ac0f5810705e20c2c10781630525097e0f5810702c20bc412f83230522213c1cf888b06160b5e1078292859f083404482988527040c106819d04ee0e1a148c16104be0c8c007837f111d097e168825e851f044c080425f83d6041c0b082f10206097c00983a30d5a0b2c0ce8293109e1a2444581a7070e0a0c32a425f85e20c14007837f078d07ae0b081eb0286058412f826b05e20b4434f8323061a0e5c35182d70cc6213c231816710d20c6c0658113089909ae1cf885684bf097c0b082f1078e0dfc1fc425f85e2083c1068277078d095e0078303002507ae16882d5035502ae0a78247015506ae007801306460a3a0b0c16104420ee41dd82cb07160bb20b0c161007205840a182bf082e0a620b0c1eb04ee050c16583bb07720afc0b08299071a08a40ce82f108c6035c164837b07a2111c0d582d105e20b24223846306f6095c42d8173047a1a9433c869f0d46039c19180eb083d06ae16781ab04af08f434341ab85e20ef41dd885b027a05cc0a780ab048e08ec35286790d3e039c19180eb0842003a0b0c27705e2050c0b081aa847f1abc16786b883d709dc1788143030606ae1e386a683070ef41dc82cb06d609dc0a183bb071a067420b8173030608840d583c90002185a0d5c0010c25060e32083c90c79058616583bb077207aa0a1c16104ae099c110818308a6088401d825702c2099c0c181e1016e0ee411f83a3001e004c18183970356017c32386590416028429280a30286145a11fc22104ae0584133826b030506ae1338161059e095c11081830746003c19180010c85060e310861f0746003c0098323072e1864167861c82c3087c22a414383ca078401e81ae82831acc13386a082670cfc1dd83b9057e06aa06fc16101be11b434e810f85ea129a06fc0df059a0cdc19f814103ce0784424818302860b6c1df83bd07760b1415f81e903ce16bc2d48133060a0c0c07e85570b42043c10c4237858a089412f8173053d037e06f82370521037e11b81410d2e0c8c1668337109e119434d8167073a122445482e706ca044c07580df01ca19da11bc2f505e21a5a0d9c17907b505060b081b3047e050413b82dd001e08dc0b081b30d3a0a4623684a6846f0eec1dc82cd071e105c1988337033a06b411b83890d0108fe11f80e904b30b14424811b044908fe21582cc846f0dbc1b1885b0d19050616e816103660d3c0b081b308da05020d9c2f505e21a7434b88490cee0b3414883310365050642981610d3a0b740fa824702821a6409382368283091c1de83b9068a0dbc1a4869b066e0dac0a0823788d21a4a0a0c3bf07760ee40f381e5047e09641c78589028205aa0d9c1b30d3505860b0800f05e60d5c1bf839708da07d4237886f0cde091c093823710a61a4a237c8530d310d5e0b082f3069f118c239846d061505860b0834f06060cf21a7c16105f60b741be82db077a0eec15f81e903ce0b8423781070646) (ReplayFast.packedGroup 6 0x1a42006c043001a006c325400d803a0b0c00b801d009e010c35780df001a0efc1de801f0d6a0c8c2e6401f8086212421b401b803a0b0c00bc01f0035003e0ac8432801b003c0068043003a079c0f0801704ce00ec01b803d030a007c35d865d06c611b409380430d2201a431b82f503ce079435c816b02b22174430807709f9007e00e8404802f00742ac889d0ab2005c007806905ea010c0d886a7003e00cc01c808b0c6e1a440ce80d310ba1ae200fc04300d21974140823d00d20bd400e8443078611b41034017802e0eec1dc8021071e020400f4021857e0794041809b006e0a5a00fc2bf03ca026c00e82c3006e006e23582cc802f007415f81e5002e026c04e801f003601540fb401f857e005c14d81e50136010c32e801f008601a400e83bb006e014c01a84cb0d4e036c34886b9050219cc0ab858a803f007c15f80170536079404d80430cba01a418280370996015435386b905020d1c2b3401f857e005c14d81e50136010c32e804300d20efc1dd801f0bd20a0401b86a6803f010c03483bf006e014c26586a70d720a041a48588802f007c01083050612003c01982c303ce01b404f83bf0056005c28c8061099900ae01982c303ce04ca010c09f003a008400d81f280430b0c0f3800f006601b4015809f0042005c003402b803a11b2010c4f900c2131200fc04307760b0c15f81e703ca00cc01d80390c6e1a9c348855901a61ae40b58261003305641268584801f0784059803303c202dc16181e700da0b1415f884b011100360f0801300b6006405b80b3001a06dc010400d858a0afc02f82190066007c006800f00260c14021806907760ee41d8807f0036130407e80bd04de021c042803b045600b401584ef071e018c07d86a704f60aea03fc3b900fe1372010c2c5057e017c10c803300de007c0068013001e010c152809307ee02d41ef84ab00560e641a2834700420ee416182bf085212ea02dc01d015a07d200cc2c5057e017c10c800d001e004c182804307720ec404a80d100b6130c26084c7017206dc152809300320fdc05a888d09620f7c2558129045600ac1cc80a70152076c1b8837480b7000402d40fd89ba00642594063854a13aa02dc0d1012a0b1415f805f043200340078013060a0ee402d84fb09b600640db82a5096a024c01583df07ed016e031805b08560242068c2c5057e017c10c800d001e004c18283b90036005c26384b7005a157204ac043003a025409380d101fa0dbc20286b881fb013c021801d080a1aba068c2670086007420286ba812b010c068809500d2035617a820881a30b0c26740958d4a024419b86a681230074166405f84ae017a021c3bd077e0074175804304ce08d404a810d012a010c048804d01a200744248427023e0b34199847081a3025402181270d6102561cb80430122007403482fb012a0344191834e81a3010c048801d01be08d403482fb02820dbc232886f073a0eb417483fd01d6025c01e868a812f053c00e815701b2199a04ac01d01be099c4248427023e094c1de83bb06de174a048c04304ce1ab404a86ab072e004c1d18090812b049c021c0430d3e01a413f82fb0d3e01a400e885308d2083c04a40918d522124213867b023e0242021c04300d20bec04b80d081a700741de83bb01a903464288068812f01a413f86a1109210d2021c06905f60efc1dd82c303ce025c13f80a3036a0c8c019800f0c5a0dfc2de886f034e2164343808100da13c409e804309a5025e15f837d052a01a417d83bf0776025c191800f031617a4217819d072e1a8c2ed8173028e0b8a04bc06905f60f1a04ac24703ed022600e81f280d3007416282bf00d207cc0fa8219044a00bc056800680d3212421d4027862622a200ec0d3003a009c03482230c2901a601380d3003a2124034401d81120ee416583bb071a00741df83b9004e11841904089803a0efc1dc80270642047c424809508b1007616c837d01a20074013884903d2079c16880fd077e0ee4190811f011219ec048c0030c3102261be8091012d007604483bf0772009c19080ff08be0072068c027109207a40f382d101fa0224068801900110346165802710920344069843f0205024606981b081130ee416583bb0112024204ac1ad07720e241df80270642212408f8611000218ea048c2f5094e044404a809102c9044616c8143012a0b5408882110c15044616a8397042200cc0f081e503ce07a43028111077e0eec0b885ff02b61554183858e828707940f482d90222034c16282bf04320ef41dd81e703c2050c19e86710c1a0bd408582050ac615840b184388287050c19e823e828707940f482d90222034c16282bf0432009c1df83bd03ce078416d833d0ce2183408588490abe158407e852e81a30ef41dc82c303ce078401d803910f609a2013c2d105b2009c0f481e701fa034c16581e501a20964088844b0066034c16282c303ce0894017813380da001a068c0d304b2040202bc68901e610b2013c3bf077a009c17882d900ae03441918133041e0c1c177866505aa1aac0f8824701ae118c1e58385115a0d543178157006a1a22099c02701a20c8c069813305a21a52099c0570026009c068831701a60ef41dd82c5026615d41128023001104ce1df83bd05de015c01380d106460b641dd81330b8e07bc16a88970b9617441a5857e8267)))) (q (q (ReplayFast.packedGroup 6 0xec41d4169826200dc39141658ee600ec3b1416385b21dc209ac0d708660f2c09a41618f0600dc390415d8f3e00dc39440f981f2035a0a7c14f006e00cc3e6414f8e8e00ec398414b85e220920a4c79f00761d9a05ec0bb017a01220a3c72900661d9a0a2c71f006e1dca0a1c73d006e1fea0a0c03b00661cea09dc73d00661efa09ac3ef01e504ce16a82d90ffd04c63c680350e4d04be20e881682531b0401e86be824f0b6416a8778823f0ea41c94099813206f40e18102823b044c008411b826a0cb2088c3e907c5043616c880481ff01bc01f407d80fa0f3c20c40fd875e0a1a07cc3cb01e503de22b810081e70554066407f80fe035a071c27706760d52012c71f006a1dba010c0210236009414f406b87960f4403540df85e22224231885910d201aa06dc2f105e6203206cc3970646163a05bc0b7061d01fe1e5807e81a70684179886681a30f4425040cf872e1612064c20f03e101b6017806c8183041c05cc1a9020501b6249806d0011017e02f80b90181018613f806080bf005c0a2805f020607040b840c1806a017c0b440b9838206e408140b7873e0ffa053c03d006e005a03bc2cb014d01d61b781b280e302dc03884d900ea1402038c07700e102de26f857b00e613fa05ac3a9071502ce17882c8815b0334055c1610801028e1e583d1014502a608e8026814f0ea41b540a381460332034c0cf00d2218a051c0eb083604ea03fc3d100fd027e15382ad04190276083828e8137001436a409784fe0bec234402d805a0d4a04ac0050db1024e15583e6811708bc0454027804e03a2044c26f011102460e980e2811f001c019806d833601b2046c11d0e2d022e15e82c103e607c416a82608113063c1bb407180e21382043c3a306cd02160838102810705c40a64081915a056c16482ff06a901fe0aa806b819e04f4034c107033a040a031c2f108c501861cb804280bf06640c880e680bb0af4112405b84620ca202bc1d903a2041202ac1d906bd014e0df8102809f09c400d404d84fe08ea023c2ad003500ae1178224804b009402e4027820a00960728101039e064c09881bb0031008606380c10236009200fc31d025e0caa00ec06b000d0036006828a803700341634019801a07b200bc16f03c605b2009c2f1088900461788026801b006c04881e903c200840098011001a04840a58104801b08840064011809e007c00c8235012200741a1802b0026005c179800d077a0eec008842d0646213c06b82c9073e222c1e88447008e0e041bf813d015608ea00fc019046a024400e8343002600ac00b802105e60a2406b82c907a2111c00f401d8056004c0108091065e0074358815d0042004c33e801705e6216c23280d7033a101c1e881050276044c0468096803b0244197802b0026005c179801d072e013c0d583810862216a00ec01d077e0ef4175801705e6003402686ab0646118c42784731116011a026c013002e0084179800d03d207842318473009a041c188820f041a09dc110817b02420674082404d8026008400681e903c22214080402b802e00841798091001a00741df83bd0d1600ac197868d072e213c1cf888b05d61a241918047861a0c2c08382d6805700843458013002e00741df83bd0d1e0e8c1758010803300341108013004207a40f281e1024204140d7803b0869004e0488013020a03a40a483690959004e161804d046a09a402682350236023c0488017057e07940f080f3065e004c1cb868d0c3a006401981af0cb20a6432382830342144a00cc017072e08d4179800d003a0b0c15f81e703ca05ac13080190cd21774449860b021622e200cc021008e1ac2009c091065e03cc0268235002e008417983bb05860afc0f381e500261ac400c803300da18cc0b582610056020c02985dd008f011c10783d480a71614264804509c500ae0f38091065e0794079816b0c660084358801705e600341dd820d041e00ac05180470bba1614264857d008a117c2714047803a03e406d86ab020e108a015c5e10b16011c26840198d1a08d400b83bb057e07940f081af0cb20a6414181a10b71004e079804d046a005c179800d057e07940f08013006606bc14c8103041a041c01540138026024419780f3009a08d401083bf07760b0c15f81e703ca05ac13080190d1618ac029824d02b6178c32f832301f2015a00cc2c3057e08d413080210776015400c863080ab00740f481e703ca0784029815902ae189c07b80d880a70b0c15f823504c20efc1dd85850b1e0934191804f0c5d013608d808f0042024400e82c3057e01341b080f3065e0ce40a086a300a600cc13081f480a7005c1cb8687001a0eec15f81e903ce07940f081af081a0a6408181a1041a05ec28a82b100e6139a026c091002e0eec0f381e503c201343528333068200dc01d816b0d6e1a3c31a81af0cb60e5c0ac81a10af9013604780210122005c1dd81e703c2013430d86a1068200ec029864503fe061432b83970142143a026c017003a0efc1de804d0746004c1cb805305d61a7a029c091002e079c0f281e106660d04122803b0d1a191c0c281af02f20322021c355047600b622384848057083c1fc4021843e003200fc3bd077608e4055813a802f013c357800d0442188410f86b505e2007416680d7109e0f440b388a9022604540828683033a03a40b98149027e) (q (ReplayFast.packedGroup 6 0xdc020809302ae088c0328403083201a2032c065000205841fd878080cb1bdc1fd86f4809701540198041029e1f2c024c2f5088a0f84087401d8436013c11081f1042e0854032801d003500a616880290126015401987cf006e20ac3c28157000201ac37c844904420ed44114029800a00a2022c2d102dd00a604e82d10052057406a879705a208840e7402980820274037813905a207ac3d581770156024c168809f0272010404e806f03d61eac0bb83dd021604240ab806b091e121c07680ef020e04040898103033a05dc09e88591112012c128824f08320f3405e83cf082a21bc169800305ea0bf417f830106a20edc022804900ce01f4039807906ce0ddc24b849907be03d4014845c80f3072c05f4073876e0ae405283671145019e1db807300ce0ad41b381cd1145019e1438451089e0ebc07d83c5017600a601481fb04590116022806700f201ec1f282b701f9012e09e8419079a0d4c1aa804b04de0bfc03385a3093221f4044409f812602061f9824d0101027604982d1000a051c0a483f30126055c136409385aa0b440498835000a1ea2049c2d501260154020803703aa20bc04e80d5104d027616a80930f1208840d3409385aa03c4049809d000a027c07c409d85aa00140ed409381e2034c00282d501c21ecc0bb809d01261002070c2670f4502760498409013a0382049c2d50596216412a887306ce06740d083a102061ed41c980930719034e00282d5013e08243cd821f04421eb40e186de813f0bc417a87ad043e1e6a03bc2cb01c608ea02ac05500ed0266015805c80ab02a409c82d505a2015404c8157023e009c08982d500221d7a04cc0990076022c0548021006301741128215042e006c0188275000d02660548099004201760f882710482098404f805c8133015405482d902720b5400b815f0ebe1ccc0108027045e075c11282170416026435e8071033a0a4a056c1c704fd015609a80548147090401581f080ab02a40108139020a02b40aa80a3091e121c22482d105960394037803f02f61e9c13387af00aa0ff4069839504860e2c3d8417b80021c4c13383d70e3103961f981d100021c3401d86e4815b055407480e502e602b2082c2d500421c5c00087ac81bf085400d407f8ea60884368407780ee01fc10f874505ea0b2421e8205041e07c41238241088a1d1a03fc2d500ee1d3416887490e960bc4433819d020901de03b815500fe037c0bd407f829601fa03bc1bb043e1e0410f8182805b093403b836d005a0fca150c27306b90a7e1268012820b0474082415f8146057a14cc2cb05310a6e0ce8489074d0a661d4808f0189015e02b835a817702ec15182ae83d309340f441378d9200d4379405980b2001a018c01b04ea00c409b800a8427084c391429786f60b9a14ac2a911410a4e0ab810b10d90a461788063064621da147c7790ede056438f425d80021e3a109c15502b61e4a05fc3b3017d010e126815b0085084610a821304ca006a00ac43907b200520f4c15903d2102a0f9c24d04760206220844710d202020e2c2d90f79066e1d4832080a70d640e28052825b056417a8432816f0be40858211064602da08fc11f02aa056c41e411f8eba055c3a840c5866e047a023c1f3045e031402340c7818a066a054c0c50151013e062804e804f0314013400d818a003200dc0c500350066062801880cb00c4032812c818b031c062800684b70bd41e940ab82aa02aa05ac3370169066e12d825d003501660cd805884c30fd4130427f85660dca096c12d020107d60fa87c70f7a09fc3dd41f590060a1414187f0834b069408c81048197032c41887cd050a2082065c0cb050609fc3e540cb81961f52057c039015d02b607580ac808f07d40f98271008d02062428080811f023c1c640d1827a03441c3428b8f1e00e43b342898fd600d439e40f7822621a407b427b82f215e2043c2f7010d09e6001878284db01ac224426b80061b32065c281105102de05b80ca813b0274065425f83ee00143d140f38f9a00e440b40ab815603ca118c00502d908ae118822a84b300043c4425780221ea2129c77f006a1c82122c005047f1cac01a87908473206c01a874a846300d401c8730810f21bc12a808682f708c40bd423780021ca2118c0010f0d08ae3a180330f91060e11181828453000c36b42198f1600d439242078e7e00cc3e041b5840e00d40da42078f7200cc39b42038e7200d43f341ff80061c020fec175001d07e63838003104101b6036849283ef1bdc000878283df00143ed41ed80021bb20f5c267007d07a6208838507d905b60b6803500721c720f3c79100721da20f2c76300721dba0f1c78f007a1e7a0f0c78b007a1e520edc76b00661cb20ecc71f00661d8a0e8c76900761e820e7c0030db5072611186d68387045400841c18d9a00d437f41bd833a217206bc0d702970bd40a5406d84ea01b20ddc2f500fd04d60aa82f1026904fe14082a0811f0aac14b407d80fa04fa004c08f001106e600086e8836f000438141b580721cba0d8c0010e0106be00086e4835b000437141ab80021b9a0d3c0010df9066600086ee831f0004363418d800a1eda0c5c0050e69061600086ea8307000437a417b84421bea0b8c0050fc1013e04f804e82df088436741698ee600f43b74131826200f40b4416d8e4600cc3b2416b8fae) (ReplayFast.packedGroup 6 0x5cc0bc80e7100e03ac025832300c6004c1a58296802f001c00282f100060b4416c83e3002e201c335866d0e82012c19180b300c6004c019815302a20d2c1a6885b088e0dec239824b04921f141868291033e08f417382e504fa048c1138334802f11140d9834b0865001616c8007000600840cc400385a2016c00382d505b200a400187df040e202c3e0817500760f8c3fe400385e2001401782210436011402780030272001c16a82d105b21f843db87dd006600ec19180170e6a1f6c0ac824d0b050016178800705aa0b6400287e10f6e00cc01d88890e6a1f6c33783ad02b22174126804d033a01dc3f24045800e0b5416c86f10dc21b9c0198175001e1b1a017c00705aa0b643ec87f70f7605d4019800f0e71005600382d9002a1bba014c2d1000e0b6416a8001000a1f843ef87dd0dce0bc411087d9005201d413387e28053001c16c80d503dd005611087f4800f001c1118015015200a402e8007002a02a4014800100061dfa00ec2cb112a06a418f808f072500560038223043e02a400a803d006a00a400e826b025d007600e803d03f200f40fb803d05a200bc001870a805f03c4233886905ea118a00ec03d05aa097a00ac007043e02a416a8015010201244138007043e088c0028228802b00d401480150092001410c40158e8a03541154007803a00d40038015005200bc002800302da08fc362813f04420862017c02f000e03c400a82d5000a015c02287ac803b00bc00380f1002a0074029805788ce100c22383f280a7014c017800701e20112029c00700520912022c06301ee004200ec2d50052210400e8007002a000c3828221027e20e200ec00700520b5400e80050f250076003801d005200140f3401d805e001c078802900c621a42338230800f0054003802905aa007411580450072206c14f881c808b1f4c14f87d0803b00bc00a800700520b54022881b103a04fc178806306462054427886902ce0c6c0898101020e00744568742808b005400380450296014c104882480a70b540038015008a014c01a806f046a04fc031874510d207cc45680c10195014e41b813f104d011600382d50442011412c86fc808b0b54003822100aa014c03780b1006a00bc168805b005201141298239026e1d3c19180a1072e14a2022c081002900be00a800700520b54168802f103220cc41a803505e2010c3a4402f805e015c1108015000e0b4401481ff00aa011402c82f105e6211202cc2d505a2000c0218714808b0b44022875b022a01e202bc22100520b4401a81fe805f0b4401780050f2d010e1268444805f0bd400a802905a20824002828a802b001c01482d1005e00f400a805710550056017803d006a010c1108007005201643a380f3104201b4361801504b50166021802f006a00f4003840f01e20884014800503c202dc0368128805f001c0148413000e00a4168802f1032015e00281e2805f001c014802f102e00143c6402f8086001c168805b00520b5416c8037014e00bc40e87430646056c1338263103e0d741b7858c805f03c416a82d9014e00dc110802906460014109878b0a6602dc02c802f0251010e00380290086015c02ec09b0de5015e01e80950ded010e00382d100b60b54021806700a6015c01e800104f1015e01482d505a20b6402e803b006e029c0588065107a05ac08f878f00ae20fa032c2d505b201740538037007600a40324067800e010c168805b00520b5416c805500ba00ec01b80a70162019c032c06500062072033c02905a20972032c02900061d0c3e480670efd01760148003102d015616a82d9059600d444a80b9035204ac09081dd03be074c04140438086000c4164043805200f4001881a800f0b5416582d900be009c08b8119000e00640298021015e00d402e805505a2016c014804300ca01a4386870b03821c440ad80d880d30b4402d802900d601a401482d102b600040f180d90f4901ae3ac87a11086056c02bc0a1072e1412021c2d505960b6402f8027022e0464003801900a6017401a808b004202bc02a811305a2016c035804f00ae010c039807b00021caa03dc2d500021eb43d8815b049a033a039c2d505a201e4039800104ad01e600882368087080408982d100b60b54021807900e60044022407980221c52039c15b049a0fcc2c183150b0d010e16a807f011a010c38d406b80de0b5414e806b00f201cc000808d0e36056c1cb82830b1501ce3d680730f62056c14083970b1501e609f82d500e6000414f870880e71e743cd8043872e0a0c021406b85aa01ac09f86cb0eae1d5439280a105060e5c291406b8ea61cac3b086d10ebe0a041cb80a10a4501a60008130800f0084003805d01fe015202ec021006e01a410d805d04c6037a034c0210145019e19180a102b6140a032c2d50f4600043874019817206a40a6817d02fe062400c839b07cd0156010802900aa019403381b703cd019e08e802680cb015401381130052004401c8021035e079a02ac02905a20a2c01081ad05a20a2c01080390361014610d80c7042207c2014c02901ba015401080a9000f0074003404b85e210cc0b9802b823a03a2003c02b044a07c41198051000d00a602580930052055c078800500060334434806308c60bd4032821f04421b72032c1c90f31012e049815700aa012c035801d01ad012e10f804b00aa))) (q (q (ReplayFast.packedGroup 5 0x14100821f0442001c16a82d90002005414f86f0800b001c16a82d90002001410487f6800b001c16c82090dd6088c14f87f48007000c111800705aa0b641f5800b05ea001401b803b000e0b640048023003e07f43db401f800a00dc00582f50012008c0ac803b01620b5416c80a7000e0b44165824304ce00ac00f81bd00e202b41c8402b85ea06841cb828501a1007e40480751025002e16c8003043e001c0c240058006087c00382d505b2001401980090016007c3ec87f70e7205d41f1401f800e000c10f80050012002c01982d505b2008c00f81708047001c16c818a803f0bd40ac824d00c207f40ac824d04f60b643f187e5001e005e0b9802c8017001c16c87db02661fc40a081750259001600180a905b2001c0028003043e002c05086ed01aa1baa005c00705b20632002c003043a0b440048005003e046c08040098152000a002c005027200fc0588003043e087400382d505a20b640048321018e002c0cd80170272061c00382d9007e000c020821f05a209a428382730a1a0b740a187f301aa1efa005c139053a07d40d580230a3a05d41d585090302065c0c881930a42140427b82df06960432004c1390162000c10f800705b2002414e81f5035605d4284809103a606040ca800a804704e40c380170a11002609c803f0006087416a82cb063e031c004838b072606fc06181f0800b04e401f80b10006087c10e800705aa0b6400280c70152008c14c81a303e2030c14a80b4804704e40c3850b002f05d40bc87e280130a540f84005853a07d428f4003800e0b5416882d900b6000c0028009002e0c8c0118221005e00a40a080b1005600dc02881c50dda2004050836f0542149a015c0230442000c0028017005e00a4015402f800e0b5416c83ea80470b5416c8007005e002401187fe805f001400b80090006001c16c8029005600dc01081ec8057001c16c80030042063a014c1590095005e004800705a20b640a187fb002e008e05180210005005e0208221043600c2004c0050006001c16882d9046a005c1328029002600ac09d87bf0082022c0048211041a0a3400d400985b2001c1688003000a005c0148013005604ec02087bf04ca002404c8023022100ae0018005002e00a40098139000e08d417882d105b201bc01f805104121fca009c04b00260d3412380c9052100a600382d505a204340598447005605cc11e800705e20b4416a810d08ca0494031847306460b64165885b033a00a44088383010a0c32014c27706460bc41c983a10631005e003800505e20b5416c82cb002e203c0598179010e119442d84470536204200bc017000e001400182d105b2) (ReplayFast.packedGroup 4 0x79400281688013000c000800705aa0b64054800905ea002c3bc81650eda056412681e9012e003c3bd80170ef9002e00482f5015204e410e80030082000400382d505b2002c3b9876d051e049c131802b001e21743be8177033a0034062877a80170354004c21f0002001c0b140038002001c16c814503b2000c3bb821f000b03543b8400380020b640038145004a0b543bc81d905a21dd4009813f0eda1dc411081c30da5000600382d900060014000800b040608840dc8003000e001400082d90016080c110800905a20a2401a873f0d8e00440e18113004e1cd2005c00905b2000c0038005000206d40058035113204fc39f400b80120b640018007000a00040da87ed0e6e04fc01b87e880130b640018007000a00040da821f0406002439b803701aa1fa2004c003000e001400082d9043e080c0da820911310016001800705b20bd4004821f000a00f43f3400985ea0bc4001800705aa0b6416580db0fda1fd4110889500aa045c0d2805f0031001617a82f30006001c16c821f0fce1fe401c801c8003001c16a82d90002001401c803d0f86010c3de400585b2001c16a80030fde00043dc803b00861fa2000c0410006001c16c806f000200fc131824103e2083c117801b042a129c3f34001800a001c16c803d00021bb401081ee800b)) (q (ReplayFast.packedGroup 2 0x400382d9001205a4001829f024d0026000800705b200243b9800505e2001c00082d90006049c00780290eda05dc133877a800b0014000800705b21dda004c0050006010400382d9046a022c00482f105ea1fd411080308013000c0218001000e049a002c001000e0b4416c8775043e000400382d90012) (ReplayFast.packedGroup 0 0x2382d905a2001c0008775000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15348 : (runProg 6 (evenMask 217) (s15348,get4 s15348 0) p15348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h98 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u100 := (R u99 (R u98 (R u68 Z1848 68) 98) 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u103 := (R (R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100) u115 115)
  have u107 := (R (R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100) u115 115)
  have u39 := (R u103 Z1977 103)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u112 (R u107 (R u103 Z2432 103) 107) 112)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have good : Claims4 f s15348 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z7550,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1871,Z3493,(R Z6040 u75 75)⟩,⟨(R u73 Z650 73),Z2313,Z3842,Z6444⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u54 Z2744 54),Z5242,Z7122⟩,⟨(R Z1407 u75 75),Z3109,Z5624,(R Z7324 u75 75)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z7605,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u103 (R u99 Z2016 99) 103),Z3609,Z6168⟩,⟨Z735,(R u48 Z2360 48),Z3872,Z6640⟩,⟨Z1199,(R (R Z2835 u115 115) u117 117),Z5304,(R Z7175 u75 75)⟩,⟨Z1485,Z3211,Z5677,(R Z7379 u75 75)⟩⟩,⟨⟨⟨Z459,Z7727,Z459,Z459⟩,(R u107 (R u73 Z2113 73) 107),Z3697,(R Z6268 u75 75)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2481 112),Z4920,(R Z6925 u75 75)⟩,⟨Z1281,(R u113 Z2939 113),Z5372,Z7213⟩,⟨(R u96 Z1556 96),Z3318,Z5750,Z7407⟩⟩,⟨⟨(R u3 Z517 3),Z2185,Z3764,Z6372⟩,⟨(R (R Z958 u17 17) u51 51),Z2647,Z5122,Z7068⟩,⟨Z1342,Z2999,Z5478,Z7289⟩,⟨(R u96 Z1647 96),Z3399,Z5845,Z7498⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100),Z7556,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100)⟩,(R (R (R Z1897 u5 5) u33 33) u39 39),Z3503,Z6088⟩,⟨(R u73 Z663 73),Z2319,Z3852,Z6512⟩,⟨(R u54 Z1113 54),(R u54 Z2754 54),Z5253,Z7149⟩,⟨(R Z1412 u75 75),Z3150,Z5643,(R Z7329 u75 75)⟩⟩,⟨⟨⟨(R Z374 u4 4),Z7611,(R Z374 u4 4),(R Z374 u4 4)⟩,(R u48 Z2047 48),Z3617,Z6180⟩,⟨Z742,(R u112 Z2376 112),Z3876,Z6660⟩,⟨(R u32 Z1221 32),(R Z2887 u118 118),Z5308,(R Z7182 u75 75)⟩,⟨(R u85 Z1510 85),Z3248,Z5702,(R Z7385 u75 75)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z2139,Z3706,(R Z6288 u75 75)⟩,⟨Z883,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4989,Z7040⟩,⟨Z1293,Z2959,Z5411,Z7221⟩,⟨(R u32 Z1575 32),Z3326,(R Z5760 u100 100),Z7412⟩⟩,⟨⟨(R Z591 u4 4),(R (R u107 (R Z2238 u75 75) 107) u111 111),Z3771,Z6392⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z2652 u50 50) u51 51),Z5147,Z7084⟩,⟨Z1355,(R u107 Z3041 107),Z5502,(R Z7303 u75 75)⟩,⟨(R u96 Z1656 96),Z3434,Z5864,Z7515⟩⟩⟩,⟨⟨⟨⟨Z262,Z7565,Z262,Z262⟩,(R u54 Z1934 54),Z3553,Z6120⟩,⟨Z694,Z2339,Z3859,Z6532⟩,⟨(R Z1147 u118 118),(R u54 (R Z2759 u50 50) 54),Z5257,Z7157⟩,⟨(R u96 Z1440 96),(R Z3156 u117 117),Z5649,(R Z7349 u75 75)⟩⟩,⟨⟨⟨Z403,Z7617,Z403,Z403⟩,(R u112 (R u103 Z2064 103) 112),Z3654,Z6220⟩,⟨(R (R Z772 u75 75) u111 111),(R u112 Z2389 112),Z4750,Z6692⟩,⟨(R u96 Z1238 96),(R u113 Z2924 113),Z5325,Z7189⟩,⟨(R u32 Z1531 32),Z3264,Z5706,(R Z7394 u75 75)⟩⟩,⟨⟨(R u73 Z489 73),Z2155,Z3741,Z6322⟩,⟨Z920,(R u113 (R u98 Z2551 98) 113),Z5049,Z7049⟩,⟨Z1311,(R (R Z2968 u50 50) u57 57),Z5415,Z7242⟩,⟨(R u96 Z1602 96),Z3335,(R Z5785 u100 100),Z7419⟩⟩,⟨⟨Z621,(R u112 (R u107 Z2269 107) 112),Z3794,Z6398⟩,⟨Z993,(R u54 (R u49 Z2682 49) 54),Z5188,Z7092⟩,⟨Z1359,Z3068,Z5506,(R Z7312 u75 75)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z3451,Z5868,Z7539⟩⟩⟩,⟨⟨⟨⟨Z289,Z7582,Z289,Z289⟩,(R Z1974 u118 118),Z3560,Z6148⟩,⟨Z718,(R Z2344 u111 111),Z3863,Z6620⟩,⟨(R u85 Z1185 85),(R (R Z2808 u39 39) u51 51),Z5281,Z7168⟩,⟨(R u96 Z1450 96),Z3181,Z5661,(R Z7373 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z7709,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z3661,(R Z6240 u75 75)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2411 48),Z4848,Z6708⟩,⟨Z1254,(R u113 Z2933 113),Z5360,Z7207⟩,⟨(R u96 Z1546 96),(R u112 (R u96 Z3300 96) 112),Z5745,Z7400⟩⟩,⟨⟨Z497,(R u98 Z2171 98),Z3760,Z6340⟩,⟨(R (R Z933 u66 66) u81 81),(R u113 (R u98 Z2558 98) 113),Z5060,(R Z7061 u75 75)⟩,⟨Z1317,Z2993,Z5453,Z7274⟩,⟨(R u96 Z1607 96),Z3372,Z5812,Z7493⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z2303,Z3821,Z6424⟩,⟨Z1019,(R u49 Z2693 49),Z5213,Z7101⟩,⟨Z1376,Z3078,Z5597,(R Z7317 u75 75)⟩,⟨(R (R Z1839 u34 34) u35 35),Z3456,Z5872,Z7545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z7551,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R (R Z1892 u33 33) u39 39),Z3495,Z6044⟩,⟨(R u73 Z651 73),Z2314,Z3847,Z6448⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u54 Z2748 54),Z5243,Z7124⟩,⟨Z1408,Z3115,Z5634,(R Z7325 u75 75)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z7606,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u103 (R u99 Z2022 99) 103),Z3613,(R Z6172 u75 75)⟩,⟨Z739,(R u48 Z2361 48),Z3873,Z6644⟩,⟨(R u32 Z1212 32),(R u54 Z2841 54),Z5305,(R Z7177 u75 75)⟩,⟨(R u85 Z1501 85),Z3222,Z5679,(R Z7380 u75 75)⟩⟩,⟨⟨⟨Z471,Z7829,Z471,Z471⟩,(R u107 (R u73 Z2122 73) 107),Z3701,(R Z6272 u75 75)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2482 112),Z4936,Z6964⟩,⟨(R u73 Z1283 73),Z2942,(R Z5381 u100 100),Z7216⟩,⟨(R u96 Z1559 96),Z3320,Z5751,Z7408⟩⟩,⟨⟨Z518,(R u107 (R u99 Z2217 99) 107),Z3765,Z6376⟩,⟨Z967,Z2648,Z5125,Z7076⟩,⟨Z1343,Z3006,Z5479,(R Z7293 u75 75)⟩,⟨(R u96 Z1648 96),Z3418,Z5848,Z7499⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100),Z7561,(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100)⟩,(R u103 Z1899 103),Z3512,Z6092⟩,⟨(R Z668 u69 69),Z2327,Z3854,Z6520⟩,⟨(R u54 Z1114 54),(R u54 (R Z2755 u50 50) 54),Z5254,Z7152⟩,⟨(R u32 Z1426 32),(R Z3152 u117 117),Z5645,(R Z7345 u75 75)⟩⟩,⟨⟨⟨Z377,Z7612,Z377,Z377⟩,(R u48 Z2050 48),Z3618,Z6192⟩,⟨Z743,(R u112 Z2377 112),Z3878,Z6664⟩,⟨(R u96 Z1229 96),Z2891,Z5309,(R Z7184 u75 75)⟩,⟨Z1511,Z3255,Z5703,(R Z7386 u75 75)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z2142,Z3710,(R Z6292 u75 75)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u113 Z2508 113),Z5001,Z7045⟩,⟨(R u73 Z1299 73),Z2962,Z5412,Z7223⟩,⟨(R u32 Z1582 32),Z3328,(R Z5772 u100 100),Z7415⟩⟩,⟨⟨(R u68 Z606 68),(R u48 Z2254 48),Z3773,Z6393⟩,⟨Z989,(R (R Z2675 u100 100) u115 115),(R Z5156 u100 100),Z7087⟩,⟨Z1356,(R Z3047 u115 115),Z5503,(R Z7304 u75 75)⟩,⟨(R u96 Z1657 96),Z3436,Z5865,Z7516⟩⟩⟩,⟨⟨⟨⟨Z267,Z7566,Z267,Z267⟩,(R u98 Z1951 98),Z3555,Z6128⟩,⟨Z695,Z2341,Z3860,Z6604⟩,⟨Z1148,Z2787,Z5263,Z7159⟩,⟨(R u96 Z1444 96),(R Z3157 u117 117),Z5650,(R Z7350 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z7619,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u112 (R u103 Z2065 103) 112),Z3656,Z6224⟩,⟨(R (R Z773 u75 75) u111 111),(R u112 Z2390 112),Z4767,Z6696⟩,⟨(R u96 Z1241 96),(R u113 Z2927 113),Z5348,Z7198⟩,⟨(R u32 Z1532 32),(R u48 (R u32 Z3274 32) 48),Z5707,(R Z7395 u75 75)⟩⟩,⟨⟨(R u73 Z491 73),Z2159,Z3756,Z6324⟩,⟨Z922,(R u113 Z2552 113),Z5052,(R Z7054 u75 75)⟩,⟨Z1314,(R (R Z2970 u50 50) u57 57),Z5440,Z7268⟩,⟨(R u96 Z1603 96),Z3337,(R Z5786 u100 100),Z7420⟩⟩,⟨⟨Z622,(R u112 (R u107 Z2274 107) 112),Z3810,Z6400⟩,⟨(R Z1010 u4 4),(R u54 (R u49 Z2686 49) 54),Z5189,Z7096⟩,⟨Z1360,Z3073,Z5508,(R Z7313 u75 75)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z3452,Z5869,Z7540⟩⟩⟩,⟨⟨⟨⟨Z293,Z7584,Z293,Z293⟩,(R u103 (R u99 Z2004 99) 103),Z3561,Z6156⟩,⟨Z720,(R Z2345 u111 111),Z3866,Z6624⟩,⟨(R u85 Z1186 85),(R (R Z2810 u39 39) u51 51),Z5284,Z7169⟩,⟨(R u96 Z1456 96),Z3194,(R Z5668 u100 100),(R Z7374 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z7712,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3665,(R Z6244 u75 75)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2471 48),Z4888,Z6712⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u113 Z2934 113),Z5362,Z7208⟩,⟨(R u96 Z1547 96),(R u112 (R u96 Z3306 96) 112),Z5746,Z7403⟩⟩,⟨⟨Z498,(R u98 Z2177 98),Z3761,Z6344⟩,⟨(R (R Z934 u66 66) u81 81),Z2628,Z5072,(R Z7062 u75 75)⟩,⟨Z1327,Z2994,Z5463,Z7279⟩,⟨(R u32 Z1642 32),Z3393,Z5813,Z7494⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z2306,Z3823,Z6428⟩,⟨(R u68 Z1031 68),(R u49 Z2698 49),Z5221,Z7103⟩,⟨Z1380,Z3099,Z5603,(R Z7318 u75 75)⟩,⟨(R (R (R Z1842 u4 4) u34 34) u35 35),Z3460,Z5930,Z7546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z7554,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R (R (R Z1894 u5 5) u33 33) u39 39),Z3496,Z6046⟩,⟨(R u73 Z656 73),Z2315,Z3848,Z6504⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u54 Z2749 54),Z5245,Z7125⟩,⟨(R Z1409 u75 75),Z3121,Z5636,(R Z7326 u75 75)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7608,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R u103 Z2027 103) u111 111),Z3614,Z6176⟩,⟨Z740,(R u48 Z2364 48),Z3874,Z6648⟩,⟨(R u32 Z1215 32),(R u54 Z2843 54),Z5306,(R Z7180 u75 75)⟩,⟨(R u85 Z1503 85),Z3225,Z5692,(R Z7382 u75 75)⟩⟩,⟨⟨⟨Z472,Z7839,Z472,Z472⟩,(R u73 Z2128 73),Z3703,(R Z6280 u75 75)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2484 112),Z4957,(R Z7037 u75 75)⟩,⟨(R u73 Z1286 73),Z2946,Z5399,Z7219⟩,⟨(R u96 Z1560 96),Z3322,Z5752,Z7409⟩⟩,⟨⟨Z588,(R u107 (R u99 Z2223 99) 107),Z3767,Z6380⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z2649 u50 50) u51 51),Z5137,Z7078⟩,⟨Z1353,(R (R (R Z3023 u43 43) u51 51) u57 57),Z5480,(R Z7296 u75 75)⟩,⟨(R u96 Z1651 96),Z3432,Z5849,Z7500⟩⟩⟩,⟨⟨⟨⟨Z247,Z7563,Z247,Z247⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3515,Z6100⟩,⟨Z676,Z2330,Z3855,Z6524⟩,⟨(R Z1116 u21 21),(R u54 (R Z2756 u50 50) 54),Z5255,Z7154⟩,⟨(R u32 Z1431 32),(R Z3153 u117 117),Z5647,(R Z7346 u75 75)⟩⟩,⟨⟨⟨(R Z379 u4 4),Z7614,(R Z379 u4 4),(R Z379 u4 4)⟩,(R Z2053 u39 39),Z3619,Z6208⟩,⟨Z747,(R u112 Z2385 112),Z3880,Z6668⟩,⟨(R u96 Z1235 96),(R Z2892 u118 118),Z5312,(R Z7185 u75 75)⟩,⟨(R u85 Z1512 85),(R Z3261 u111 111),Z5704,(R Z7392 u75 75)⟩⟩,⟨⟨(R u73 Z486 73),Z2146,Z3733,Z6308⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z5025,Z7046⟩,⟨(R Z1302 u81 81),Z2965,Z5413,Z7224⟩,⟨Z1598,Z3331,(R Z5783 u100 100),Z7416⟩⟩,⟨⟨(R Z614 u75 75),(R u48 Z2259 48),Z3774,Z6395⟩,⟨Z990,(R Z2676 u115 115),Z5164,Z7088⟩,⟨Z1357,Z3052,Z5504,(R Z7307 u75 75)⟩,⟨(R u96 Z1658 96),Z3437,Z5866,Z7518⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7580,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u98 Z1955 98),Z3557,Z6140⟩,⟨Z697,(R Z2342 u111 111),Z3861,Z6608⟩,⟨Z1167,Z2789,Z5266,Z7160⟩,⟨(R u96 Z1445 96),Z3158,Z5652,(R Z7370 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z7620,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z2083,Z3658,Z6228⟩,⟨(R Z774 u111 111),(R u48 Z2404 48),Z4783,Z6700⟩,⟨(R u96 Z1242 96),(R u113 Z2928 113),(R Z5353 u100 100),Z7202⟩,⟨(R u32 Z1533 32),(R u48 (R u32 Z3280 32) 48),Z5743,(R Z7396 u75 75)⟩⟩,⟨⟨(R u73 Z492 73),(R Z2162 u34 34),Z3758,Z6328⟩,⟨Z927,(R u113 (R u98 Z2556 98) 113),Z5053,(R Z7057 u75 75)⟩,⟨Z1315,(R (R Z2971 u50 50) u57 57),Z5441,Z7269⟩,⟨(R u96 Z1605 96),Z3339,(R Z5788 u100 100),Z7422⟩⟩,⟨⟨Z628,(R u112 (R u107 Z2275 107) 112),Z3813,Z6408⟩,⟨(R Z1015 u4 4),(R u54 (R u49 Z2687 49) 54),Z5192,Z7099⟩,⟨Z1374,Z3075,Z5584,(R Z7314 u75 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z3454,Z5870,Z7542⟩⟩⟩,⟨⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7585,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u103 (R u99 Z2009 99) 103),Z3564,Z6160⟩,⟨Z721,(R Z2347 u111 111),Z3868,Z6628⟩,⟨(R u85 Z1187 85),(R u103 Z2823 103),Z5293,(R Z7173 u75 75)⟩,⟨Z1466,(R Z3206 u118 118),(R Z5669 u100 100),(R Z7376 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z7720,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z3668,(R Z6252 u75 75)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2478 112),Z4900,Z6913⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u113 Z2936 113),Z5368,Z7209⟩,⟨(R u96 Z1548 96),(R u112 (R u96 Z3309 96) 112),Z5748,Z7404⟩⟩,⟨⟨Z501,(R u98 Z2180 98),Z3762,Z6348⟩,⟨Z936,Z2645,Z5101,(R Z7064 u75 75)⟩,⟨Z1330,Z2995,(R Z5472 u100 100),Z7280⟩,⟨(R u96 Z1643 96),Z3394,Z5815,Z7495⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z2308,Z3830,Z6436⟩,⟨Z1037,(R u54 Z2738 54),Z5235,Z7104⟩,⟨Z1388,Z3105,Z5606,(R Z7319 u75 75)⟩,⟨(R (R Z1843 u4 4) u35 35),Z3488,Z5942,Z7548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100),Z7555,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100)⟩,(R (R Z1896 u5 5) u33 33),Z3500,Z6048⟩,⟨(R u73 Z657 73),Z2316,Z3849,Z6508⟩,⟨Z1095,(R u54 Z2750 54),(R Z5248 u100 100),Z7145⟩,⟨(R Z1410 u75 75),(R Z3130 u57 57),Z5637,(R Z7328 u75 75)⟩⟩,⟨⟨⟨Z353,Z7609,Z353,Z353⟩,(R u48 Z2041 48),Z3616,Z6178⟩,⟨Z741,(R u112 Z2375 112),Z3875,Z6652⟩,⟨(R u32 Z1219 32),Z2865,Z5307,(R Z7181 u75 75)⟩,⟨(R u85 Z1509 85),Z3235,Z5700,(R Z7384 u75 75)⟩⟩,⟨⟨Z475,Z2136,Z3704,(R Z6284 u75 75)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 (R Z2487 u111 111) 112),Z4965,Z7039⟩,⟨(R u73 Z1292 73),Z2958,Z5410,Z7220⟩,⟨(R u96 Z1561 96),Z3324,(R Z5759 u100 100),Z7410⟩⟩,⟨⟨(R Z590 u4 4),(R u107 (R u99 Z2229 99) 107),Z3769,Z6388⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z2650 u50 50) u51 51),Z5146,Z7082⟩,⟨Z1354,(R (R (R Z3025 u43 43) u51 51) u57 57),Z5489,(R Z7301 u75 75)⟩,⟨(R u96 Z1654 96),Z3433,Z5852,Z7514⟩⟩⟩,⟨⟨⟨⟨Z261,Z7564,Z261,Z261⟩,Z1924,Z3528,(R Z6108 u75 75)⟩,⟨Z692,Z2338,Z3857,Z6528⟩,⟨(R u85 Z1127 85),(R u54 (R Z2757 u50 50) 54),Z5256,Z7155⟩,⟨(R u32 Z1432 32),(R Z3155 u117 117),Z5648,(R Z7347 u75 75)⟩⟩,⟨⟨⟨(R u68 Z380 68),Z7615,(R u68 Z380 68),(R u68 Z380 68)⟩,(R u112 (R u103 Z2058 103) 112),Z3620,Z6212⟩,⟨(R Z771 u75 75),(R u112 Z2388 112),Z3881,Z6672⟩,⟨(R u96 Z1236 96),(R u113 Z2921 113),Z5318,Z7188⟩,⟨Z1515,(R Z3262 u111 111),Z5705,(R Z7393 u75 75)⟩⟩,⟨⟨(R u73 Z488 73),Z2152,Z3737,Z6320⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u113 Z2550 113),Z5028,Z7047⟩,⟨Z1307,(R (R Z2967 u50 50) u57 57),Z5414,Z7226⟩,⟨(R u96 Z1599 96),Z3333,(R Z5784 u100 100),Z7417⟩⟩,⟨⟨Z618,(R u48 Z2261 48),Z3793,Z6396⟩,⟨Z991,(R (R Z2679 u100 100) u115 115),Z5186,Z7091⟩,⟨Z1358,Z3054,Z5505,(R Z7309 u75 75)⟩,⟨(R u98 Z1755 98),Z3447,Z5867,Z7519⟩⟩⟩,⟨⟨⟨⟨Z288,Z7581,Z288,Z288⟩,(R u98 Z1957 98),Z3559,Z6144⟩,⟨Z702,(R Z2343 u111 111),Z3862,Z6616⟩,⟨(R u85 Z1175 85),Z2796,Z5267,Z7167⟩,⟨(R u96 Z1446 96),(R u54 Z3163 54),Z5658,(R Z7371 u75 75)⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z7627,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R (R (R Z2105 u9 9) u33 33) u43 43),Z3660,Z6232⟩,⟨(R (R Z775 u75 75) u111 111),(R u48 Z2405 48),Z4812,Z6704⟩,⟨(R u96 Z1244 96),(R u113 Z2930 113),Z5359,Z7204⟩,⟨(R u32 Z1535 32),(R u48 (R u32 Z3283 32) 48),Z5744,Z7398⟩⟩,⟨⟨(R u73 Z495 73),(R u98 Z2170 98),Z3759,Z6336⟩,⟨(R (R Z932 u66 66) u81 81),(R u113 Z2557 113),Z5056,(R Z7060 u75 75)⟩,⟨Z1316,Z2982,Z5451,Z7271⟩,⟨(R u96 Z1606 96),Z3341,Z5801,Z7438⟩⟩,⟨⟨Z634,Z2295,Z3820,Z6420⟩,⟨(R u68 Z1018 68),(R u49 Z2692 49),Z5203,Z7100⟩,⟨Z1375,Z3077,Z5586,(R Z7316 u75 75)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z3455,Z5871,Z7543⟩⟩⟩,⟨⟨⟨⟨Z300,Z7586,Z300,Z300⟩,(R u103 (R u99 Z2015 99) 103),Z3566,Z6164⟩,⟨Z723,(R u48 Z2351 48),Z3869,Z6632⟩,⟨(R u85 Z1190 85),(R u103 Z2833 103),Z5303,(R Z7174 u75 75)⟩,⟨Z1478,(R Z3210 u118 118),(R Z5671 u100 100),(R Z7377 u75 75)⟩⟩,⟨⟨⟨(R (R u73 Z455 73) u75 75),Z7722,(R (R u73 Z455 73) u75 75),(R (R u73 Z455 73) u75 75)⟩,(R u107 Z2110 107),Z3694,(R Z6264 u75 75)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2479 112),Z4903,(R Z6921 u75 75)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2937 113),Z5371,Z7211⟩,⟨(R u96 Z1549 96),(R u112 (R u96 Z3310 96) 112),Z5749,Z7405⟩⟩,⟨⟨Z504,(R u98 Z2182 98),Z3763,Z6360⟩,⟨Z941,Z2646,Z5116,(R Z7065 u75 75)⟩,⟨Z1333,Z2998,Z5477,Z7287⟩,⟨(R u96 Z1644 96),Z3395,Z5816,Z7497⟩⟩,⟨⟨(R u73 Z645 73),Z2312,Z3831,Z6440⟩,⟨(R u85 Z1070 85),(R u54 Z2743 54),Z5236,Z7121⟩,⟨Z1401,Z3108,(R Z5615 u100 100),(R Z7321 u75 75)⟩,⟨(R (R Z1844 u4 4) u34 34),Z3491,Z6036,Z7549⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15348 ok15348)
