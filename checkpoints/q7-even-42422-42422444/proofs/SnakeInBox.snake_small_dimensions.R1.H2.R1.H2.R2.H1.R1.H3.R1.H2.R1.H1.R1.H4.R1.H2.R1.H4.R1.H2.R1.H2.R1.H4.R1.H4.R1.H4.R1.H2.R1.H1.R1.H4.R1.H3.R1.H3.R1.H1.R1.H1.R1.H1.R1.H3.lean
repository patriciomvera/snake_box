import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s20984 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 1135014320695902262) (lf 1597587) (lf 1597587)) (node (lf 11879702671) (lf 9371873825534146887724) (lf 11879702671) (lf 11879702671)) (node (lf 118211795902611) (lf 1044909887320375304) (lf 118211795902611) (lf 118211795902611)) (lf 69827243499579)) (node (node (lf 97316511015049) (lf 8043591143241168617488) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 9298113888429124780108) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 9224317874148572020756) (lf 52232909840411) (lf 52232909840411)) (lf 3326229)) (node (node (lf 6789122479188201341064) (lf 8855419023669752184856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105535) (lf 891790796242821134) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 945846087204552740) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490125)) (node (node (lf 1319071) (lf 7379508364282998194206) (lf 1319071) (lf 1319071)) (node (lf 8560262138234951729288) (lf 4966465569) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507191861423) (lf 1135014318145765392))) (node (node (node (lf 109962438312073) (lf 1135020368882270286) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702701) (lf 8855364992568851546158) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 891789696731267084) (lf 14295916741) (lf 14295916741)) (lf 16980599021)) (node (node (lf 46731190542357) (lf 6641530511643681980440) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 9372081009808703979598) (lf 4094124077) (lf 4094124077)) (node (lf 1126020867820241050) (lf 7305793441184017317910) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227941)) (node (node (lf 102815008776339) (lf 6420223628153316507676) (lf 102815008776339) (lf 102815008776339)) (node (lf 178126521434181) (lf 141297310842902) (lf 178126521434181) (lf 178126521434181)) (node (lf 1917122) (lf 127550328553514) (lf 1917122) (lf 1917122)) (lf 3211625)) (node (node (lf 1425576) (lf 8043564134837543878696) (lf 1425576) (lf 1425576)) (node (lf 130306960629957) (lf 1157562556342026308) (lf 130306960629957) (lf 130306960629957)) (lf 132507192107217) (lf 878304192388087836))) (node (node (node (lf 95118293082253) (lf 6420151563962208682000) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363464596172608782356) (lf 9371873829932193398836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441748119) (lf 78068681359374) (lf 119311441748119) (lf 119311441748119)) (lf 140204578824383)) (node (node (lf 954848893111279762) (lf 7379409281792660979736) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992669) (lf 9372081032898448162936) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 891797393312661530) (lf 14832853149) (lf 14832853149)) (lf 3457327)) (node (node (lf 103914386186381) (lf 9371846795140289593372) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661167575234) (lf 90162772344865) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040960235) (lf 1126015363751493674) (lf 16040960235) (lf 16040960235)) (lf 3408249)) (node (node (lf 128104447385737) (lf 8855364989270316662824) (lf 128104447385737) (lf 128104447385737)) (node (lf 131406606491847) (lf 130852689133642) (lf 131406606491847) (lf 131406606491847)) (lf 138555109834932) (lf 918841536971112478))) (node (node (node (lf 113811198713999) (lf 9371648630159615164432) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499287) (lf 9372080998813587701818) (lf 1499287) (lf 1499287)) (node (lf 8120901705) (lf 9224065672569438814228) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 118209782210711) (lf 7895990173451506008088) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1157506477490077708) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 9224254827052323602458) (lf 14967070935) (lf 14967070935)) (lf 3227973)) (node (node (lf 86441664369572614550798358) (lf 6862945487022662680606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 110514274869385) (lf 17247387690) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 1126007667170033732) (lf 132507057627309) (lf 132507057627309)) (lf 3441023)) (node (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 7748326140072920563720) (lf 7583965201) (lf 7583965201)) (lf 13872528070709319761976) (lf 954870334929666092)))) (node (node (node (node (lf 40133852274697) (lf 981891933633462330) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452239) (lf 9372026947921477763116) (lf 16040452239) (lf 16040452239)) (node (lf 963886882651390098) (lf 945830694042025992) (lf 963886882651390098) (lf 963886882651390098)) (lf 140204578660539)) (node (node (lf 7674638256168252850316) (lf 9371846788543219826704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924949035) (lf 9150666036628746534988) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072629275) (lf 8559982887014198624278) (lf 67626072629275) (lf 67626072629275)) (lf 3408153)) (node (node (lf 7969822190145161560200) (lf 6346391615862070296604) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105533) (lf 81366679298068) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 8560172045895129923620) (lf 2105567) (lf 2105567)) (lf 3391829)) (node (node (lf 1351717) (lf 7527109338470707314718) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 141302814277682) (lf 6107537483) (lf 6107537483)) (lf 140203773255855) (lf 878296495538143256))) (node (node (node (lf 614413) (lf 1144030866671910996) (lf 614413) (lf 614413)) (node (lf 11879686313) (lf 8855419035764380090414) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 882782497342373900) (lf 119311307415701) (lf 119311307415701)) (lf 16980484317)) (node (node (lf 1243039680132481045) (lf 7822122132363240767512) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094074909) (lf 9372081013107238862932) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 945838390623420438) (lf 6241869901) (lf 6241869901)) (lf 3375401)) (node (node (lf 981871590655615122) (lf 6641602571436743295004) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 112163609419970) (lf 1157540563022135318) (lf 112163609419970) (lf 112163609419970)) (node (lf 62129453998121) (lf 107757106135082) (lf 62129453998121) (lf 62129453998121)) (lf 3244397)) (node (node (lf 57727112224777) (lf 7600896320263237877800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815684) (lf 1157552660871446598) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 9445818464107210014896) (lf 954870333855924252))) (node (node (node (lf 94568470151309) (lf 9297843639466133225488) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996881045) (lf 7600977394952135344186) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 1125977980355821582) (lf 122609976631447) (lf 122609976631447)) (lf 2105473)) (node (node (lf 1237015) (lf 8043492068447412797464) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1157506477221642248) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1062934181702877210) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 121506572181645) (lf 9298077833243826683932) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 891802890870751265) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1044942872669356082) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 3959791659) (lf 9150566937645734903848) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065200838) (lf 1062964968028782625) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 17114800311) (lf 981891931754414110))) (node (node (node (lf 113261375783055) (lf 6641539514444890226704) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825541145) (lf 9371864833728054919240) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 945837291111530516) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 963870386419859607) (lf 7600896311467144855576) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 141296639819788) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 945840589646675994) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 105014032031887) (lf 8043537107742221467678) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502125705) (lf 10805133354) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399170220) (lf 945864778902487110) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 878287698908119056)) (node (node (lf 130304812884109) (lf 7600896322462261133356) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448465) (lf 74770146476040) (lf 14027448465) (lf 14027448465)) (lf 2039993) (lf 954870335063883822)))) (node (node (node (node (lf 1188989886728962057) (lf 963880284506996808) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719405) (lf 8043591159733843034158) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 666609713483513868) (lf 46734814781461) (lf 46734814781461)) (lf 1144052860663316666)) (node (node (lf 10403094675) (lf 9371873810140984098832) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393243) (lf 9372081008709192351820) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139035) (lf 82468338483222) (lf 138003542139035) (lf 138003542139035)) (lf 3440925)) (node (node (lf 50031738724379) (lf 7600770212876601507868) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 81368826781716) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 8560235096289913225252) (lf 1810593) (lf 1810593)) (lf 3318163)) (node (node (lf 160532187676709) (lf 9371864810638310735902) (lf 160532187676709) (lf 160532187676709)) (node (lf 42336231399437) (lf 891820483057057825) (lf 42336231399437) (lf 42336231399437)) (lf 1144045712696787118) (lf 918841536568459288))) (node (node (node (lf 352283) (lf 1135026965952036954) (lf 352283) (lf 352283)) (node (lf 16174686377) (lf 7527109350565335220276) (lf 16174686377) (lf 16174686377)) (node (lf 14295802005) (lf 7748515293456293724172) (lf 14295802005) (lf 14295802005)) (lf 2089087)) (node (node (lf 99516339626131) (lf 9150287705672744402968) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 9298239996915272777818) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 9224317875248083648534) (lf 8389369941) (lf 8389369941)) (lf 3506473)) (node (node (lf 1286173) (lf 9371720694350722990108) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 84665214181402) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 945864778902454314) (lf 136905372803273) (lf 136905372803273)) (lf 3375473)) (node (node (lf 12416524453) (lf 7527172394363048755240) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 1157562556476244038) (lf 1695823) (lf 1695823)) (lf 1007699) (lf 1135014318951071772))) (node (node (node (lf 112161730035853) (lf 6346382602065745772560) (lf 112161730035853) (lf 112161730035853)) (node (lf 846777897163456660) (lf 8855364999165921312826) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967038151) (lf 1125977980355887118) (lf 14967038151) (lf 14967038151)) (lf 1056881)) (node (node (lf 1252047979033116695) (lf 6862963498122637312024) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 1157532865501102088) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 891797393312727066) (lf 6376087639) (lf 6376087639)) (lf 3375425)) (node (node (lf 8117288054694580748428) (lf 8043735265026314502172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874309) (lf 945846087204503585) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 1126008766681628722) (lf 68726792233005) (lf 68726792233005)) (lf 3391869)) (node (node (lf 24741897609229) (lf 9372026945722454507560) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 1157554862176436328) (lf 5436465229) (lf 5436465229)) (lf 17047683254) (lf 900827139132686376))) (node (node (node (lf 44531361898509) (lf 7822131135164449013776) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 9371900862525073948744) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 1062930883168059412) (lf 14564368537) (lf 14564368537)) (lf 3408145)) (node (node (lf 31337759301641) (lf 9371783742546483036184) (lf 31337759301641) (lf 31337759301641)) (node (lf 499745) (lf 945832893064945676) (lf 499745) (lf 499745)) (node (lf 14966972575) (lf 1125984577425850394) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 7822194193255813709854) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906181) (lf 141301337702442) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856700463) (lf 1044950569250865226) (lf 62129856700463) (lf 62129856700463)) (lf 878297594512916496)) (node (node (lf 1062952877965025420) (lf 7527172396562072010796) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948553) (lf 1044909887320309768) (lf 16174948553) (lf 16174948553)) (lf 8523849851) (lf 900827139937992756)))) (node (node (node (node (lf 110512261243017) (lf 981896882039767116) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 8855337970971087274030) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 693631311247785996) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025499227553884)) (node (node (lf 14161240211) (lf 5829873772398985314328) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261210) (lf 9150666037728258162766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1126021967399051474) (lf 882787994900512790) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408159)) (node (node (lf 120407194837147) (lf 9150296715071022415900) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 1157554856539291668) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 107756703334442) (lf 2105553) (lf 2105553)) (lf 3490145)) (node (node (lf 12080971941) (lf 7527046293573482151976) (lf 12080971941) (lf 12080971941)) (node (lf 100344827939109294114897932) (lf 945863679390810145) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 111225898279995991998988336) (lf 1135014318682636312))) (node (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 7600977391653600460852) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 52232641470487) (lf 9224317869750525509644) (lf 52232641470487) (lf 52232641470487)) (lf 14093889002892771967038)) (node (node (lf 117108525703317) (lf 6346391613663047041048) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 9372081016405773746266) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 7748371185964799000602) (lf 8389369885) (lf 8389369885)) (lf 3391789)) (node (node (lf 85837127663781805736230924) (lf 8043591149838238384156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 141297579540506) (lf 179226167328839) (lf 179226167328839)) (node (lf 136355549880520) (lf 137447141359658) (lf 136355549880520) (lf 136355549880520)) (lf 3506545)) (node (node (lf 15637815465) (lf 7600977385056530694184) (lf 15637815465) (lf 15637815465)) (node (lf 61028197523471) (lf 141301337702474) (lf 61028197523471) (lf 61028197523471)) (lf 16980582581) (lf 878297595452440606))) (node (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515703) (lf 9298239979323086733370) (lf 1515703) (lf 1515703)) (node (lf 5973401673) (lf 693635709294297108) (lf 5973401673) (lf 5973401673)) (lf 2105585)) (node (node (lf 100615985504407) (lf 9371720692151699734552) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 1157552656710696968) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1071941381091901466) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 1125990074983677985) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127639757) (lf 130849266286642) (lf 139104127639757) (lf 139104127639757)) (lf 3506557)) (node (node (lf 59926403915789) (lf 7527055302971760164908) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 1157562559160598638) (lf 7583965261) (lf 7583965261)) (lf 2039929) (lf 1135014319756378152))) (node (node (node (lf 82209907429036952849055752) (lf 9297870661063897497616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 9372062992111659581512) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1125981278890967060) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 84628054252200188107194376) (lf 9298059816646293913624) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 1157554856002420748) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9224317877447106904090) (lf 761945) (lf 761945)) (lf 3490121)) (node (node (lf 270367) (lf 7379481342685233922078) (lf 270367) (lf 270367)) (node (lf 128107668906121) (lf 137447141097505) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735787) (lf 1071984262045827146) (lf 140203907735787) (lf 140203907735787)) (lf 927848735286345744)) (node (node (lf 61026184060971) (lf 7822347323339725979692) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033618231379) (lf 882780298319118344) (lf 50033618231379) (lf 50033618231379)) (lf 8389615675) (lf 1135014320561684532))))) (node (node (node (node (node (lf 1589394) (lf 1144021519950659638) (lf 1589394) (lf 1589394)) (node (lf 16040468655) (lf 9371900847131911159852) (lf 16040468655) (lf 16040468655)) (node (lf 120410819158163) (lf 1062924286098292744) (lf 120410819158163) (lf 120410819158163)) (lf 140204713140459)) (node (node (lf 114908697059465) (lf 7527109330774125920272) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9371900864724097204300) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 693636809342795798) (lf 67626072694859) (lf 67626072694859)) (lf 3162391)) (node (node (lf 7969714099905612644488) (lf 9372026936926361485336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548473) (lf 141296774234126) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 90164919943204) (lf 1827037) (lf 1827037)) (lf 3440975)) (node (node (lf 1319069) (lf 7600869293167915466782) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769480) (lf 10805133362) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773485263) (lf 1144021517400522768))) (node (node (node (lf 900812294652559497) (lf 963886881576763476) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 9150512897748741242926) (lf 11879702697) (lf 11879702697)) (node (lf 117112149942421) (lf 76970780344332) (lf 117112149942421) (lf 117112149942421)) (lf 16980599005)) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 9371927890719907987540) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967331868826) (lf 7748515298953851863062) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260709)) (node (node (lf 120407194820755) (lf 7527028272577902870556) (lf 120407194820755) (lf 120407194820755)) (node (lf 178126521466949) (lf 141297310908438) (lf 178126521466949) (lf 178126521466949)) (node (lf 1908841) (lf 129749620244522) (lf 1908841) (lf 1908841)) (lf 3228009)) (node (node (lf 1491112) (lf 8855220874082240544808) (lf 1491112) (lf 1491112)) (node (lf 121509793800333) (lf 108856617779233) (lf 121509793800333) (lf 121509793800333)) (lf 132507192107185) (lf 900827138327379996))) (node (node (node (lf 112710479126669) (lf 6641512492847125954576) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363464596172608667668) (lf 9371927873127721943092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564384967) (lf 78070291972110) (lf 14564384967) (lf 14564384967)) (lf 17114718431)) (node (node (lf 954862087250813074) (lf 7526983234382605828120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091053) (lf 141302814277665) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 84667361738778) (lf 14832804045) (lf 14832804045)) (lf 3326259)) (node (node (lf 121506572230797) (lf 7600977378459460927516) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661570228418) (lf 141298250367012) (lf 117661570228418) (lf 117661570228418)) (node (lf 16846266603) (lf 891820483057057842) (lf 16846266603) (lf 16846266603)) (lf 3424633)) (node (node (lf 8560118009301034107016) (lf 9150512894450206359592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439662223) (lf 141303216980042) (lf 122609439662223) (lf 122609439662223)) (lf 16644735156) (lf 927848736225869854))) (node (node (node (lf 113811198828687) (lf 6198817656675055681552) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 8855355999663247949896) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 738671707715567636) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 819742003801809042) (lf 8043564126041450856472) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325175) (lf 1157507577001721868) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 891797393581326362) (lf 14967070927) (lf 14967070927)) (lf 3260741)) (node (node (lf 86441664369572614550765582) (lf 7379454321087469649950) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107132035271) (lf 141300398063658) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135039063399416012) (lf 8560235113882099269700) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3473791)) (node (node (lf 103915460010125) (lf 9371756731943835041836) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 7231862342004387381256) (lf 14027448525) (lf 14027448525)) (lf 13872528070709319761976) (lf 963877534184423468)))) (node (node (node (node (lf 40134926016521) (lf 1135014320964337722) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458745999) (lf 9298276000423524368428) (lf 131404458745999) (lf 131404458745999)) (node (lf 981901281160872082) (lf 1071931485487448072) (lf 981901281160872082) (lf 981901281160872082)) (lf 138004481663163)) (node (node (lf 7674638256168252850312) (lf 8043699229632225706000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 9372026965513663807564) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357961242) (lf 8707556839604143472662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424537)) (node (node (lf 1269787) (lf 6420178592157042720796) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 88520618491924) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 945846087204814884) (lf 1810649) (lf 1810649)) (lf 3424597)) (node (node (lf 29140078370853) (lf 7822257243650597011486) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486237360290627659) (lf 141303082745906) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1144046262788374734) (lf 878297595049787416))) (node (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 11879686289) (lf 9150666020136072118318) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 76970780409868) (lf 14832804037) (lf 14832804037)) (lf 16980484285)) (node (node (lf 86321931657363) (lf 7895909108658213191704) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 9372026971011221946454) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 8560235088593331830806) (lf 8389369947) (lf 8389369947)) (lf 3408169)) (node (node (lf 981886983952629915) (lf 6862963500321660567580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 116561655931074) (lf 1157552657650221078) (lf 116561655931074) (lf 116561655931074)) (node (lf 66527500509225) (lf 945863679390810154) (lf 66527500509225) (lf 66527500509225)) (lf 3211631)) (node (node (lf 10920724719606218129416) (lf 8043618178033072422952) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 990906280989720716) (lf 1071965570347876385) (lf 990906280989720716) (lf 990906280989720716)) (lf 9445818464107209818288) (lf 963877533110681628))) (node (node (node (lf 112160656195725) (lf 9371630615761105649680) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058213) (lf 7822338323837052616762) (lf 12685058213) (lf 12685058213)) (node (lf 14430134471) (lf 882783596854001678) (lf 14430134471) (lf 14430134471)) (lf 1056895)) (node (node (lf 47830836387863) (lf 8855148807692109463576) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 74770146402312) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1071941381091835930) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 121508719730837) (lf 9371864809538799108124) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259987013) (lf 90164919828513) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 108856617779250) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)) (node (node (lf 3959808043) (lf 9298140890235679752232) (lf 3959808043) (lf 3959808043)) (node (lf 999913480378695822) (lf 1157554860700041298) (lf 999913480378695822) (lf 999913480378695822)) (lf 16711868599) (lf 1135014319085289502))) (node (node (node (lf 927837191354318991) (lf 6862900443329807499280) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 8855365006862502707272) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1044916484390076436) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 963870386419851410) (lf 8043618169236979400728) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516153) (lf 882782497342234636) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 1044919782925221914) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 122606218076303) (lf 9297915704756752678942) (lf 122606218076303) (lf 122606218076303)) (node (lf 128106595147913) (lf 17247584298) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1126008766681661510) (lf 1957999) (lf 1957999)) (lf 878288798419763216)) (node (node (lf 846773498580074636) (lf 7822257251347178405932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 882780298319052808) (lf 14027432137) (lf 14027432137)) (lf 16712016089) (lf 981891932828155950)))) (node (node (node (node (lf 92919001391241) (lf 1135017070347386952) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 9371756733043346669614) (lf 3288719401) (lf 3288719401)) (node (lf 51132995510293) (lf 666609715630997516) (lf 51132995510293) (lf 51132995510293)) (lf 1135045110511911098)) (node (node (lf 14161191059) (lf 9372026932528314974224) (lf 14161191059) (lf 14161191059)) (node (lf 138001528610971) (lf 8043735292514105196622) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356819) (lf 945838390623158294) (lf 138003676356819) (lf 138003676356819)) (lf 3473693)) (node (node (lf 50031738740763) (lf 7822131141761518780444) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 88520618754068) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 9224317882944665042980) (lf 1777873) (lf 1777873)) (lf 3375457)) (node (node (lf 99517413531813) (lf 9371873817837565493278) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 891820487016497220) (lf 59928551710733) (lf 59928551710733)) (lf 1974385) (lf 927848735823216664))) (node (node (node (lf 614427) (lf 1144034165206794330) (lf 614427) (lf 614427)) (node (lf 16174686353) (lf 7600896326860307644468) (lf 16174686353) (lf 16174686353)) (node (lf 8117540287063797563540) (lf 945832893065281548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093889002893577404478)) (node (node (lf 117108525670547) (lf 9297861658262689251352) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107381) (lf 9372026973210245202010) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 738675004102967322) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 15944730714125) (lf 9371729701549977747484) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 88521021145114) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803241) (lf 1126008766681628714) (lf 136905372803241) (lf 136905372803241)) (lf 3408241)) (node (node (lf 11342749833) (lf 7600959370658021179432) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556295) (lf 115454224449569) (lf 61028197556295) (lf 61028197556295)) (lf 1007667) (lf 1144021518205829148))) (node (node (node (lf 918828892453732493) (lf 6420169578360718196752) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 8043735281518988918842) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 882783597256802318) (lf 14430036119) (lf 14430036119)) (lf 2105599)) (node (node (lf 87421443301523) (lf 7822194189957278826520) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341871) (lf 1157533965012746248) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 84667361804314) (lf 8523604059) (lf 8523604059)) (lf 3408193)) (node (node (lf 8117414157133615939732) (lf 9298113862040845713436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 1062939679260966945) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441600868428) (lf 115454224449586) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3416479)) (node (node (lf 59926403964965) (lf 9298275998224501112872) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 1157555961688080488) (lf 7583965263) (lf 7583965263)) (lf 139654621479094) (lf 918841537642201128))) (node (node (node (lf 44531361898505) (lf 7895918111459421437968) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 8855419050058031251528) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1071938082557018132) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 48929945346057) (lf 48929945346057)) (node (lf 466977) (lf 1157540562351046668) (lf 466977) (lf 466977)) (node (lf 17114587295) (lf 8560235090792355086362) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 7895981169550786134046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502109321) (lf 141302814277674) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 1062964968028782666) (lf 69826438094895) (lf 69826438094895)) (lf 878300893047848976)) (node (node (lf 1062952877763625100) (lf 9371846803936382615596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 1062924286098227208) (lf 14027399313) (lf 14027399313)) (lf 69827377979483) (lf 918841538447507508)))) (node (node (node (node (lf 92369178460297) (lf 1135019269370642508) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288670225) (lf 9150485876150976970798) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 693631313395269644) (lf 14564368595) (lf 14564368595)) (lf 14020102025499227422780)) (node (node (lf 945840594210685075) (lf 6198808653873847435288) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1126004373065261210) (lf 9298239990318203011150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 999920078253867162) (lf 82468338548758) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522847)) (node (node (lf 102814874558611) (lf 9297870667660967264284) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1125981278890631188) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 108856349179946) (lf 1712289) (lf 1712289)) (lf 3514795)) (node (node (lf 12081004709) (lf 7600833269868454576168) (lf 12081004709) (lf 12081004709)) (node (lf 130306155323589) (lf 1157552660737228868) (lf 130306155323589) (lf 130306155323589)) (lf 111225898279995991730552880) (lf 878288799225069596))) (node (node (node (lf 42333143965709) (lf 5829855753602429288464) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 8043699249423435006004) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 693632410759413774) (lf 47834326425623) (lf 47834326425623)) (lf 17114816751)) (node (node (lf 117110136316053) (lf 6420178589958019465240) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 9298276037806919712880) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 9224110711864247484442) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393167559) (lf 945840589646340122) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549880488) (lf 1044950569250865194) (lf 136355549880488) (lf 136355549880488)) (lf 3539313)) (node (node (lf 12416524425) (lf 8043699242826365239336) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 141302814277706) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980287669) (lf 878300893987373086))) (node (node (node (lf 43433863553039) (lf 7822122127965194256400) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292311) (lf 9372026955618059157562) (lf 12819292311) (lf 12819292311)) (node (lf 8120901719) (lf 693635709831168020) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 118209782161559) (lf 6862972505321892069400) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 1157554855733985288) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1125984577425653786) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 34636696870935) (lf 9372062967922403770396) (lf 34636696870935) (lf 34636696870935)) (node (lf 114912455614661) (lf 1157562554194542628) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 137447141359666) (lf 130307900154029) (lf 130307900154029)) (lf 3359103)) (node (node (lf 90673421238059478307602444) (lf 6862999537914772619308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 7748299118475156291592) (lf 5436448785) (lf 5436448785)) (lf 1693423836756508760) (lf 878304193461829676))) (node (node (node (lf 79724190736521) (lf 8043537100045640073232) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 9372081006510169096264) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 8560235087493820203028) (lf 51133398278219) (lf 51133398278219)) (lf 3195157)) (node (node (lf 84122774184073) (lf 9371846792941266337816) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 1071933684510367756) (lf 1564857) (lf 1564857)) (node (lf 761889) (lf 90163309264932) (lf 761889) (lf 761889)) (lf 3539273)) (node (node (lf 270365) (lf 7527055295275178770462) (lf 270365) (lf 270365)) (node (lf 8560262142083443769540) (lf 141304022384682) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192090831) (lf 1126027458379579466) (lf 132507192090831) (lf 132507192090831)) (lf 954870333050617872)) (node (node (lf 61027123585067) (lf 7896134299634698403884) (lf 61027123585067) (lf 61027123585067)) (node (lf 5839167571) (lf 891787497708077064) (lf 5839167571) (lf 5839167571)) (lf 68727731871803) (lf 1144021519816441908))))) (node (node (node (node (node (lf 1122313) (lf 900827140340645946) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 9371909854331165917228) (lf 12819226767) (lf 12819226767)) (node (lf 981902380739748034) (lf 1125974681821003784) (lf 981902380739748034) (lf 981902380739748034)) (lf 139105067163867)) (node (node (lf 97316510998665) (lf 7600896307069098344464) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624193450035) (lf 9150566957436944203852) (lf 67624193450035) (lf 67624193450035)) (node (lf 50033349713947) (lf 7305604289999667413014) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 9372080980121890029592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548465) (lf 1157562552718147598) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 945846087204618276) (lf 1827033) (lf 1827033)) (lf 3457359)) (node (node (lf 1319065) (lf 7896017198347805163550) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443753096) (lf 17247584306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773485231) (lf 878287699444989976))) (node (node (node (lf 221197) (lf 981901280086278228) (lf 221197) (lf 221197)) (node (lf 11879702673) (lf 9298086850338686091310) (lf 11879702673) (lf 11879702673)) (node (lf 14295916693) (lf 945832893065019404) (lf 14295916693) (lf 14295916693)) (lf 16980598973)) (node (node (lf 46732801187861) (lf 7526974227183351070744) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 9372026969911710318676) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 891795194558070806) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 120409073901723) (lf 7600815248872875294748) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747322053) (lf 882787994900373526) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 130849266090026) (lf 66528037642313) (lf 66528037642313)) (lf 3309929)) (node (node (lf 1491118) (lf 9150368779262130241576) (lf 1491118) (lf 1491118)) (node (lf 130305886822541) (lf 141300532330566) (lf 130305886822541) (lf 130305886822541)) (lf 132507057856689) (lf 918841536836894748))) (node (node (node (lf 112711552868493) (lf 6862873421732043227152) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 945833992576647182) (lf 14564384919) (lf 14564384919)) (lf 17114718399)) (node (node (lf 954862087519248530) (lf 7600770210677578252312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 141303082745889) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 945840589646413850) (lf 16980353237) (lf 16980353237)) (lf 3391797)) (node (node (lf 121508719730843) (lf 7822338307344378200092) (lf 121508719730843) (lf 121508719730843)) (node (lf 1646665) (lf 90163309215777) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 107757106135090) (lf 16846282987) (lf 16846282987)) (lf 3449251)) (node (node (lf 32438747504683) (lf 9371873823335123632168) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 141304022384714) (lf 131405532684431) (lf 131405532684431)) (lf 16913170612) (lf 954870333990141982))) (node (node (node (lf 95668115996815) (lf 6346391609265000529936) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825639465) (lf 9150503904843137646664) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 81367216242708) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 963857191877664914) (lf 9297942723055982067736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226783) (lf 693631310643806220) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 7748524308352129875994) (lf 17114587355) (lf 17114587355)) (lf 3293509)) (node (node (lf 87421577519247) (lf 7600815249972386922526) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912455614601) (lf 141300532297770) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399415980) (lf 9224317900536851087428) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539327)) (node (node (lf 130304812884133) (lf 6863008545114027376684) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 7305649318299359805448) (lf 14027448521) (lf 14027448521)) (lf 2040041) (lf 981891932693938220)))) (node (node (node (node (lf 40134926082057) (lf 918844288233209928) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410574) (lf 9372062976718496792620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 981902380672499858) (lf 1125974681821200392) (lf 981902380672499858) (lf 981902380672499858)) (lf 1144052860663447770)) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67623924883483) (lf 9298276018015710412876) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357895706) (lf 8781343815899115896854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490073)) (node (node (lf 32437673631771) (lf 7379409283991684235292) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 141297176625172) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 1044925280483360804) (lf 1810641) (lf 1810641)) (lf 3359067)) (node (node (lf 160531650773029) (lf 8043618172535514284062) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 141303216980018) (lf 1679437) (lf 1679437)) (lf 1144046262788374702) (lf 878304192119652376))) (node (node (node (lf 352271) (lf 1135024766928781398) (lf 352271) (lf 352271)) (node (lf 16174686381) (lf 9372026949020989390894) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 945832893065084940) (lf 121510330671253) (lf 121510330671253)) (lf 16980353213)) (node (node (lf 99516071190675) (lf 8043483061248158040088) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 9372081014206750490710) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 8707809041183276679190) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 981886983818403986) (lf 7527046286976412385308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 116561924366530) (lf 1157554856673509398) (lf 116561924366530) (lf 116561924366530)) (node (lf 1621357445551554600) (lf 1044942872669356074) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244399)) (node (node (lf 10920940896786848227336) (lf 9297996775047603634216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1062970472298815628) (lf 1157555959406379078) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 9445818464106941382832) (lf 981891931620196380))) (node (node (node (lf 112161729937549) (lf 5829873768000938803216) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685058197) (lf 9371864826031473524794) (lf 12685058197) (lf 12685058197)) (node (lf 118211661586583) (lf 78070292037646) (lf 118211661586583) (lf 118211661586583)) (lf 1056893)) (node (node (lf 1252030385236410391) (lf 9297870665461944008728) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341883) (lf 74775448141832) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 1125984577425588250) (lf 16980353181) (lf 16980353181)) (lf 3391803)) (node (node (lf 121508719730829) (lf 8043708243428550230044) (lf 121508719730829) (lf 121508719730829)) (node (lf 40136939708425) (lf 90170758610980) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 945864778902454322) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)) (node (node (lf 1342104577880981547) (lf 9371927866530652176424) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1071971074416623758) (lf 1126015363751493665) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114521783) (lf 878300894658461736))) (node (node (node (lf 113261375897743) (lf 7379409277394614468624) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639513) (lf 9150512912042392404040) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 81368826920980) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 1253401) (lf 8855274908481676066840) (lf 1253401) (lf 1253401)) (node (lf 516129) (lf 891789696731193356) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 1062934181703139354) (lf 14967038111) (lf 14967038111)) (lf 3227975)) (node (node (lf 122608365592731) (lf 7379472335485979164702) (lf 122608365592731) (lf 122608365592731)) (node (lf 128107132035269) (lf 115454224187425) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574799) (lf 8560235114981610897478) (lf 69826572574799) (lf 69826572574799)) (lf 878294295977984016)) (node (node (lf 1062952877965025444) (lf 7896044227642150830124) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948557) (lf 74771757088776) (lf 16174948557) (lf 16174948557)) (lf 16712016089) (lf 1135014320159031342)))) (node (node (node (node (lf 110511187435657) (lf 1144024269602144328) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703087) (lf 8043618181331607306286) (lf 7583703087) (lf 7583703087)) (node (lf 12544200349672429731860) (lf 675616912738271244) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1144052309766652090)) (node (node (lf 10403111059) (lf 9372062961325334003728) (lf 10403111059) (lf 10403111059)) (node (lf 104466222637210) (lf 9371900865823608832078) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003676356763) (lf 1044917583901704214) (lf 138003676356763) (lf 138003676356763)) (lf 3490077)) (node (node (lf 87421711769747) (lf 7895918118056491204636) (lf 87421711769747) (lf 87421711769747)) (node (lf 1614019) (lf 1157540562887917588) (lf 1614019) (lf 1614019)) (node (lf 2105561) (lf 9224416962136467374116) (lf 2105561) (lf 2105561)) (lf 3408225)) (node (node (lf 98967590600869) (lf 9372026940224896368670) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551661581) (lf 1157533969039278148) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 963877532842246168))) (node (node (node (lf 614443) (lf 1144046259834699888) (lf 614443) (lf 614443)) (node (lf 32439284441139) (lf 8043618184630142189620) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1044912086343827468) (lf 1761367) (lf 1761367)) (lf 14093889002893577273406)) (node (node (lf 117110136283283) (lf 9371648634557661675544) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 9298276025712291807322) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 738675004639838234) (lf 8389369933) (lf 8389369933)) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 7527082315773431414812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179225630408775) (lf 141297579278362) (lf 179225630408775) (lf 179225630408775)) (node (lf 132506789159081) (lf 115454224449578) (lf 132506789159081) (lf 132506789159081)) (lf 3441009)) (node (node (lf 15637749925) (lf 8043681228427855724584) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 115459526115402) (lf 43435743043599) (lf 43435743043599)) (lf 679987) (lf 878294296917508126))) (node (node (node (lf 1171471) (lf 6641530507245635469328) (lf 1171471) (lf 1171471)) (node (lf 1396149973103861810) (lf 8855419042361449857082) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 8191327264458147414166) (lf 945833992576909326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341855) (lf 141296371580936) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 945840589646479386) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 9371900838335818137628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 1157554857613033508) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329504812) (lf 127550328750130) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3441021)) (node (node (lf 59927477723179) (lf 9372080988917983051816) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (lf 16644751542) (lf 954870334661230632))) (node (node (node (lf 82209907429036952849072140) (lf 8043492064049366286352) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 9298239987019668127816) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1125981278890770452) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 84628054252200188107210772) (lf 7896107267041817853976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 401441) (lf 1157552656979132428) (lf 401441) (lf 401441)) (node (lf 778333) (lf 8707809043382299934746) (lf 778333) (lf 778333)) (lf 3424585)) (node (node (lf 8191210140627843072142) (lf 8043555122140730982430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595131529) (lf 141303082745898) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648386740367253550) (lf 1071972167417741386) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 878304191582781456)) (node (node (lf 8707709976289488437388) (lf 7600977387255553949740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 1071931485487185928) (lf 16174948497) (lf 16174948497)) (lf 69827377979451) (lf 954870335466537012)))) (node (node (node (node (lf 109961364504713) (lf 1144026468625399884) (lf 109961364504713) (lf 109961364504713)) (node (lf 7583703081) (lf 9371846805035894243374) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 738667309669056524) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672121417788)) (node (node (lf 1220629) (lf 6346382606463792283672) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 9372026966613175435342) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 945838390623223830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178789)) (node (node (lf 120407060603027) (lf 9371657643955939688476) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 1157509776696098838) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 4966465578) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297)) (node (node (lf 12282355881) (lf 8043555127638289121320) (lf 12282355881) (lf 12282355881)) (node (lf 114912724033677) (lf 1157554859760517188) (lf 114912724033677) (lf 114912724033677)) (lf 111225898279994892218925104) (lf 878296495806578716))) (node (node (node (lf 42334217707533) (lf 6198790635077291409424) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 9371864822732938641460) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 693632412906897422) (lf 119311441748167) (lf 119311441748167)) (lf 17114816735)) (node (node (lf 117110136348821) (lf 6641539518842936737816) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 9372063014101892137072) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 84665751126042) (lf 14832853197) (lf 14832853197)) (lf 3506477)) (node (node (lf 103914386186389) (lf 7600896313666168111132) (lf 103914386186389) (lf 103914386186389)) (node (lf 963883583378350274) (lf 1157540563290570778) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136355079848104) (lf 1062964968028782634) (lf 136355079848104) (lf 136355079848104)) (lf 3252619)) (node (node (lf 15637881001) (lf 9371864816135868874792) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 129749620441121) (lf 131405666967751) (lf 131405666967751)) (lf 16913465556) (lf 878304192522305566))) (node (node (node (lf 96217938927759) (lf 7895909104260166680592) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564855) (lf 9298276008120105762874) (lf 1564855) (lf 1564855)) (node (lf 5973385289) (lf 693635711441780756) (lf 5973385289) (lf 5973385289)) (lf 3416479)) (node (node (lf 100615985488019) (lf 7379481339386699038744) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325179) (lf 1157562552315494408) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 882790194326568986) (lf 6375989279) (lf 6375989279)) (lf 3178821)) (node (node (lf 34636696838159) (lf 9372080982320913285148) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502125765) (lf 3355787297) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091597) (lf 1062964968028782642) (lf 139104396091597) (lf 139104396091597)) (lf 3383707)) (node (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 693629112224530440) (lf 7583965257) (lf 7583965257)) (lf 1693423836756508728) (lf 900827139401121836))) (node (node (node (lf 97316511015053) (lf 6862963493724590800912) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 9371873843126332932172) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905995) (lf 8707809040083765051412) (lf 52232909905995) (lf 52232909905995)) (lf 3277077)) (node (node (lf 101715094462613) (lf 9371864807339775852568) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564849) (lf 1157562552583929868) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 891802890870800420) (lf 729121) (lf 729121)) (lf 3244363)) (node (node (lf 270361) (lf 7822203200455068467230) (lf 270361) (lf 270361)) (node (lf 7969930299079227113608) (lf 107756703334433) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203907735759) (lf 963877532305375248)) (node (node (lf 61026049810447) (lf 8043708252224643252268) (lf 61026049810447) (lf 61026049810447)) (node (lf 1522266157846528083) (lf 74771757154312) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 8523833435) (lf 918841538581725238))))) (node (node (node (node (node (lf 22541666230281) (lf 918841538850160698) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040583343) (lf 9371927868729675431980) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 7748515291257270468616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578791643)) (node (node (lf 114908697043081) (lf 8043618164838932889616) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439015923739) (lf 9371927886321861476428) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 693636810953408534) (lf 67626072694811) (lf 67626072694811)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 6198817663272125448220) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 1157507577538592788) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 7305793448880598712356) (lf 1827025) (lf 1827025)) (lf 3277139)) (node (node (lf 1319057) (lf 7379535385880762466334) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 141301337702450) (lf 50033081294923) (lf 50033081294923)) (lf 131407411798191) (lf 878288798956634136))) (node (node (node (lf 352269) (lf 1135023667417153620) (lf 352269) (lf 352269)) (node (lf 16174686383) (lf 9371873826633658515502) (lf 16174686383) (lf 16174686383)) (node (lf 14564368581) (lf 1044912086343565324) (lf 14564368581) (lf 14564368581)) (lf 139105067180221)) (node (node (lf 1243022086335823893) (lf 7600761203478323494936) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094074925) (lf 9298276022413756923988) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 7748524306153106620438) (lf 6241869909) (lf 6241869909)) (lf 3326245)) (node (node (lf 837756402579759250) (lf 8043537106642709839900) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 954875284611965122) (lf 82468338409494) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66528037642281) (lf 137447141163050) (lf 66528037642281) (lf 66528037642281)) (lf 3195245)) (node (node (lf 1384489) (lf 7527109343968265453608) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 1044943972181000225) (lf 130306960629901) (lf 130306960629901)) (lf 9445818464107210014928) (lf 927848736091652124))) (node (node (node (lf 112711552966797) (lf 8043465042451602014224) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 9372080995515052818484) (lf 12416622757) (lf 12416622757)) (node (lf 14967038163) (lf 1044913185855193102) (lf 14967038163) (lf 14967038163)) (lf 9445881521099197104318)) (node (node (lf 954862087519273109) (lf 7822131139562495524888) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9298010295745849426076) (lf 1157502079175065608) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832803997) (lf 1044919782924959770) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 103914386137229) (lf 8043699236229295472668) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 882795691481792545) (lf 44535120453701) (lf 44535120453701)) (node (lf 137454927315179) (lf 945863679390810162) (lf 137454927315179) (lf 137454927315179)) (lf 3473785)) (node (node (lf 3154485291) (lf 8855419032465845207080) (lf 3154485291) (lf 3154485291)) (node (lf 131406606491791) (lf 1157552661676752978) (lf 131406606491791) (lf 131406606491791)) (lf 17114800343) (lf 963877533244899358))) (node (node (node (lf 113260302041231) (lf 6420178585559972954128) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639541) (lf 9298077857433082495048) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 81368826855444) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 963870386017198226) (lf 7379535382582227583000) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325167) (lf 738667307118895116) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 9224263834251578359834) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 105014032031895) (lf 7895963155152276619294) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107668906183) (lf 4966400033) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135037413930401964) (lf 9224416979728653418564) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 878285499884830736)) (node (node (lf 130303739076749) (lf 7600878308063751618604) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948559) (lf 8560027915313891016712) (lf 16174948559) (lf 16174948559)) (lf 2040025) (lf 1135014320024813612)))) (node (node (node (node (lf 1188989886728896521) (lf 954873085252239432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9224317867551502254088) (lf 1744981) (lf 1744981)) (lf 1144052860663447738)) (node (node (lf 10134659219) (lf 8043708236831480463376) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 9372062994310682837068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 82466727870486) (lf 138003542139091) (lf 138003542139091)) (lf 3391773)) (node (node (lf 50029859676187) (lf 7526983236581629083676) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 141297176690708) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 1125990074983989284) (lf 2105565) (lf 2105565)) (lf 3391835)) (node (node (lf 160532187643941) (lf 9297996769550045495326) (lf 160532187643941) (lf 160532187643941)) (node (lf 59928551710789) (lf 141304022384690) (lf 59928551710789) (lf 59928551710789)) (lf 1144046262788145326) (lf 900827138058944536))) (node (node (node (lf 614415) (lf 1144031966183538774) (lf 614415) (lf 614415)) (node (lf 11879653521) (lf 9372062977818008420398) (lf 11879653521) (lf 11879653521)) (node (lf 14832803989) (lf 1125976880844259340) (lf 14832803989) (lf 14832803989)) (lf 9445872513899808129212)) (node (node (lf 117108257235091) (lf 8855139800492854706200) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 9150666044325327929434) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 8781596017478249103382) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 981886983952621714) (lf 8043555121041219354652) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630279) (lf 738675003700289562) (lf 1630279) (lf 1630279)) (node (lf 1621361843598065704) (lf 108856617779242) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3285391)) (node (node (lf 11879653541) (lf 9371783751342576058408) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 1126008766681628705) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445818463007429755056) (lf 1080971123422527516))) (node (node (node (lf 918828892453732493) (lf 6198808649475800924176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148056213) (lf 7822347331036307374138) (lf 12148056213) (lf 12148056213)) (node (lf 14430134423) (lf 1044913185855258638) (lf 14430134423) (lf 14430134423)) (lf 1056889)) (node (node (lf 1252047979033067543) (lf 9371657641756916432920) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 141296371384328) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 882790193923768346) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 9371873816738053865500) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 141298250629156) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 1044943972181000242) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)) (node (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 1071978770998018190) (lf 1157562557281550418) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17047683286) (lf 878304193193394216))) (node (node (node (lf 1187857) (lf 7526983229984559317008) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9371873840927309676616) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 945837291111596052) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 13745439023113) (lf 9297996766251510611992) (lf 13745439023113) (lf 13745439023113)) (node (lf 1056831) (lf 141296640016396) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 1071941381092098074) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 7010483411371519295630) (lf 7527046288075924013086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912455598217) (lf 115459526115370) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 9224317901636362715206) (lf 69826572574767) (lf 69826572574767)) (lf 878296495001272336)) (node (node (lf 1062946280693858444) (lf 8043618180232095678508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432081) (lf 945830694041763848) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 878304193998700596)))) (node (node (node (node (lf 110512261177481) (lf 963882483530252364) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 7600959373956556062766) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429617172) (lf 675616914885754892) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2072701)) (node (node (lf 14161207443) (lf 9372080975723843518480) (lf 14161207443) (lf 14161207443)) (node (lf 137451705696443) (lf 8855419053356566134862) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855771) (lf 1071939182068580374) (lf 138003407855771) (lf 138003407855771)) (lf 3359007)) (node (node (lf 102815008792731) (lf 8855148809891132719132) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 1157552657516003348) (lf 1630403) (lf 1630403)) (node (lf 1777825) (lf 9224434976534976888868) (lf 1777825) (lf 1777825)) (lf 3440993)) (node (node (lf 11544101029) (lf 9372080983420424912926) (lf 11544101029) (lf 11544101029)) (node (lf 100344237589254090412032012) (lf 141300398112836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695729) (lf 981891931351760920))) (node (node (node (lf 1155085) (lf 1144052856904466556) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1062926485121744908) (lf 48934106587159) (lf 48934106587159)) (lf 115457138711704186097745982)) (node (node (lf 99516339658901) (lf 6198817661073102192664) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107357) (lf 9372063002007264231514) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 738675006250450970) (lf 6241755165) (lf 6241755165)) (lf 3375405)) (node (node (lf 85837127663781805736280076) (lf 7600869292068403839004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167279687) (lf 88521021407258) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835670185) (lf 127550328750122) (lf 136904835670185) (lf 136904835670185)) (lf 3482023)) (node (node (lf 11879653513) (lf 9371846801737359360040) (lf 11879653513) (lf 11879653513)) (node (lf 61028197556239) (lf 115457378631754) (lf 61028197556239) (lf 61028197556239)) (lf 16980582613) (lf 878296495940796446))) (node (node (node (lf 5301739535) (lf 6862891436130552741904) (lf 5301739535) (lf 5301739535)) (node (lf 12416639127) (lf 9150566947541339553850) (lf 12416639127) (lf 12416639127)) (node (lf 5973401685) (lf 1125977980356083726) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 118207768879251) (lf 8043555118842196099096) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325111) (lf 1157540562082611208) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1044919782925025306) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 8117414157133615890572) (lf 9371927859933582409756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99135754527527676485877768) (lf 1071946878649925665) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091627) (lf 129749620441138) (lf 139104396091627) (lf 139104396091627)) (lf 3473789)) (node (node (lf 59926403964941) (lf 6862972516317008347180) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 1126030756914511905) (lf 5436448841) (lf 5436448841)) (lf 17047404726) (lf 981891932425502760))) (node (node (node (lf 82209907429036952849072136) (lf 8855148803294062952464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 9372026963314640552008) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 945837291111792660) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 8855337958876459368472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 1062926485121409036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778273) (lf 8781596019677272358938) (lf 778273) (lf 778273)) (lf 3457353)) (node (node (lf 1318945) (lf 6641611579735509680158) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 141303216980010) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648379043718479918) (lf 1126015363751493706) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 900827137522073616)) (node (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1125974681820938248) (lf 1728595) (lf 1728595)) (lf 8389615707) (lf 981891933230809140)))) (node (node (node (node (lf 109962438246537) (lf 981897981551394894) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703057) (lf 8043708253324154880046) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 76969169731596) (lf 14832804051) (lf 14832804051)) (lf 14020102025498287898684)) (node (node (lf 29139004497941) (lf 6420169582758764707864) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 9372062995410194464846) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051418) (lf 1125982378402398230) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3195173)) (node (node (lf 120409073885339) (lf 6346436651858344083484) (lf 120409073885339) (lf 120409073885339)) (node (lf 178125984563269) (lf 82466190925846) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925315) (lf 115454224252970) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 12215238824) (lf 7379481348182792060968) (lf 12215238824) (lf 12215238824)) (node (lf 130306155323533) (lf 1126007667169984545) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107241) (lf 878300893853155356))) (node (node (node (lf 42334217805837) (lf 6346364587667236257808) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363464596172608782372) (lf 8043708256622689763380) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564384979) (lf 738668409180684302) (lf 14564384979) (lf 14564384979)) (lf 17114816703)) (node (node (lf 810733705035423890) (lf 6862900447727854010392) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 882790193923702810) (lf 16980353243) (lf 16980353243)) (lf 3522861)) (node (node (lf 121506572230805) (lf 8043618171436002656284) (lf 121506572230805) (lf 121506572230805)) (node (lf 113263121064130) (lf 1157552657918656538) (lf 113263121064130) (lf 113263121064130)) (node (lf 1117024664621220008) (lf 1071972167417741354) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375481)) (node (node (lf 15637749897) (lf 8043708250025619996712) (lf 15637749897) (lf 15637749897)) (node (lf 114912858267791) (lf 141303082745930) (lf 114912858267791) (lf 114912858267791)) (lf 16913465524) (lf 900827138461597726))) (node (node (node (lf 113810124972175) (lf 8043483056850111528976) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292311) (lf 9372062984415078187066) (lf 12819292311) (lf 12819292311)) (node (lf 8120901717) (lf 8707556838504631844884) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 118209782145171) (lf 7600842268271616311320) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 639588115115261964) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 7748515301152875118618) (lf 8523603999) (lf 8523603999)) (lf 3195205)) (node (node (lf 86441664234464075638292494) (lf 6420223629252828135454) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128106595147973) (lf 10804936746) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 945863679390859332) (lf 139104396091565) (lf 139104396091565)) (lf 3408255)) (node (node (lf 130304007577765) (lf 7600869300864496861228) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 693629114372014088) (lf 5436416017) (lf 5436416017)) (lf 1693423836756377656) (lf 918841537910636588))) (node (node (node (lf 114908697059469) (lf 9371720687753653223440) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 8043735291414593568844) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 8781596016378737475604) (lf 52232909905947) (lf 52232909905947)) (lf 3293461)) (node (node (lf 119307280507029) (lf 9371873814539030609944) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564833) (lf 141296773971982) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 90164919877668) (lf 663585) (lf 663585)) (lf 3391821)) (node (node (lf 270353) (lf 6862999530218191224862) (lf 270353) (lf 270353)) (node (lf 8560226109437932765320) (lf 107762944606258) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735727) (lf 981891930814890000)) (node (node (lf 11142328850567662002190) (lf 8855364991469339918380) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410953392339) (lf 945830694041829384) (lf 120410953392339) (lf 120410953392339)) (lf 8523833403) (lf 981891933365026870))))))
set_option maxRecDepth 524288 in
private def p20984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c0df853a850b0c3c037865305361954548865915160c240fa89f70a9a378a029c06f0536014c0afc309061e07b20aeca870ce5014e037829b0ca6207432b8a8f0caa2a4432c8a8b061e0c344fb854d17a214942938a69137a070c00b888d00a6252c0268e1280df01bc32b86590a76195c3298a8f0cb22a2c03789bd0a4e05745c4881d0a321424290854517762f4c2da8bc71b0e2ea41e483b314f905765c48b730ca60c241808bd5052e0a24526406f9c3200dc0c486530cae2a3c32a8a910cb22a2c324806f14d20f74292815d13ee064c6be415d8432153415781db0b3a364c35c406f9c3200dc0c486530caa2a4432c8a8b00de001400b888d02fe087c1f080790ce2197435c815d147a064c4fb854d055e076a0aec65300de006447e801702ba2232037ce19006e062432b8653151e1954548851506220c34037888d02be252c02884b90562064c51e8267047e027404f8e20847f05ec6d5415f8a320c3c188808b00aa386401b81890536194c32a8a910cb22a2c32485150a1e0c34184804113ee08642a682af158a2b6c0ed86b70d76066c3338661049e1a5c3ab81091632054c30f88fd01de042c27a8b2d02be05944c8406f9c3201bc11f8193009908fe329817f1c3200dc0c48657151e1954548851506220c3451e82ab04ce057447e8109013a090c363865f0d2208fc6f4894a847f195c32a80b90b81057632b8653151e099c32a8a9105561964545821f02fe0624324850f06220c24231815d013a027c4a581530da619743628751047e0a14712c2f70daa2a1e32f87430bbd0a163298655152219247128991022e04645268a87050a12ac30d4e258ca620741658dd714991b4e32b8653151e099c32a8a9105561964545821f02fe207432486d305ee375c0018a4d022a0b2c4c8415d8cae194c547846304ce195454882ab0cb22a2c1f0821f02fe386401b81890c921424188830104861b1432e86710d121b4c03a80f505ee0154064815d02ea264270cc29b061e0c240f886530cae2a3c32c8a8b1c3214945348527137a387c446829b0caa2a442878311061227dc2a68af90072252c0ab8e23849e066a70fc51906220c3c00b808c9c3338643298e1b147a195c32c850f06220c2412781571296387c29d4e21821223f270fc6531c3628f470c829b0caa2a4432c8a8b0a320c441878193038227dc04680531119387632c8657036a14ea70dc6570caa37ea70cc3090ca6195457a881d0cae143c1888b890b7e093c0ab8b17129604cc59f85b51bba2f1a6f7c45b0bc50a6e32b8653151e1964545865506120c042b4829b1afa158c2a18daf0a7626f414b85271bde2932700cdf903190a6e6be80370caa19642b481e70a92194c32b830d0612158c2a185bd0536252c05e825095a71a3c3a986888537194c32a8a910c92143c2848309060205ec25c82b10c3e1d643318695026e042c14d849f149a0444543413184da3802029c131039e153401c805315f12b465698ad106962b6237bc5e306b21d1c39b86f69c2f196432b81930a7d1ace33286b29c2b02540014e139bc2000a708c6571c1f19542de4e0d866e382e1908e098dba1ba2703c21f07c201e2702c21f07c21672701c2ab0c3d380615884b90bc6187c3a08dff8ea61d426fec401000537ee11d85be9bf31a94372c7110dc937de192837a9beb1d143aa4df38cae37c632985d09bdf2e245b9828917a937b612785be9bd710c42de4de9897204e26f3cd950e81379619285bc9bc72dd457c81d116a9378628783110612055c04881549bbf2ec41d98bd8950b196432b8a850a962aba334c74b0cd1361618c8d849bbb02640014ddb9b7e1b521a1c3170685372e1f58dca9bb336f409c4dd78236000a38cc5010e32105a389c5010e2618d26eac5011b2e1c4e6db87129ba7197436282429ba336e431c475b8eb61d743a74dcf83060adc16b83129b9b08840f84dcb864a0df22d7c65907e216ba6e4c6590b5d371e25d84bd065915de2ca85769b8b0c541954db99b720bda6e1c1930385370618b80028e3b199438e4dbf8cbe1d0a6dec5010d1e1d4c38a4dbb8306132c02381548e331c543a987088e03198c38c85008d7b12d42a881db07321af438d87009b731b446dbc75d0eb51a163a686849a27344c2428d0e9b6b19743a085de9b6718fc2e84db18a86159a6d7c2290576064c0f54dad830a10e428a83129b5704e412186911b531d143634da7857608a41894101830a04020b7c18102dd36962a185209b472d845af83129b430b5c14a4d9f849e2c3605f8b0d0189367613e8b0d88e210e2585cb0b161a0c4a083c18508ea041a21cc185020d10de21c84370a01366e2a285209b330e1c1cb433d862e0cf231cc64b09b618e26cbc64b0c7136563a9868e9b271d4c39946878e5e1a1a6c8c6590caa194c550856f15351bf628c8311061e011404446f18e221bc2353c73d0df9196e32d86a68cf31d2c33c47078e5e1c1a6c7c4210b791a763a5869c9b1b02c40014d8b8cae195418683090b7e09446c4c6570caa10942de4b7780f601a259ccbc3006a2dda59acb391b1200cc59a46dd8e961b726c4c0351671361e32b86530896173a6c2c4210659360e20185bc9b030ffc2de4b39967200c45b54d7f871e0c8a6bec6570caa16fa375c74d0dd51ad639e86b4843b0f7410e85290b35) (ReplayFast.packedGroup 6 0x385c0c98003132202d458b40ad8caa194c32c8abf056201c432e87510972192430f8657157a1b140c48073148a05ec3478a7d106a0c3c1868309060228240eb8003016a2c2a039c2670485003632c865300e219740398aa50a320c3c1888211011a224c3a8868f0caa2afc15884b90c921454186861f0a92034c04e81091206027c522800d1c3a0e14192805300760a6c5638193000e2742006c6530cb20c441868515013a0424481809f148a14641878211011a224c53b800d015a064c01c8a0881a7194c32c8519061e0c44108808d1126195455f84b902f6143c53e803b050a0ebc1928a770862194c32c8519061e0c44108808d1126145418681091592002448140738ca6196428c830f0622084404688930ea21c243478655157e0ac425c817b0cae2af4324850f08be187c2a4807314fa105c01d831b075e0a12039c6590ca61454188830d013a028403940ad8ca6196428c830f0622084404688930caa2afc15884b902f614541868139158e027400480738212240a038c6550ca6196455f82b102f6084432b8abd0c92146428a8311061e1a243a08a2d148a01c4481846304da03dc07a8005014202345528893000e00244e88a7700e606240c98a09007202b46de8384815b085c18d832500a60f6c35e40738c920c3c1868dbd038501c63298659145a291441a851506220c340388105015a000a038c7410422194c32b8659157a192428c8311061e035c555845b00e2224c04686fd0026274413585e080e3194c32b8659157a035c555845b0e2a1a6432a8abf097205ec108864907be0bac13589d11be6034c06c80fb132a1364280816300e601c456343df8ca6196406b8aab0e82194c32b8659157a116c4db40d386220c3428a81090ca6195c32c8abd08b61c5432a8abf097205ec41a8649003229dc1ef850109b22654069800281af035c6d54a2d8d12194c32c8657157a13744818a2d08b6117c5558aa51b561454188830d01ae02bc0824a2d8ca6196432b8abd04ce1d044dbc6490bbd1bf600980151321161e3298659106a014c194803b002a224a26ec26702f6118c04f80f48423195432b82110b7d10060be84b9013e29f2108c6590cae084429d86590ca6084428c8b8b0a2a161c1c184011bce265432b8abd17a6240c136846302fa195455f86490b9e177c2de833b0e860c9454e865f00a613741e887171b851abe39b86ae8b0f10041088bd3003601ec51682d10422194c32c819700821bf44ac80530caa194c32c8abf056212e46f389950cae2af45e9890308c600dc41a86490a1e142418783010342148410685450b0e126453c8ba9156510061088b8b0ca6196432b8abd17a6240c1368463006e195455f88350a321454287830f061a0c24180838506f6001400d807b03422e24128819700820834001895909720ac44db80a1154a10cc29084010b0e0d0a4dbc17d136d2e2632986570cb22af45e9890308c605f4324809d17112e2e5e9802100190846108809d0ca6196432b8abd17a6240c136846302fa195455f8649049e1d5c51685df0e82197405e895909720ac45c54a2d8cae195435c85bc8423194c32c830d061209440c98a09042237ca168c6570caa363a108c6550ca6196455f82af1bce265432b8abd17a6240c136846302fa19240ce8a2d05a20844712468b8e8a1a2a6f3c6530cb220d400186530cb220d41808509062237cc13081711bd2042c32b8abd17a6240c136846302fa00dc32a8abf0c92378c4ac84b9056204dc6f385de9bd3024400146d58daa0bda6f1c50f06220c2408a815285170a2c52d4ddb9bb60bda6e1c4b50a0105760ae80789b7b148c2f04bd397a636ac2e9c6530cae035c06a85d28d9719943654dab8cb2194c6c9c83500052f4e32c8653106a000c188830d0a2a041432a8657015e02b42e04bd18a92187a5d4c17b021e13546de81369717192428c850f0d1e1d4453e861f006e15241d74b8984da177c07c8b558e921c6c3464ad5842a1672568c6590ca608242c64ac5869e0ecc56a44f984ce380c27c85e294fb0ac409c4a798cb2194c1ec83d1153929c6049840894d3195c32a8deb0cae194c28c851506fa01bc35d8a6914f11aee35d8ad1172a0d3c5cd4a6980de2b14187830d14d2194c28a851906fa29c4212806f13222e242da8bc69323196432989910a4a29f24c8c6590ca6264453b4675861e0c346e146618cc219d2562c657081e383a547cdf50e150cb618a832c936f03e456981388eaf384402986590caa194c21289b70a3e20d441b85630a961d5a545c1b3033126de4db8d7c8eaf2f2c2da8b8a8d772b441aa86ba8537196432a865305361d5c55f4a4d949a16fa543cdf9064129f629589d094d3195c32a8ded038529362de89b7816a000a4c8c527136d23f6292800915b102f632b86550b7e02f42de47578a9e283a14dc6590ca60a6a35dc34d1751003632c86570a7e194c55e890313a229dc295800d15b10a6e2a585511411057e32b8655016602c42e0406f8cb2195c28c851506fa14e2029c06f0536194c32c8a8b0caa2a44029854d02be27da029c6bb034e014c32c86570a751aee35d8e108da7199c18f46bb853601bc5aa86570caa103c35d8b9d1bf61ada35dc29b171601bc5aa86530d7228f411e843116311ae618683090862094235bc3230ccf37e40c744f58cb2)) (q (ReplayFast.packedGroup 6 0x192400a8019112e275410f83e10a4e17743a185bd0e8a0c943398a91007601e2108c3dd0a4a118437b40d3962e2e6c2088bc6815b195432988370cae293204fc4b914fa0a1430f40098cae195400487571bd6116a004cb35062e385400440718cb21954056805280130e440048af30b6a2ba2004c50f0a320844184831102ae0e44038830d08b6195c32985cf0caa16f419283ad0a920c3c2df86b9032e06cc04686590a72100428a81050536034c24e8039013e00244f9449d801a195c329895b11fa2502069c65310fe034c430409f84220c24287831102ae0e44038845b001a195c329830d141a24c404f80a113c6280c19289f30a4a2b6470e82508537236445a8039109501c6188830d0a2a0414184850f02ae196432a86530a320c3c029856905362c645968af900e2127426c808d15b603bc42544d9862e0d84194449d85362f2c58c86530a2a143c2198b9d0822255401f8a028723084432c865505a2116c029856905362be45ce8391177d116e28c850f075508463298311061a0c5c59a8309061e37a428a8003012a0414287815708be116c45a817b0caa241425c82b1021607c42a486490c3e1d643318695026e026428c8211000a1484046855b109600ec029445f966a0c5c0018099012a2c8c2da8b2888b703b418b8b351bd2000c04c840101de084632b86550a2a143c2df85bd1b5e10cc1088ad70b6a2b3a200cb0f0b6a2c521efc40f0b7903d60be826d08c603d45aa85e2826b12e4158861f026a0a163ac871b0d2908461b080208263199434d40d3801a195c32a86530c921454188830d01a6042401c8895112e2224425852508c204c2069c51506220c3400e810501b637ca05ac00d0cae194c52f8527135d01ce0388861007e21fa038c03b007a24c2006c6530cb200344ac82111bc2364a006c2110ca6196428c8311061e0c341848301001a0324039808d1b5a224c481807100a600ec56380ef0eae2b82056c56905362be2038c5190422143c1d685490ca6195c32c8abd061e0c04184830d001a03240398dad120609b42318655157e0ac425c864900e101ce32a86530cb22afc15884b90422195c55e86490a32143c00280d3154a01cc481846304da02b414283df075902b60bd86550ca6196455f84b9056200140698aa5015a02d409b8211061e0c2401f8a0903e2194c32c8655157e12e4158800501a62a9403989030cae2af4231826d0c920f7e2a4807180e2187a05ac68f0cba1d043298659000a034c55280731206195c55e846304da26da039c0ad001a032432a86530cb22afc15884b902f6084432b8abd0c92146428a850f06220c3c1868309020a02ec04e8a45026a1a4434a865f0cc61b1c3ac80730c3e06242a481f5016902b600680c90cb2194c28a850f0a120c441868301021605c44ca810f1566126c05689031b120412069c00d019219543298659157e0ac425c8657157a192428a850f0a120c44186830108be0f7c0858171132a043c559849f093617bc1fb861b0eaa197c3858415013a028406943df8ca6195c32c8abd08be195455f800d01920ac425c817b0422146428a850f06220c341ef8903020a027409a86910cbe1c2c20b831b07561d5a1efc45f02f609b405080f915a604d206bc30906020a5a069c105120502b632986590602142400680c9062205c44ca8655157e195c55e86490a1e118c13680cb15560ffc24e85ef056212e430d80719b6a1d42006c6550ca6196455f82b109721924038865d0ea22f4432c8653106a02b4001817b0caa194c32c8abf056212e4038865d0d1e04e404e821115c6003418683090ba6240c1288401148902b605686530cb20844184830f001a07d450481d703b22d0a056c6530cb201c432e87510caa2afc15884b90c92187a006c0710cba1d4432a86530cb22afc15884b90c922f4405680710cba1c2432a86530cb22afc25c8211106a195c55e85190a1e00341d7831b064a2a9422f80d3082d0036038865d0a2a143c06b800d07be36ac22d87570865116e049809701322c1c0998b1c87bf0034038865d01ae1a3c32a86530cb22afc15884b902f6084441a85150a1e2b8c09c809d053310cc145c0970005003600680710cba1d4434786550ca6196455f82b10972195c55e86490c360a2c2c3890308c60f7a145c5ef0caa194c32c8abf056212e40bd821106120c0409b810b05320a2c57443df8ca61964324800d000a05ec32b8abd0b0e240c13680f70d1a198c3a485de81af014c3a886550ca6196455f82b10972195c55e8649154a117c30f80d70e121a3c25c817b14fa0e5420b40d78cb2194c41a80d38142035a056c0710cba1d4438486550ca6196455f82b10972084441a8657157a192428c850f14ee11840568aa50c3e152419583af00a60c7414d84170b82064c06940b5875a0a6c02940ad8ca6196441a80ad01a602d4522809f01af240c0018311061a027428a85d30209034e10886590ca620d432b8abd132214fc5958af50266385459f40b580e219743a886550ca6196455f82b10972084441a86490a32143c0c98a090c36187c2a4829b050a0ebc00184210bde01c432e868f0caa194c32c8abf056212e40bd850f0a120c24180829714b617ec559849d0216025409b81d7164102b632986590caa2afc038865d0cae2af415886c5031201cc5228835015a) (q (ReplayFast.packedGroup 6 0xcd22edc00d0cb2195452885f51535145e0c985be88ff2d945b9834b16c501664c9805911210ee632c83b908fe14ac2938a6a88ff196432b8a990a5229b2235c00d153e149c4e244038cae11aa1dcc6590cae100a1dbc65707710ed61db83b5175911ae235847f134a14944cf43b98a2e272429289b4876f0edc1dc8ba4876b0ed45e145d38cae194c0068ab70a4e27322cdc50f0a12127c04c84988b0f196432a800d156217d452a455b8a7e1bb2188c6590ca60c4229fc73d0e59145e32c865714e62abc29589c689bb16cc2d88b8689b32e3c26ac5b5179d11ae32c865708d5127654f8a230ade2a62240c03517750eb632c86570caa0eb223fc5270a52286a235ca2b134614ac50c445b812a0594075444d812a059409744378cae19546c044039382270c29289b28803196432b8a231442149450b43d98e9a1caa1d6cabb139e14ac53a43978c0217ec00443918bfe17e4004438185a22ee21bfc34b063d0c962b9857100190c4650b8a6f0ade29aa0abc5170a160af40ab429b8456022214cc3f50466022a145c37f0a260e02142c2c50c5d09ae1f584bd0a39087e328859a84230fcc04441f58306055a07ac22b03e1036e06d827301e9057623384e907ca147209cc5410b21044e08985fb046a336a087c17b055a00e409c40f78c9a12c430f40f588d60412065ce01064102b60f583ab0ad101c638d86768013002429180ad0caa194c32b8ac10cb21924188850f061201c406580f702ae2574087890504da118c2f187430e8a19cc39a80f51c3e14ea07ac17b000a148c00686550ca619241878309112e006c10f83e11c0a070407a8078821f195432980ad0a1e0c44004807101960dd432b88370a2a0c3408740f7801201c40658375015a19543298657106e0c4428a850f061a03dc482810f820a0a642de40f7806e01c400280090a461954329865715820034324817d04da118c2f187430e8a19cc07b8e07112d03de32b80710012032c32c80170a7503d601c854903ea283a038c0090a4602b432a86530cae2b0432483110a2a0c340848905021e032407a80710ca6195448288370622145428783091c2a054c4ae80a105322aa2038c6550ca6195c5608311061a02b428a8109120a118c13680090a4619242f187490e361a340be810f019203dc06587430e8a1c5c3a087530dfe1464287830f06120c6c168815d064a2a441088157011a257444b84dd000e00ec52389d51b5e01c2108c00d07b2195432988370c920c442878509061200dc70a815312ba12dc280839709362ae423e84811679057632a8653106e1924004852306220c3405685150212241432b8ac1021e032407a850f06122aa4050895d1c2a054a087c0cb0caa194c32b80ad0a2a002441b850f021e0d7c06985bd1bfa10ca087c0cb0a2a1464284837d05a21154069c6570ca6173a065c6570012196429c4009815a19543298657158220dc00683110a2a143c18683090012054c0658109120a034c53d8525162e2b640778e151655034e32a86530cae2b04188830d015a14540658109120a118c13683090a1e00240ab803702a620dc00686490a320e141c1831b0006047455c85df0b7a173c3a0832506761d4c5488aa10dfe0f642548d9881970c24056850f062200240a9810b0caa194c32b8ac1106e003432485150a120c3400280031bae02646f1811d012a29844cb8ab9020a0b2c0bc84d5120a09b423185df0b7a1cfc219875d06361a5c108816114f6032c1b0829a8013194c32a80ad0cae2b0441b800d0622146428a830d050a00240848385120a29ec2928b1701a62b64077828b1655002614286530caa25740bd86571582003432485190a2a0014135826d08c6043c292852714f627541bd80170012225c01b821f07c20572087c6550ca6195c560826b08c609b4002828512ba05ec05688370c920c442848301162e034c2f180a10e922aa438d868d01ee03240018099080605c459f8ab9021e265a135c005050a1954329895d02f602b432b8ac1001a192418885190a2a0c34482810507220dec00a80190012225c4ea8037043e0f84293826b00f2034c33b844d0e362ab43a48dee87230c4418680ad0a2a194c32a8905020a0a1432b8ac1106e003453d85250516034e32a86530a2a143c21980d315510a163298655015a195c560800d0c920c6c168828514f60f742928461072200141ac86f90e361d242ed4391801a19543298657158214945e38b17106e0c4428a850f0a120c340848ad9120a03bc5958003012a2eec24d8b3f090a2ae2142c2d10ca6195470d8a4712ba05ec0568657158220dc00686490622146428a850f0a120c34142810907062414004826d08c60e44548805107b212dc33a89d50a4e2c5c56c8bc70bc603bc3a18b2b0e8a000c38b80950a022cfc23f849b15710e4632b86551bc90a1632a86530cae2b04142826b04da275400c8904850b001432a86530cae2b040068649050a241423183910a4e275400b88970bbe00341f0821f0caa194c32b8ac108c605ec3a187490e8a1c6c339868d00f203e401d80a115220c9455443918caa194c32b8ac1050a24142318361000a0b440bd80ad001a192428a8509162e2f1c2f180a10e861d2455487450e360c9438b868d152203dc1ec84b7019210dc14dc45515590a16002817b0caa194c32b8ac1001a) (ReplayFast.packedGroup 6 0x14842a18311171e361c26a431180b20bde6c384dc83830c9432c86570ca61272069cdb71b2d02b619b843501a5016602c86590cae14e432a830f06120bdc05683751c3a07ac2b486911c2102b632b86590a7614e428c851506fa070405642f780b2387403783a5065a1ae46be41fb866a07e633786f280b301645b581f9004e2bba0fcc9d508fe01645e18b6b174a0c5428c85090792196432a8515074a158c194854307062f145bb8b03076a07f427c407784c2069202cc05908fe27545c68a170b662f6202cc059076617f202cc47f062a369402c40718366068202cc5db08fe146428a89d50a120f241ee831107060c5432b865300e22dcc5bd805900ee11aa02ccb7b0622194c2848301002e01dc0fc805500b20694130817483f301a457f40778d1e19642b785f308022a5a038c5db0a32275428483c90a2a0f74188838308fe06840fe81f903f614644ea850907921a3c002831b0a92194c00b80190bc617c4006889100e20f8401b83a500ee014c33884b50db20e62038c6570ca619242878309001a2a7c44888ff02fe0f8403b826d08c619cc038868b05ee03e4158809d03ea253a2f1c1fd000a194c187830913fe2c142b78b7703662bf40f58b5b03a228022edc47f0a32275428483c9062a285c27c859b806a2dea27cc655144a194c51385f3143e10062cd800287bb14644ea850907920d142fe83b307ba1004201c03516e50f762fe83b308fe0c6c28c89d50a120f2420181a107ba285c2ed43dd96e607e40fd8ac30d1e152432b86530c92145418683dd0ade194454f87390e761ccc39a84610d9e37fc6df835909f200145208a690cea042450088ff055e09b433145db97aa0c2418085da880714644ea850907921a3c2fe83b3068a11fc201834f0bc615bc50b85f113ff1964187830916f62b740fe8b0516ee06cc57e81eb16b607444ff4a17862a36922edc2970bb517f601a8b64864b0c9432c86570ca628ac2b68a2e88ff14644ea8509079214541bd85fd062211fc507cbbb174a0d2c5cb4a0d97622e841a58bd488ff145428c837b13aa14241e485fd062200d423f45fd93aa2ce2004c5f70bfa0022056c6590caa1464287830f061202b2201c403064a0ee2188c6590ca60c441928a190ada2872504c34b13e70c7c704833493ab196432985410b19274626382b702a9273e25d849e93930b040f849c7844e16aa4e1c2e502e5270600c827d021126de24b8099081526d6112808c936714141c149af89de0f224d2c169040a01b24d1c497013210323a9c1cf0ea5267e18c8ddc932f05c4036499585760884189499398962dfc105831292832504118832907da37224c8c22d0b5525761f3833e92b706d40d049599b7218da4aac3550bfd25062d78231045a065a482c23300d1240e1f7829a91fb0dd46e243bd877a20d244bc4211b8922561f8846d06f5123e24784930a39224e03e80488e2b024409d87090252030406282910526060438a48898282049a387c5450e1d21862ca852c909706e40d0483586b60cfa3aec1d303211d5e1a783368ea7069c0cb4751834e068a3a6c1b303291d2e0ee81968e932a2c0d9824b0342068c16f83128e870a443a147458a8a185430986410c4a0c4a123c247036206623a1c29306251d0626682c503e91cf66ff861a8407080c39bc1af03411cbe1d1832c8e5b074c38f472b8476170a394c3e704623722390c38f08220c8a38fc1a903191c7621a83b106851c6e10481a08e2f188c309471584f20c4a388c1f703411c3e18a85208e1b1514385c3170a41185e30b85930aa51c26048813b02591c160bd8dd8813f05ec04f423f855208fa37cc4ad17510ed62b583b4826b05ec09a44f98c9e13e2328c65115a91b6e13b8da68bc3193c2f0413782f604da31ac64b0c6918de32586368c67192c31945df8c9e177a03cc17f00f101d60bf80748b3b19442ce40f982fa03e230dc64d0c35187e326861e8c33193430c461d8c9a18722ccc6510b311afe36d86be8d9f1c6c37c46c38d9e1b0a340c6cf0d0119be367866e8cff1c4433f466d8e2219b237fc7370e091b0639b86c08dfb1d1438546f58e8a1bd2364c7450d911bde3a9870e8db31d4c37f46cd8ea61b3236bc75d0e1919f6397867c8da31cf439446c78e9a1c82335c74d0cd51b163a5871e8a031c5c28046bd8e2a140217bc6d705ed1ab618a800282c305e40b0407782fe01da0b1c17902c50a1632a82848537061c14d4211830e084234dc2b51b9903de15580f68d2f0c645384695862a371a348c46d1b951a3e1928d90811b061c046408b830e022a0a9c18302a50ca618a83288113061c0444151830605420a7c183029d05560c1815482eb06040ba4171830205c22d6c6590b5916ae32c85aa8b5319642d445a78cb2169a204c3190811101e18c8406880b0c64202421d8ca20872193c315064d0d0618b8340867f0c5c19f440b8632102a206c319081904260c28108820706140814105830a04120b9c18102e5191e32986468c5f19543174299830e0a6206dc18501b51a361608dba8d131d14356467785ee140438e86d88ccb1b4417b466385ee1b6c36c465f82ca019a32ec3c506850f3e03d804c879b0f3c28383cc8bff0e3c18f44f5881e0c82037c4f500dd17e6375869e8bc7195c329800d153e149453743b5876a0ecc58145dd9c16)))) (q (q (ReplayFast.packedGroup 6 0xd408d8b6e890306040c1830705fe2ed408dc0990236120236cc6d916d200c459b46d9806600d459946d58bca16fa345c68b0da91af6158861a8d771b7434e83210146063a35cc5e50a791a4e13981a280c30fa4030469184ee09bc0d1468f83ce066a226c165089a025409381f3898207d20f7c1ef060a07ca33bc26f033119d6117822300d10f9e18b857d07ce0f22339c4f302e919c62368465068119be0f281df05a9199e0ee81e305a9198e102832b80ca0b840d2415d862e0cec0ae832909860caa32cc3430b9a163a2d7c5af12ba372232bc33f0686119c1c246558b1616b41fa801e84b7096c0d2465383460b7c13780088ca30e141a04649897e18ba030c22500c202222fec47308de0caa2f8c2271b91178e270830108ce1194195415d82ba13a419584650601136627084d88bb716542aa45d3899607d22cdc4c703e916660cd8277032d162e1f885ac8b0f08240d2454d9a9e0d346a4452789860c02292c1970576066228ec1b50345146615e819a8a2f004c084451589de191a287c66f0dcd142613e80e289f303bc00844f588d614ba26ec1bf03411366233826a89ab09c424b449d85c203842768174892f08a415a82d4891f06d429e4185830e06140d9801a89030a5c093447f8b6a2d7a23cc3e70b02089c2d6446b8de21c92231c5670aca11861f685ac88bf16342c88729034110de16d84e7024a05c2201c54d0431100604b844f08110f8606c810484cf099c2ef4219843216621eec477050204221dcc47702090ede028804b0456022a062c0c5018209e421c43b5837a09640d14009801226521d6c00913250e660048714870300243a4432580121d12189c009091d0c3e004874284d70024135415d80120572186c0090db50c260048dce8603002428e42d580120c4a136c6670641070629687530aa9003613081a28013003422f800882bf114c1a140bd89be0b54389405989be0b5433b400d8382195c32a80bd001a09b41cc811b1b06057a006c00d00b2136217bcdb70c6d057e32a865306120c0414a86108237026424b8128817b02f400483170caa194c17b86110006143c184811b02bd0bde00483170a1e14241848003023a054c049849a82bf057c0a940bd8a1e0bdc18480bd02a50bde02c826d01321362168c07b0039070602c826d01921424180817101320702136cdc10011070626c86550ca6048c090861080df1984349405985ee0022006cd8700130024006840300de003401a81c0801b0c940048bbb0cb2195c29c80591c3a2d3c1a2853b034e2efc5b581d3031a1a94372800c83db041400e40d782760142056c13b01220312029c6d10aa900260568059070202b4004852300b2196432b86550a321454287830f0612035c02981c107522d8c1bd838f14c629944f8852703da145c4d8405381ae148c28c851500a60dec0e0c2d10769014e06b80ad0012195c32981c105a22dc42d880528383016428c850f07522d8c1c786590caa298c2a68a6681af00d405640538b9e0b4418a85150a1211541368df31c2a014a056cba5001202b437486dd001b195c32985d10b9e195428a850904c2115416885bd09ea2e5a004c6590ca6146428480d7001200342a2858b15a20f2a006c0d7001a0d1402c86590cae194c28c85150a1e14241e48b390382173c2e8830d033a09842ca83b908aa0eb41d982d107522e541c78a88875b035c28486530cae173c28a800d0a320f2459c81c10ba2098422a8345033a0ee42918a0f174a37142118ac501b60082004c0d700110e5e229834081bf1cf435e400d81ae003423c8523068a195c32a86530a2a1424004860d0ba2173c28f80df08aa0b446c48d8b0d76036c1c840df81be000a186c05907022efa004c52300122834136c2d109b1003606b852300120c342cd83990ca6195c2e785d1001a362406d400d8a32035c28485250a560e6418c85210a8a0f2432986570b9e1744006846100120d1432c8437076e240454b819d04da136c51485df05a61cfc6db8634872306cc01040538caa194c28785090612014a186ca0f05a20c3206bc0d7064b361c186cbb90b6a2e1206bc30f061a0c2418080351b0e2dc42da8da280a7126c6d086108013002400685f10012195432c85ef01ae0e4452c4009801214942f786570ca60c2418083910be20a5c52f40098a4a0d1402c86570caa1464287832500a600242a78a8d075237142f786570caa194c18483010b9e0f7455a8397052e2972004c00900b20e0601a8b7480a7195432b8a0b00b20c3c18485bf032607b2004c5250bde0d1429180590cae195428c850f0702283c5cb83a9062e0d040298a8d063a2a9c1ee80091569014e02c8bbf0bde152c02985f308022a121c0c5b107010c961a286570caa0eb4294852513a502d60d9819680b302d402c848116e5016632b86590a7601640ce8df0816b148c02c86570caa194c28c85150a120c241808df30b9e16f419285410a86067414b83dd016a2f145c785b5179e361c168837b0792377c1dc43dd8a1e14241ff8498864b0c941ccc3b5073216d401a8b8487330e645dc43b596e216d45b04399806a2dc2192c3190a4102d619280b5072e174a192c6590cae195419283970be6296452e852713590c9632a8587064a149c4e585f513550c9632b8655156a17d452b431181ba05c202cc059062e) (ReplayFast.packedGroup 6 0xe0600085210132112c3798035005e289c36c8b6f19990cee0008521167e16cc291831b078635dc5da833b0682091c038865108da179c2e786030b790cee59f80010a4216cc1e18d770a8a2afc2ca8bb51a6a2ad4064809d0a46152418d8443048e0414038802d004e3154619833b067e195c1f583f3009a198c3334071816a01c411083808677032404e852306760efc59a85a716290f0e00085210132112c59b8cf119860d0c3798b6b16560f0c0168c3c967f2c7404e810b167e1bcc00085210b6615245a6803100561b645b78c42969b151c32e802b18ad2cfe2298b3e83830c7c36f86e10d8e1b440e04ab9969a2ae45b88b73806a34025b8c099006a32ca5a6c0330b6600046878d0b169a33fc22585210de600b461f8b6f96422cac5b5c41b0bce2d962028b638c0a16f25b0c44b06852d6e5ad8095012e33925adcc850132329a5aac0331949018e0af80e900c601da5a7c03519252d0e5a18095012e33da5a1cc8d013232ba59fc44b0135095e12b89d4967b34ec04b8c94932b325c04b8d3e81d309842298397034626540744b398d3e16541a286c70a592cd6604890118650e9e1cf83a6961701ec480804b06ca2c2a599c0ef01512b3e0198ace965b0d5427c45e38bc62182595c3010626107c2024b29835229ea591c3c3077e0c02590c45107860d0a58ec0311a692c6601a8cc0962f00d468f4b1586aa03bc47b4b0f997a02446324b0b82860c02486c90d003d2c1e0198b05806a33221e0c45107820d0a38ec0351a350ff60138c1a87170e2c38e83fc960700bc57e4aff805600b46614afd805a347257cc05306452bd62da8af3806a32f2577c02b18992ba666880311a3529b61e282090e362ba4536806895d30f14104871b00d2005c19f436988860da41a04ae38baa1456171851495c30d9c56ec44306812b6e6a9809318d92b6664d808f18d92b5e64d809519a52a6654c8099012e320a56ac03515a7323c04a8cbc95a3334c567c0311a392b2601a8d2a958f00d468c4ac5806a3312561ccd3012231b2560cd530132334a55fcd75013233ba55ec5b51abd2aee6b8809919d52ae66858099196d2ade55b8099012e322255bccf3012a32aa55acab50132025c6434ab599d2025465440a782f605f40534ab3806a2ac65588093012233a2558cc7701323172557caaf0132024c62f4aaf98fa024467a4a9b9536026404b8c8a955b34f404c8cc895571bf420a4aa9804a308a553c02518692a9652b81a90cd61a7c53d4aa198c6024c6854a9f8b6a342a54ec02918492a6e656809519e92a6664e809519a92a5e2d98cb0952313c40b84a8d98de024466a4a8981223312542c5b51a3129f6104845e8423006c108802094f708f40c744ef89de173a53cc02b199d29de2ec852e8ebb08f43ae4a6d845e29b253ac07b003529ce12c81a494e300ac66b49f3869a27ca537c34b17cd29b60d081a504e2070a235c33508d62182511ca230aa9297652e869e94d716c42da8c5085ff0bfc0544a69869a299e2088a4c920301ec4804a65869a0cd20fdc34f03f6295a480c2d11202007a531c5030a1a0f22530c0311a61297e516801a94bb19ac52b405380a61b8252dc34d0bb9296611282d4932710440d4850f81de0d544c9850f0021295e1a781a909f10ce621d833894ab01ec5bb806714a30b940b84a4d86423824523437f86961a7436e86c5031a0dfc2a7852c948f10ec19b4a45882228be21d834b1c1928b6080810508ea007a515c5030a161152514c1a704d90e9e1d38300944f00d40198c3a944b04ec0604a0f857a0aec5078305057a0aec045804880b305e402c4a238da21a82510c25d143f081c0d24a1d86ee007a50dc2e70ba128661d48050941f01441f78048941b0b5c16a49ff85ae27fa505c2b702a5142612b8509034527fe16c81a493e318ec30649d58376068a4e9c2730209272e02582c1009907a60a082d483c307a40f082d493831d440c749b1837e00824d6c34b066d191e37483368b1303b400844d58b12175a02cc64b00b1001e0bf8006817b05e405e4325862a13520c0c1810649027e158809e89470f8c2514215842a191a33bc2710ced04d632681348d7b12e435e40af88e202ba4d5c4311b890c1e1b8830687c309cc1f040e185c203821f3c4ef07cd19ce17486728bfb0c542fe43b985020ee24cac47513810a16266828493270d54190490d800600740488095120309f408248ff87d20222251c3e506511286251850309411a2e0f381968c8f15c410f44ab89ca191a03cc5410a4101be037807884d312ac2fd848c800f09a4003421b8bca14e20c1c5e50a7506060c0818302561b6207ccdff0c39001e003821b0d1603e2057c0af0209224604980970ea706fc0d180210a7a09cc1dc4717897a1c5a328c6f30ca11d260bd817f02f2213400a890c8e8b138422a474384f202ec39fc47102111cf6260815481c3038427681708e67008404547298456023238ac42708560c02389c2610b0d1bce1a083e506851bc615d82508db7150c30a46a38a861884309467d86aa06a438f852d0bc71b1c34f451186c20d0226ac4bd1b8a0fac2f144818b7a09ec2e2447f85ae066c26a819888330d746e243078832371217fc67d0d45046e08d847f006a16d45c141878a3614441d481870306012a08dc18103060c1c17f86d90902)) (q (ReplayFast.packedGroup 6 0x148401a859e8b87172c2e1459f9aae150c6ad4553897610ca28dc22f011511f6536859f02bd0f7e31085c4878703bc0674395836a065a17fc5b501520bfc6b98381067716cc6bb42ff8b6a0bfc064833b013a026c08580a9072a00d45604395870200d4556438b83ce0e9c1e7433b8b6a0cec1c5838115810e2e19d85b5015234f21c2c5b3181d0cee01885b501522abc1c085b307150bfe05480010b6616d429082ff012a0e1419d8cf8870b02a42da80010a42150c69e803115350e060008da486d7131c21942ff995a150c6584063811e025403140df970e347a054c0df01520fdc17f860281bf037c2d980010a420bfc054803108961bcc5b48d3916d62cac590802b1885037e17f80a90126026406f8c5d070a1b9c661865b0eb90bfe0548ab90b6602a4019838083ab288c0c640a9815207540198d1d006202a20eac5b501522c7401980a983aa02a417f8365962e354a17fc0a906ca037c68e802d189a074c5618411013a152438583c30ad6151c064831b01360e546aa836b0bca2b8423e8bfd1576069c077823b05fe06321cacb830822027406480df0b2a264c5fe8af9071a0e545858c2a86cb02a401a8b0f0e421b9c34086e10da2104404e802f071e152438583c30ad6151c064831b197a31041b28d2106d62c521b2cb5f013a032406f8549063616544c9855517d2073c0ec8369183e2404585807b06ca0ea40a18048878716c438583c31ab215146ad43c38b6200d459a40a98aa615ac2da85b30192037c0c4831b0a360f0c5588ce91a6a027411e81d30eba00b435286a118aa19fc36886571ae20dac2f283b515c2302455d80ef04a202a415f83de8caf2ed406f85950aaa19f41c6839518122c2c61943c38b6a032406f81890a920c6c1c78035005e0d4c622809d047a0f0c69d85e5076a2b8455d8251060a0afc4e185bd034e103c35b43c3813a16d406f8035071e195c35286e512aa0c7c5f7834506d20f0a32bc23d013a29ec0c881a7035207640d18bef184a09641b4810514e9154e2da85b30e16146c2a286628a37195c6bb41d583aa2b5456b41d58b6a075455a450f8002366a1c2c099013a037c0c4800108960d0c1a086f30a420d14190831f081e0e341ca838f080a306c59b84e3070a127c26084bf00a2171424086f0898b17945c285bf098a10ca23ec1a10402270a23dc03518810e2e5508093013231821a9ca890126026462c41c195c6173a0c2cc7301223362074c5d90e55037e0e08aef01d2037c0198b7a81d3037c5b880e90b6a2b62074c10b07ee0274031809a81bf037c074803316dd058e2d88d5a81d3037c2da80e900622b0a038c18500e103a62da8d1c81bf152418d80df02c603a40da81af0b5e0e3c20887210dc21a9c37187070716120c000835302be16d429085451a4e00b453543538b6a00d4692416381be15242088001063616c407481a7036a06cc386850f1816366c60640df82c60e3c20887210dc21a9c3718707071611f423d84830da21b7c363856b0a920c6c2da851b01d2069c0d9838f01be0d4601a8d2081bf165428788610aaa154c5658acd17d20d441a980de82c710442a4831b0b6a03a40d381b5036635542878bfc8263058c0988764971316d45c3c5b11a4d2e162f285c2876f050c1db4b7f96e22dee2da8ad496eb00d46474b718b6a2b5a5b7c5b5169b00d45874b3f98ea024466d4b359a4e00046cd8d24962b2b842f28be9157603bc11d80a896172c841b48b0a962716d45674aef838216d4681803519f50cee0188ac083ab00d419d41c183aa070433180010a4215143a9cac10ea616cc01a8d528ea700d46bb46639aea00d469f41c1838207543a98662958335042d98d1e8ea715ac2a487530a3600d469d4abb8b8616fc31184329387179429e818306c616aa3a9cd71176a194a331c1d51a1607545b9436b86d61d4a28dc1b50ca6065c28d89910305075633181d503820264000844b0a420d0c4e18abb0b062afe2f285ce9577026455f8a8d806a332a4e1cabb09df00d466341d589de198c0ea44ef8cc607042d989c3000214842a4844b00662b841a186f3169a15145e085e509de2caa4e1c0330e1b35e43868d7a8ca7256c0da81990ca6065a331c56b13860704331809915e6070433185b30701198e04c8abb15822cdc2d98a8d0cc5270e0e089c295b71a4400449c3959e00cc2b585b30cc6270c0188b69151b2b8422585e50de6173c31e8b2a938700c469b46639af614562f2844b0baa173c28a83428677331404a8c92830f00d40178c4482bf0f1410486590b0d03a60cc81970a4a068c0d08691044207c416f81870ccd018e074807700c6057c27889c283ab112c019833a838307040ea8adb0cc600cc54646638382075456d8093013200cc62d41d583820c6c0ea8663006600d4544ca8918d12a86640809119f1198e04c8093006a00cc62c438596d60c4a0eacab115422c742d985230002024c5898c79089614841a086f316d601c41c241c183822bbc33140df83aa037a577cb171573026436cc03315e5198e0e08603959e2b0219dcd590cba2bba0e0cab906760e3c2d980330702180c1a08345006a07046a085950e1a34fa301c5b30002114c22186031b36195e01a8d408c0700d43014071848e01c2301c38f013a34fc2ca81c1068a0d545f783c3805200bc61289011889) (q (ReplayFast.packedGroup 6 0x3dc03d83cf1076052c265827301aa02ac05783b902a60b142e040f7809a029c33d80f702a202ac05c814b010600540a486be829705fc0bc8ae081ef19ec05384c709961cec055814b0d7e03da39dc4cb098e142c33d8273014e05fc0bc810501aa2b8435fc1cf02f2004c00a8195064e0a3435f873b063a1f04001473b8f8a000a35fc7bf000519ee0bc817d014e19ec45f81c5117622f40e7819d0e9a1afc45b46d7930e07144bc428d95d607445a34243931607144be418192f607144c4414d83a6075c57340f789fa13ec17982f102fe05e40a78155013a02dc05c84cb099a21a4438886f10f2154407b87551b521bf4121841703160c74431801910d905262658151075602e46e2404d82920a340268013029a02dc0ca80ab014e05e456c81810f6a1cec3dd4181851a1b5c0a6c28d009a052413980a702f206040428309029a274417c81530a16041406a8a9b038a2b663db800295371ef400149d184e605dc16a82c5057a071c13981790f6e000c06a80af077217020a6c04d030202141468a0b057a01340c0828d010a282c0a682c5008600544e84a0b84e605dc0bc815305aa142c16f81050f722b624e8c2730b8a11c408280d500060ca418c84328303053c0a883050a1a0222026c149051a09cc053817f02f2219402689d101b6053c0a8887305f20c1415b82c5098e1304435887910e22bbc43a81c507f217ec4338bcd030208324e8c17f02f20524432828d04e6029c05b89d1033a219c0e2886b036e0c224e8c17902fe21a44328863032a1cee0c58031165d01360bf81790ed60a3436b817f02f2013443784cb029221943b5828d04e6029c505886b038a219c0ce8b09000501360a4838d0099100e0c58b50850f15a41fc8bc882930a3413980a702fe05e416084030ed60a1c39d850b0292232e56c81048e7705fc0bc876b02a61b5e0558002850f05fc0bc814f0e7a055404e80b710ea1334434887904d23684435426989f60bcc17884f70bf6186c3a787550dae36a4120828715ca00a4134428d82fa05fc0bc883b051a100e16080410b0214340aa428d82fe05e40be883b014e13fc17a82f305da13dc0bb8005117219ec45f81c51176067416f8225041a22dc2b5873b05aa0b1415e88cd117a062c0d586890e9a2cbc3b08735051a18dc20188cf0afe232a39dc17902fa22e4053826f016a22f435fc18b165e0a1c5a2458180820a6a0edc0a702fa05e40ed854f838a22ea10cc14f13a2030a0edc0a7043205fc0bc817d1076089403080370086076c461421982fe05e40be883b07d20be418282c1056e0b1415e8089117222fc46688bd0086071446188bb0aa206741068581116e06542b48a9a83b713fc17a82f102fa05dc0bc819d05be08342c088b705aa15ac34888cb117a153c10c818b0e761afc0ed4b1580f62c5208cc2e10232139c56b8170963b006c13885c2962b0b8456b816e9537062c5a943f587ea2a6a589c17f02f2132c260886f10ea2c2e18e83f917312c2606a8a2c95f302642044aef81b609cc0a8850b0982041406a840695c7062c55a4ae18ed6000a56cc0d500052b5e06e80028b870b0416a82290b85272611489c8936f045c33dc2b71b41170e115801a814f029c5b685b516b9029e5ae867b014e26dc58484250b861a5a4dbc23d15162d02342c4250185029e1298b5d014e2c242d98b79084a26dc57040a782fa05e4053467b96ba05f40bc825304762b5c58480a795b22c7c05386850cf52b6656c8ae1966200cc5b34ad98b662de422789a295af024c566c31900051a1634280cc95970af40fa4ac382fa05ec45688b30be622d2506c26f14191cde1008736957718842a186a30c1e139425d849a802319b43728011064203b420780c2957312ec2728300817702ec082448795722aec24284871ac12aee6b284891abd2ae66708cdf0906337255acab5197632e42418cb6956b344c24484871a152abe25e849e9523019454880688ccb0a7c332476587ea16b2365c6cb0ec919961328664954302dc0a94a9b84660222544c2df044e0b52247c5ed091d29d6210840893e315144f844658976119427083008817102c6e2495d87e2158a26cc29705b604a2205c32d09b2102a293cdc506521194293436386c6257429c4a6d824e139c0964a27849e066205ec64b01790c96192832c813f193404f43d3805e289a10ac3d3042929ae03d801e94cf04ec0934a23806200ac62345af846216ba385c5430e15270e15a82949323188430646a787e226422cfc1bf034507b658981ed16fd156e3108db088db15dc2ad833486a318842b241ed962616d42cf89c3148a16d458989c303da0b461a88d5483db167c533834514d2027406f872b0a8615142da80c907ee0c6c0f68029005e00d460f8c4117d20b4403d8901043611b413c8a2d0a261a9a0f6cbfd0bca086c236853d046216ac13b81ec93872d34561459f8b3e264e2da871d1a95255631f860e81bf16c42da83f71ab600d406f472b80021482390c199033606c4333470d84ba08140d24707945a29d2262c17902fa0332236c5e5170a131423685130dc7086c35bc53d0d4f08c42d5467f8bca16f22f5c5eb0a79198e0198d2e83db144c1fa81ec8cb700c46994603890e35aa2cfc3f70b3e0bfc05485b10c05195e0198d388c07349c1c08d228b3f0bfc2d880a90002) (ReplayFast.packedGroup 6 0x842082c0f7015601340f480a6816b01340ab80f70156010417080a702fa05dc0f982d5016a041411282230035055e07b80ab00820134053830b060609c4108815703e7045c10c415782ae07a602e81db82fa060605a8105820a000a0abc17d02fe20fc0e488448293210441f81c5108903de0558041009a0b840bb82c10b8602c6185867703d502ae02682e102ee09cc05582c105aa06dc07b40ab809a02ac0208177016205fc0a4876f0005052602680410156052408b81770162029c0bf800303921dd20a5c51f062a15942b384cb07da0eaa0a4c177009a010405882e101b202ac0bf80e102e2140c27384f302a2055405b80b905820adc16284070c2205243a6819d00061db43bf877315c61dba0a4c04d05c20364020817109e205bc0bb80b100d1051e0a68b5303a22bda058c0d905c2004c058816f028301740d040b1802609cc05880db034102c6182813d03420f8402e85130111010602682e102ee010413980d9016201ec04281e902dd02c602680410156036413982e1014e05dc0bf80b102e2045c0a0813b00061dd416a8a2d0452088c3b781c50ee102c602680410156036413982e102ee05fc28284e709e213b44e9813b016e02e40a3816f080e0b540018b770ef619d43be877f0ee608840cd83f90eda100c3b740ab81b20b84055811507c214140b84041809a0b840be817f008201ec3b3801b0006037408a817109e206745bb4041809a0b840bb80b100820214021825905aa0504162817309ce13c458a817d0a3e1e443cb87890f321e4c2b38551070e2ef2082c789038a1e2a05ac78d000502c602682e1014e05f40bb817f163a006c41f819d108207144db8844809b05f4058817902fe20ec08280431186010445c807b009a04ec0a08787014e05dc0f98dd7119222fc0e281db1176231406d838704de02d45888b81117a08f45a5410582fe05e40be80b110761e1c0268177020a19dc0a488b9058203d411582d506120b8c45f88cf03e6267c4648de90c0207d42e984c7065a1a8c4638b9f179a104458d414982f205f40588787009a029c0a48dd7117e06742a74149839e0414053867702fe05e40be80b110761e1c0268177032a0af406d88bb038a375c45f410582f205f40588787009a029c082813f117205340a482b7058a0af445f88cd117a071445d819d116e062c5a981f303020c9a0a4c04d016205e40be87871bae029c02680b102f205f4082813f117205fc41d878702ee22fc0e288bb01b609bc13888bd116e062c0f9899f025e2d4404881ed03ea174c14684c7065904fe16081ea820b05fc0bc817d016220ec053822b044a22e445d81c5117e01340bc817d01621e1c6eb40f784420682058c0f7016202ac0a540f7816202e405b804d027e04ec0558149002a029c35f89ab0899036e16f8a58816302c43a080f7002602c41218157020a066406d410584e605e423884c7020a07d406a82c115b1036e12180f7002a02c40268dc501b605e419e81f505821edc0f9840504d211361f783aa867b036c139850b099613040a2810501aa101c134822b03d509a60bc897312da25bc4ba8b0b12e1055e07b8013016209cc02682bd1596055c286810504a205dc0cb80f50b0219bc16b844c848703dc0098273039e090c15e819704a1090e0e780f7002a004c05880db009a029c0bc81950a960adc1348981130a25fc0e2897700c2260c19e82428a9703dc0588273014e07d42e9850b098e041406a86be84d3073c0ca814d02f20adc13487cb12d6263c0f9818b16a62d1414483278d462d62134c2b7039e06540a6817904d21ef44b081f3031626345a986a30bee2d62134c2b7039e06540a681c5030209a40c58b5316b2150c2df82878b92183a134c17912c6257c4b38061067a2594121c33115da07445a44181839e06540bc82890bf62d140c587b503e625a207bc0b101b609cc026817f02f203dc4338181058a0af42e28471020a05e40bf876b1c2907ce08e800283030b7c0bc817f10e605dc0fa85d303e62a2416a84c7099a21bc43a8877044221c420288790a960a1a07bc0b101b609cc053817f02f2090c0fa850b020a03540c0886d003203da0c0c1f5098e174c1a283270301090e16082b710ca0714435418182f205fc43981f503e6131c4388407162503de1398a2d01aa052a058c04d04e6036c05880f7014e05fc0bc81810ed638546eb8a2d10d606740e288668303013413980db016203dc0a080a702ee05e400a808500860c2416a82df03021ef40e287b8830305e405386d7030209cc134824308e238540824269881e0c74193899f173216d45be40f782fe05e443287b712e600540218e15133e000c4b6896f023a02bc4ba8971064e2c2a058c04d01b609cc0bf8179008e0104437876b10e63854082847508e221b41938af910e20c745928b9908760d045c8404d82fe05e402680f701620524134807b00ca21940fb82210582282a134c0f7016205241398179029e0544160850b0f6e232a0a4c179015602dc56c814b058208ac0208013033207aa058c0f7009a029c0be817f02f21e1c41d88b900820204160814f0e7a05540f5809d1192133433b8003119a0c2405888bf04d222f207bc04d02fa05fc0bc81cf01ee0af40a48787107601ec6c6814e82930af405b8aa1029e132c1e740f7839e01340be817f02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0bc80d504e602bc48984fd05ea0bcc29480ab035a1cd4357821d0e8e15b42f0891d0b922462043c17b008205e4026817f109a004c4838085010602043a4805509fe13dc0028087122e022438180b30a46037405885ad122a24442b58331077502ce044875502f205ec0208005014e0134042874902fe213403d80830026241c04389170f3609cc27f84fd09f60bd417982f100060354057891301660d6418d81ed063a243c05a89d30a160ebc2a4855d0c3e246a05ac093004e2bc2059c6fb0d6606b2044c17902f60104002804d010a1d240bf884d0106004c4838087122e020427e82f31b7e02cc4888089123a172448c852b0bc102ce0bd81790f3609cc00180d5015e244c05580b18f36148c05940ab8dfa1bd46df817b02f213fc27e84fb05e60d642f081ed12320ee404e8414811336fc020817b02f2242c026817f109a004c48380850e92015427f84fd05e60bb427b85731b2e1d8c37f83bb0662245406e85cb0bc22462043c17b02f2242c27f84fd05ea0bcc29481ad0a521ac434486cf0e6a0d5c10a821d065e24442b5856f135e2472042c04d0082029c27f82f502f605fc0bc8005010a021c426874900260fd448389170a52022448888ff00c208ac485890901561a2439a821d0b3a07f40eb8ade81570bd417981ac811314a40bf817902f6213427f84fd0112247417180ab042a0874485856b044a0832055c7390d9e0d5c19885cd1229022629484ff05ea0bb427b856d043e034c3984087809a01040bd817f05c203640ba816f0a0a0f8404880b1009a0364170816f02ea14141f08091093a13c41a185070ce60214020817b0156004c1fa8089010e08942c780db016a1e9c00140b5866202d206dc7ab000502d60bd8bab0e2215b449940ab868a02ac02680d905c205d424e84f1068601040bd817f10ba21641988ba7037e007a055c04d01b20b840ba850502de01040bd817f0156004c00c8769121902ae02680d905c205bc0ba850507c20244020817b02fe02ac058c0b10ed2000a058c0150f46000a055c04d01b20b840ba8507010a01040bd817f0156213c04482250e222482055c345009a0364170816f02ea14141f08091010a01040bd8529010e0fd400f40878f5e000a042c04d0156021417080d909e205d2042c0ab009a01040bd817f02f221343cd87490026021c04289070162148c2948917016716b42bd8520816305ec0208179009a05fc42680130e9202ac002817b02f2241c27f84fd05ea0bcc0d686a90d621a246db86cf0e6a0d5c19783cd02f605e448382ed09ee15ac10e89170afa02d2055c04d008205ec05580b30e9202ac0bd8179008201340bf80b1016624540098907010a0bd417982ed09ee001406e81a1035a0b7c06d820c81bb14ac2e5891881b715ac35486891b6e1cd410e89170afe02d66cb891c81670b8406c849d02ea05bc3d585051bd20f82058c84d093a2172055c43506860134020817b02f202ac3a4891106622c0401680a6815710d41a1804d04e601040bd817702fe0b8406c81750ce605bc28284e707c21c246f487b30ed21eb43d38015010a1e8c16a830f06620ae45d785f30f61013602080a702fa05ec0bf8179113220e4170804d093a22ac05581750ce605bc28384e709e222b445380b10166227402288a5070e2c9c05a8343174502d621d899f176502ce0be804102f605e444c804d05c202ac0b780a7093a22ac33981750a0e13c4058817f1072021427388ad021622d4282878509f60bd417982ed09ee073c02880b3113e08341a180030ad6048445186010c6e1d7c3b086f70d12122c1fc88a9033a001444d8021035a148c6fb40b382fa05ec0bc88990f0a07144518121000502c60bd817d114e22d40bf883907ea022414d88af045e089444e856d0b1e2bec0e8819716ad02ae020817b02fa05e444c878515ad01360bd817d008205e444c878515ae05ec0be8041009a22740bf883902f2226402e889f038e029a026c17b02fa05fc020883900f6013418180b0809b05ec0be804102f22264170817f107202040bb82d50576228415a88a3058622cc02e807b0f0a13f427d82f105da13dc0d081b303de000c2a4804d02e2048c45685fb0c3a1d3c3aa8db71b7e18d413388b50b9222c2026c17b02fa05e444c817f1072017c453805d113e139c27986db116a2b0c09c857317ad01060be804d05c2010405580b50002037408a811902e203840b7850309e613c40aa815105820adc16280930166184407b80db11ae234446a88d311b20fe43008bcc81ef006c0ce806881b7029c020804d016a045417080dd02e2140c0aa82bd05821d340a384f101c20d0c000811909e60adc1628611060a141c0b780ab02fa01740d08139037e005c2d680db038a238c46e88df11ca238419885fb175d036e308817d11b623ac47488ef11da23c42b885f317ad02d602682e1016a0af40bb826f05aa03dc06d822b014e26dc05581da81ef029c02689b705c20af40bb826f05aa02ac0be817f0b86006c1118148816b02ac020804d014e13ec17a82f305e205f40bf800501ee1d3405a82b7058a06040828767108620fc422883d109205340c581190356211c35585fb01f104160ab80b5056e04120c0c0b5056e03dc05580a702fa06020abc0b5056e0c1407b80ab014e05f40ab8181833a06020abc0ab0082) (ReplayFast.packedGroup 6 0x97402740758c963752039c55d0751016e2f380f8809f372431580f6807f0f5c25782f0807b00f43108d9b0b4d00f62dc85b701120c4c29082fd041e0c1411682270466155c23281950b4e0a14324856b0af215ec02780730c9600f401f89d913ba24b44cc89f505a605ec15482651ba100fe16c805b052e00fc03a405b85b2251c51d89bb14fe08fc445403f807e016a03aca31134e292c49d823f110500fe32582cd0c0218e43af8db71b2a1b3401f8923028e24d202dc9b9128628e45248265059a0a8a01ec04f05b2065414b80d300b600f41c380a5110a28cc527893d00ea26a2052c38709a6192c16686011b2e1d7c6db8d950d9a00fc0cf8147126d00fe1508111026d00f623f803f007a215c42a884f0c02062c687405b82fe016c16682d31429016e32586390ebe016c6ca893f146a294c44380a5021d05fe447894d147e26fc5498075807a088202dc7630cc236dc1e88075028e249c43d805b134101d61e889391102284402dc03f00b601d20a3c18b0cca051c5a040d38c9605fc49789ef13c226744fe817b059a136c069866482ff134c0e285cb045205fc10e422990fa27a44f289d700b60b3c043421d89a60b343008d970ebe1d8437b86c9091a0e1c4ef899b13ce099411a8254838b134c32581c5059a18040bf8d970ebe1bdc246848b070e27ec1fc89f8838b27b443e89db125627ac22b83db045200ec052870482ff134c30081111252247c428817f05ed067e4938387124901ce02782d9033e172c20281c5052e01ca0e2c9bd1296125c51e407380e6071410e89e2838b071423f8489070e255c5518221139911fe2428c22838b28dc5218a131482071423f4497911a27dc541823f84ca062c0528039047d087643f8931140e28145018a0102fe0f6c05283f9070e2edc10e4489929e2a544e28221814a09941104485986e074c60e447f870e308a17bc64b059a0bdc332446589921564317444d8a0e144c22a44458a862642216cbe90b662fda214c0b3034a1a441474217827602fa037c21700dd108e210832d1b8a16f42398104882b0d6c07c440b9b8a086c1f6815484230d0419f821106b103ee07d80e2880f29dc2ea44038cd21a0a1fec70d016603da12dc20504b50f9616b82e1024d0f8614782e5024d0f3e103845f05c60692084c0e3088a04221e6c3191b350eee01a803107f90ebe07b811511110e9e2258393881a10241a186f309c612ec33880f88717186c5478414835b0acc0d6437f89c60f8c07c437597ba33041a78cc686b313a40f44357869e13e2057c31506ea23f40578002867b02a46e0433187d60e0a134c06504d201b2193c02100360fcc1bd432586aa06a4369430d86aa06a41bf8646858b0ba41624215842a054c260861084e308c413880f68547134c325817b05460c32037c10f007201ba189c2310a660222187c63b0a8a16320b0c1610d3237fc35e430d8c022562185c6350d960952184c5b10b6a336a042c001024e0c6455a88090f921eb40868cbb010a32ca180c31909ca126217ac4250d2d0bce11885350b150bc622e831d0e310b6616c82f1128a129c4a342f1895212bc4a842d9896612dc2568a7e85ab0a0423b8438858b13cc0b842b787d603e2070c3ef01c10ab61e782c100950a3e15982d901ed07660ec83930b2a0752146c659034909ce2ca88610aaa1b44391426f8342068c0cc819703df0b7c0f7426b8352178c396426987d2029a133c47307ca03e2121cbe514de2f8a117c22f17f22fec1a58c00845f15341a783551a8508a615182ad0552276a110c18b047d06465438190843f10ac19641d78992130c2e241d18b6a2fa209bc137051e075c0e88d16843b13441fc84571556140210ccd010b6a33ea080c2790201046e0498423023506ee1a186f309c603e20dbc1b7037603da10ac4cd058a054a108c3e303ff0db419441fd8842046a0fac34d1499046e08d840883e72034290411b8236102a0f7c11b15b507a608d852681b3046c06c41e182362a220edc11b1571072e08d8464835b046c50640b5823602d20d5c11b0e41060608d838a82fb046c1d341778236194a0b7c11b1655057608d8b2282af046c0f0415582361c520a8c11b0ccd053608d866e8293046c1924141823611fa091c11b02b9048608d84968013046c004411982360c4a08ac11b061d041608d826a8207046c18640f982360c0207bc11b05a90356116858a815f167c4d880d504e602ba070c0450e51037622589a281b70d146e240d9885210b418040bb88e2040a05ac0b3034a0b9416a40b38346088c0d240b1836e08040d040ab88e202ea053c22f011902262d680791b9102161448cb48103098c11a824080c3135c2fa86350eb6186a026c329086501060208ce30c0635a2020c0411ade12246724041890a120c6734005809a00140428061009a001406c827302fe05ec02082e1010a020400180af014e216c0448a2d0122024c070817110ba139c42f83f900622cea044c041009a001406c817f02f60b8404280810006029c0ce885300d213c40b881210396215a043c1ff0d821d8c6cb40818ed201860098140800b0214026804102f605fc0bc8005109a1e6c3a48013002a01ec0408083010e018448880030e3605ec0bc890709fe13f417a82f30112245c2d685230a7a06b42e586b1122a1b3c19883568113)) (q (ReplayFast.packedGroup 6 0x19c27180a50792168c08a406780da019c112828e80870fb418a84bd07560c6400083e709ca1824033849b0086049a06ac4450d460f9c15982dd00da019c11280f681a70c6418b84690e8a02162e3844480431884069867f0ab6150c310856507da0f7c01082310b5a10a40d2857f0c1d008631085bd0ab6150c2b283ed1b4a0c5c18a80c1032e008404240c188e60dea010c01f00420fd423b817c810b369418c83150ab6150c310856507da16f41ef827b05aa0a6404284bd0756126c507804f04a102166d280010ab6150c310856507da16f41ef827b088a1a8c15982dd04a203dc06085a3029604ec04240d38c7a175a05fc6210cfd02e62da8c9a807300e404f40ab8962105c54786188147028c07c40a5897a138c24d40a3892a02162d682fd0529020633f8617043501361cb8261001a14dc026407984ba096407b407584f202aa039c1190809017e03d8a9080b30d2c430404f82760122026c4530ba900ee1af8210803b1884194855b01aa158a009c06714a201a2002c2311b9216b40028078800f001c00984b109662522009c007128a12e45404007895e12d425b8952800b001c2e282311b9200742d6827f000e103c0278005094a140c25d804d007609fc00080590b962884000812904fe27c40e78319062a069c0ab814d01ee048414e8013010a121c0c680cb0d4a051c3728323071201ca02cc2e1024204b41308170807708c46e485ad003a09fc237804d000a10bc281831900020c5c2a085d7145600ec28b80e300821644172805d02ae0a6a020c31700be0f2a01dc319000a0c5c13f82311b9216b400e804d0bae28ac0648007097627c4281804f144215840258001081e073c18c8315062e08c40d3814d01ee048414e812d034a161c0b98479010a028c02c84870082032c1a48347069601d441087790f4e1f0c326803b0df101d61c38073954e33aa02cc83110121eb4419881f0f9202942fa84db021a0582026c5c90afe0692009c831101220cc41580a500c1001613f82310b5a00746e4856108de0c5c18a8895009e0c64000800701f2013404e80bf000a004c053868f0385001632184cf0ac20c642a0856b0a9208c413f805900ea0a740f282b50386183c10584a1000a206c3d28819100e044409a4005863212841eb80810b960674002807305de029425480b90e021d6430f87ed05a620da052c809059a20ca040c3d706321284052864d096a020430f82ed05d61d543ac87011b5202e43fb8137048102e618c8315062e121c1a48040814b20dc40087f9101620c41678263046a18041854075846203dc1038074810312d404087750f4200ec04f4081854a187c3a787551b6e36a46cb87fb0102200a051c7f310361f0440c880702261ff203ac643027213a412e85d680e701cc3cf87ad0f621eac3d987a1055612a4030407387ae12dc039803b013e20b441b845900e901ce3c087750efa1e0c158806080b307cc3d1803d00761dda027c2c1144203da00ec319062a0c5c1188dc90b5a150413f80070336159c0e185c5098611bc44a8433009e0eac05c80430039013e18c8001062a130c2378433075602fc0098048807b1e8c04f8812800f02940d18007057217a405281e10341001e2f380a5000e03e431485f10341001e01e831500e6179c2db80d3014a071418b837b0b72066c051801f0466372431080071a9234246968d6705121f6c3f7818b0f9d001e2f380a5007a0c5c18a837b0146007c1198dc90c4217a43b28643009e16dc0038073038a16e4000851f02f60b7c170859109c604bc0a387eb0fee1f5c40c87e5104a1f244198213054e09941eb84af08ba0162051c03d062a01cc18c85b701a602940e280070b72066c18b80a3021e067c0bf8242833f133c18c8315033e16d4603419f862a0c5c0d4834f0faa1f343e98b91172608f401f410f8b6a358a039c4c900e5034e052819f01a6043a0cfc2750345043e2f38dc90c5203e4310862b0b5a00f42dc8007014a07140cf819b0632000428f804f0c86043c0f082e10b22138c0978ab510320c74412410f814a00f42dc81c503360c64087817b0bae34346888d1509c2120c09b40a584fe08c402785ad040e02940d241c5845a157c6e4419f833e07140c587f5063a1fca0e2c7e1063a1f7a0cfc7d5063a1f4a0bfc315062e0d3c1aa8d0682f7179c087817b01f2001c2dc803d0002067c0e2817f025e13cc27685d682ff00f42f3810f02f603e40cf830102fd082e0008a6c838b0c640a384a1026d067e28f863d0c2a05fe27085d682f7001c2dc803d000212fc2668137025a188c0a3c319062a0c5c243834b008104de3fb8809046a1ffa087c03d000e0c5c18a85e706f600040518327003e0a041198765009e372417c86450c4218a42eb80f909d213b42708139025e082c0878137062a0d2c53c83ac826f0c6418b8d510b623532087ca71189d028e18a8317045d001e00381a304fe08c40278a1f0b59001e01e8317062a179c1bd85b90fe2201414f82750b6e17242e5880f102a20441668457014a001c05180d3844e0682051c03d0b721fc405287d104ca172c40885c9102a135c13a8dc90b5a013c2af856b04be1f746cb83b903161d7c04e8dd2800f0c5c18a837b0fa22054325851f0f1e028c003877704661d943998dc9009e082c3148591078e03e2052c2750462) (q (ReplayFast.packedGroup 6 0x15c21a8229017a069c0dc81c500f231742128066801f167c5ef8057086a33a40078cdd0842046c0d18c5d034e06f464380db0389015e129805700b206cc0d140598452338c5ef805704a610d4674843f0a3a33ac3ab86e90d8a016466e84211b0a0cc46e240598452338c1298cd319d20c642d98cf11b4a366c6768cef0ea2016202bc05719ba32dc1298cd3086a08a46718ce90842046c62e823d1b8a0d1419b86e90d3a270210ec06704a22e120dec4490882063e0f2821c80af32dc02b8ceb0452338c1298cd3086a33a418c89ad0dd21a740d181a714f62ac40014057996e094c007c59f0636334c21a822919c633a421f80bd034e06f4007823b047a2e142128c5c801f167c5ef834d031e09b434f840f0dd619ac0338333001e0ff402b8c3c845333a41148cdd0223112c0f58d85022201bc1a1422999a633a418c844b0b6633c46d28ced044b02a41c942218b6633c20f9c3190a422afc05e850b0a0a07cc089421d8776330a10dcb33190d085e0d089c70305084e130859e842300d46a5420f806a35d2105c6d915a1080e2d482310e9507ce303849e83d7108420241db87d60dea0cfc1db033e37120f2c4211b0a076c15b8dc483b7107439741c58786100c27c403788a200da0cfc36f01f10236009808d136a0bf44cb418d8842001a0bfc6f302fe0d020c5c5350b5d014e029831e82ff0d9c07c417d835e06c407b417b835e06c40d58179849603da0b9c07b0559058631285be822f080c1a0834307820c5c29081170b0601e42e7824b0bce099c328862d085617120a7ca9f1a05029605281478bf21d5a09cc1a9069e13d43ab4137886a101a09ac41f01f1038e204840d0632148455f80e30bca106c2bc81db06ee14e2068c43b01a104ce1598da0826309dc1474045808a240a092c46708a904860db81a0822f069426a83428227106c21f840482230d7421e8340821f0d7456e410d84fa1a4a081c52f0a5a193c2ef85971bb5040624880f881d72af46a240c7958e3512061c0c3018e024434640e58e86040412281071b8902061c78d7f063e103c1a2808081c7179455f85d505c612aa06ac2e10621034e182853101110306100807907f902fe13080ea817b17940c1853d07e20df205bc51106c202ae0558359067d02ae2518834814b06a40c740a385fa0f82050cabb000d01861528060813f024410b404189e20102002c5330009021e2718aae810b0f1419f406f897a0dfa033c5e50b7a0afc5c2405b8baa13ac2e84055874a079c3478197065a0ca42dd85690ace150417940478926181421140438652102c10d85e50a0e1ada01fc44d039500f616f8a1a806f110c07c40218c4e183a00fc2330ec9002e30984e50c1d002662981ed18a9001e6d283df00160aec31085bd0a860c5c18a8319004202fc004801f000e10d401b82fd138500e62858513075500de13d80f7035a0b742eb401f8a86184c30784e50936143425e85630c7608b42d6400981820fac4ae40078016008400382db1385001e05f862107be16f413d800b00420aec2a185490bde00dc01e8daf0012053c2b18007045a03dc0d6828f05920b7401c83dd0772195400f80c90ad60fd402a8043007e016c0338837102a011c40e406789be04c4319404390521f143f487d509be084c043403f807e1e6c3d187b30f4a11741eb80bc807f0c6418a803f0266010c20883bb1849010e18c8315186216d4614403f807e337c2da8cce807f10441dd8cc48073000431085bd01c6034c01c88230f5602843ca400984f600f46d78319062a00fc2228009034100fe25e849b0a0e0eaa01ec2bb03ce094201bc62107be16f40058021057615242f7824f052a368417e82dd03d6111401b803d073e010c2eb403d813a0c64000831700b600e40bc84690e8a038c05b803d00ce209c41b881b0c96137c01f4067813e1ea402387a480b71f143e587c10f7e011e22e831d015500e63e38817105a208c408882f02f2137c326803e80430f7c00582bb0c4216f413d85430042158c01c805b0012068415d81030326011a004c2e70011011e00082fd05ba0ba40f58047024d016e18a85430c42183c2228293097a055c1d540398c42150c2de83df04f6002c15d80210ac60e7c02d860f052636bc01c405b84f618fc081803980120682010c5430c4208b408a895501ed002e31085bd0a86156c2b283ed1b4a0c64010808509e6002c38b805a801700842ad8da50632021417484f30a8618842b283e700ce16f41f683170086000418a83df04f615242f782b30c1203dc2d28231044e08cc0608069003e179c2e4817301f2039c0858117094a0f7404e803900161eb43d4879d0f621e8c1fc845d055e0e2a005c135102620843f387d90f020f54005806e80731f8c416877d00721eaa042c5430c42183c22284bd09ce049424d40678042150c31080670c1e10dc2224067804236942a186210aca16f41ef827b07ce0b143398067022a089c4824067804218842de855b0a8615941f6871709e6016a010c6210b7a156c2a1856507da3694021800107be09ec0338021050e0acc16b81e104e20682033c3ed0a86188407580e508ee17243078445056606b425e85a50b46028a021c469010a12f427080f880430f7c31085bd04f6156c2a185651b4a010c069802080870c6418b83ed0a86188406a80430c1e) (ReplayFast.packedGroup 6 0x17b4371415d868a017a088c3a3076d03762e585e70ca1034e0148035182102062da804d810e2dcc01a821d021603740438bef1582034c69e804d1a561c3c01d8d3f1a7606a4356835300be2ce4594404d810e34f406e8bef062e0e3c0888d3b1b3601342f2808119260d8c371866b042e0d146f481a709f231a2088c087062e0c9411e8de918d1041623e808481ab021c06a81051aa637040f680b71a89041605b81051b8207b406a8ac6820b03540438b1681ab02dc2da80dd010e357c04380d481bb02dc18b808701ba0bfc00140dd806a16d40438d2a81ab0bfc6e040d3810e1c2c560408781ba112c06a83170a4219742a3808706822c845b081c108e6267c069800f0a2a044432881810441021e06e844b06822c845b0865d01aa0704133899f062e14841d38093010e151a06ac31701ba148422586f31642044c0b740d381ba112c32e80d30a2a112c06e8b2101a605fc06a40d381ba112c1a0865d16c2034c08281c108e604443284105862e1484225834102221944338847316c9034e18b80dd0a420e9c049899f16c2112c1a0865d16420da40ae81c50382151c04381810209021e2f4841f0c5210142e2808704a21bc40698568838b03741b4844b038905160a2812c84bf00d45684255821a10e206ec25504c6310c06e826304aa097a06ec25501ba00c4007426384aa098c57e85b3005a34e2131c25501ba2bfa12fcc4d0b66315a0bac175093a0be405a425584aa00bc23d802f006a16cc6244259833227240cd417f8a16141421e817e84ab03741e94063862e018a051c2fb0145044e20d811280b30164711424381222892069c3f101a5041601981048033006451340fb8122299a047c08f01f5088e2a18350807f0ffc01f4131844604c2020c3e9008100762a1801c84830efc41a423f80660d4a11dc099043508e60198a98846b00d46a2423380662b52054cd57015235120c1c6b90d4e060a118c029182908be5648d5e845b12540b581288453130c2194227804e304a112c027186508860188aa8843b00cc061421b8062030a10ac4bd075104d609a8a46840700cc63341f9830e31520f9c5b51a69079601a8c4c83c300cc0188c428393009c616418b9b36332a0afc5b51a41051e2da8d1a820f10c40034105805200d460c40bb861202ea061c00f006a041408385b5001e030c01a8cc500523064356872b08423614089839d00e6111c0f2410795e6003a076c1470e3d030e07680c281cf08044254085810a057c0c5871a8187030c07340e386ee085a061c1070186038a0e2cb2101ab1bcc0b740c381aa003c06180af09de07142a2863b14fa0f4a0e2c00f160e0e3c504800f07662a32061cb19074e030c1c08b0481ab003c06a83191b4a2b346cd8b07163200d4665808107661bac19a8a65068a22445ee40d58632369406a41bd9b8a109c48041b984a2171c15986108227044c2f38b62831f0d3c09cc3b308d504d60fc84f8820f003c01a8105999a16cc65e40ed95ea003a073cac5001d038e65f8035001d036e1d98a0881ab2c1c061c44b0449020636f8727010102ee67c85b319a902be18c8da480c7018c00140ab849e388c4d5810700b1029607381a70b11018603c80f71436069200cc24f1c4626ac00c805880bf02ac1a040598862030c196400f801e16d4669404786062c32007c05900e233a402c800f04520c6402f852102ee07ac44b8d850d2a011c1f589b3093d017e0078ce900be321c5ef822919c633741a680af0516029462e80ef19d6334c02c83190a4216cc6788da51b3633b46618cef0b2a02ec20284090c0e124c302860b0bae173c06a83b9118223d447988fb11f2239c165841300c102ee05d88f704060eea057cce9001e016411481b503e5017e18c80970802098420685d70a42139430389ce80b333a465b8cd3015e01645588093012e036c67585b319e2143c1c08cef19da330c2ca80270eba074c0168c1b0d3e1a8461e83d90d6a1b44386805f00f6176c0fb838d0aea073402589cb0c620a0c10a40db80b233a43958cd3015e003c18c85e5157e06fc26e88910a7616141bb82270b563694110405999a633a465b800f0452338c204840f00b233ac0528c5d047a036c1a5826d064206440d386e703461b0c12982390392330a02cc00f19d2103402c80af99a632dc1148ce319d22f7c0578ceb0352038c558809714f6297464340af97be33a400780e31562024c0578cdd060e07ac44b8d85157e139408240af99a632dc11e822919c602bc20780e9876a0872071cbdf19a633a465b800f0452338c204840f014a317411e80af01b729d466e40af869a015c13686e7034e1a04006821a814b33a400782f480b30c6407185210c0e2afa02bc34d0641003e674844f190e08a4671800f00ae10d40388bdf02ee33ac3ab86ef0d0e0f0c0678c5d156203b41278684801f33a4223843f001e063c66e400f8452338c674844f190e10fc0078ceb196e015c21a831906360d2c4d686e90dde1b743438321081e01645ef80cf01da0c9c00181a70d762ac202cc13901d20292007ccb700ae10d4674800f089e09646438cd300b23374057811b17be317411e83c30d0619e4599840f043901660078ce904b2172c223843f00b206fc26e81830a7a07841bb813500cd016618d800f0452338c5ef834d17be33a42278c87087e)))) (q (q (ReplayFast.packedGroup 6 0xef407c4081804e00d460b407b9642043c12080f880df0e6c0ff400b8606002a032c51300dd0166286811080a7093c02c4023804600aa017c08705fd0016002802b805e267c01581e1018500be0158053005616d40fc402b805e00ac4cf80c2805f00bc581405383ca310201fc03f17fd01360b18d52805f00b401781f2808716d41c2403f8b62301201dc0ad08e2027a011c0050046026410e803b1a3a0014011809904be00ee00280230132030c019803b000a00fc011809901861cac04b8093029e1c340438c91022601340e2804301620704480807b03b609da021cd2918ce08f4021404d8e56044c04384211b0a371403383eb070601cc223819f0389010e5f6834d154a34dc04383190a4203a4089840f145202f201fc5b3000a008c04c80c30cae00ee011823b0009008e566800581be0014385803b000a008c6b9804d1ab9008e002802300760cf46af804d1a8d00ee011803b03da2a140028023007600d42da80a8807737040024023800a00ec011803504d9008e01f803b000a041469a8d731aea074c06a8c09004635c42ca826b035207541a2838d065100fe01d81b7000900ee0028241020a053c01d80b71642043c07c803f0102010c6908d251a462fa40d481d9021a307a021c035007f001405b803b029e04142da8d1d1aae35645fe8d5502ba09aa011c03b0009002e24881150289001601f8365000a037c287803f000a053c13380531a6a08fc06f8d35043a02740008da51a6a008c6958d3f076634f438680950016324c69d81fb17de00a40588c25037a01ec1a2810902720c0c0214053841e014c0188ab280a7037c0008da50062014c06f80011b4a030c04a800b006a1c346b98ca91ae2074c3ae82250d3e1a8433586d114ae02842ed403f800a037c28780050002037c2da814f007e36945678d1b03da34646918d251a3a0ecc3868cbd15a62c3c048809506721ba437686690a7e00a40058c1f1a42295c2bb8be903ee01ec0de812116ee01944e583eb02d60f2201fc5b50422001400080df1b4a16d400281ed046a00142da814f01be2b3c0618095007e020c01a8d58810710ec01a870d012a02446ab81d3001635540768bfd0162009c615807b037a04244e5834506060e341398043834e094201fc035193500860698c6680171c34073816f076a019c02185e501ee0454215836d02c203e415e849502d604aa002c00b01be02e4002800b80420d94010826701be00840058d3f1a6a0ecc3568d2b005230940118007081e17741a2834d06962fbc0bf8d3a804734fc1d98d3d071e27cc06d8bef01c634ea005c03501be00840a786ad011e150c6ba8d5f000e188420780271866008c654821b0016073c0e3855b04460e342c983230dbe0f642ba8631088a183c08f803f11261182005c007081e009c619821b001635c41a583210322032c3708237034e1ad438881cc8017150c29080070e1a04041da800b18ee1cfc0ab8c0901de1e22011c70d01be01dc04182010045023e06f8053806a1c346ba8d731abe074c0138c33011e35c42ca834b0cfa014c050c1731811023e080806701c631dc2078c09047a0d340c84057806a0892010c0a100ae0016104871b0b0e037c010800480af015c2da871d0b6a015c05080df027a00d468c870d011e001c2078083191e07d45178be900163482041c083017e04040e140578b6a02846a580df000e103c09e8d450e1a023c02b86df014a2ff400580831aaa28bc64d40a58cd61bac1a681f5066e029464d405780ae0c845fe834b0016355209eca1701bd028606f80a10173151438d858704121c34389830f0c7609c422f803f0c4a1832050c5b501be028438e85b501be028401a8d251a460ecc3568d19071e036c4f98d2101c62fa2050cd1d04be340c68e8d5703a6352c3568d45004e30ac05080b91aaa0d2c51780cb193604ce0d3800c81733514071810117fa02fc0fa80b881431c3420783fb0822019c6368d55015a0c34348824d17fa0304090400581421884099830f0b7e16840024021841229cc38d85870a861c34187863b0041040638680e7076a179407b824d02c1023e0508023060a0a52010c5a304e2045401040838162020c0478165045a000c093813f0e82052a041c291022a01e44ea40238142188414a80230a8602844e184628047189c05082b30da9002e058870d0a860ed40df859f0426045407b8083027a189c011861300160402116c0b102ca095c12d83ae827b06fc26e813d010608b409681270922017450e80f8838705940e14277939604220b9c38d00f602c40b9810881bf037c3a942758b62009c2da8c2e84db347c0268d3484cf34c4110c0351ad107160198220836f0714682408f82ca09840474047852e0acc0234109836e042201fc067007e2afa0e1c077001a142410081c280cf1c3407383b500ce03da132c5b50675098e5c48ac084a301ec52f4083837e0de42f540238a260ddc04189d30045072612881c881c706fc07186b884a316cc0138c38842f2a5c64e418184961712086c42b0301042600d810d01ed02fe0b28261017e142408441c5809a342a0c0cdc508321cbc5908414829f06040a7823b013232cc0198cfe838301ec0df83b50e0d0606566814e82ff06fc53540a5886a02920a7c219006a053a052c261014a0032037c3ef00de197a0b7c51306e2) (q (ReplayFast.packedGroup 6 0xc4011826f034e01c4000842d079a36945fa8bf302722fb2019c6eb0d8e04dc19b401380262faa00ac023001a0d3c13781a706ae19b433487250dd21d5c19a84350762069c04c800d019200ac29785d90baa173c0ce8014801f00f42d98009003a00bc025802300e205dc04c8087000208ec1ba8cc7199a3694556800f006604e2025c0090096026410d800103163332026c04d0012024c04c823b18b1013601880090126080a025c5b3007b002404c820a805f08ec0438cfd013233040128c21002e00aa00ec0090132062401180870186086c3314009801200bc0028177001a032400e8d6d007a014c63d401d805e00740258d30803b001400e8033834e09ba00ec009000a00340648053003900b600680c90065006600c80aa803b0134637802d18ee041400680c901360024000801d18fa04e4074404d801200f4002402d801200141a2834f1b8a013401e802d17b5013600680c9151601d41c8402d93560026017800502ee00240388d2b1a6234ec065804d005a0662026c02f0012001469880711a5605dc0658d3b008a065c016c1a704c6143c1c08d3f1a7a04e469a4009800a00d40168009002e015a025c221005f00dc1b2802f045d00de002826f035e06c402f835b009e01c40bb800d0192000429080530112026c02580370a8e020c1e08085022e0164091817501ea0a34086812a80970034064805300be0d6c1ae804f01b6043c07c805505f227fc0768124807b00f406f40458326068c0f781a0807b01140d980b7014a0cbc04e800d0192026c12e803c808b02dc05281a305be068201ec1a505ce0a4c1238177001a0324022803d0bae04742fe844d0c220e0c2db8dc4808b02cc08a81a5001a032400d863f007a04ac2eb85fd0e8900e60c38017184900ce02d80f70ba9003601c80630066003401c809714c22d6a019c00d0072018c04a85b515d100360068039008a00cc04b804c808b003401c8097012a02ea006c00d0072000404a80450202003a022cacf001b00e400681a700ee07dc04b800500e200046cd8da50b6a00e404b800502ee02540228031156e003c67a8b43031e2f82022c039012e2cf45f78d3d132a34d41a783b308d900e601c802b002e012a01cc023008a00e4033802300c200bc5aa406780460184033802f01cd019e0228023007101860228c9903da08e464d40458026011201bc26f035e06c402f835b009e00046cd805300ce018404d8115006e01e42e486250c2100de0d2820d05ce18442eb8623006d0116022806b0b6a2d3a035cb750089019e137870d00f605f4311842b03010186030806584960582029c07100a626ac23a8254808b326c2da8044809f017c1ad835d0d2a04c2025c08101c5011e00e8013020e026a022c013195100e664c8ca10b6a021c6514007803a00e402280af008e001a022c1e70d16156c2cc81af022a1a2c0d781e7072a150c02240478072150c31081df048e053408a8954807302bc0024007800e156c7118038808b188405282230c1e1904230401d8a860074003862102aa125431e860c803b01bc1cd870f0039006e17c82e101690056162806c8027004c4cf820a802716cc0fe80130842021c04c8dc51b0a005400d80230cb6030a00dc3eb02ee01c41c140158842371404c80130a160352009c015005610840094015802a00aa00bc70d014900562108dc51b0a0fac04383150a42019c0898382802737141b9836f1b0a046c200899f010e0c546cd8073031a046422383c901f2295400984c903ae005400b84810b7a006c0dc403b933e001409d8091008a04d401d8709025205a40b280471c4607740a88399048a01aa01dce230076139c07d84e1092a024402281350276078c14b82fb07ca116c6cf403b807612ec056403b80ca035c022804b00fa013c4cf849901f200ec122811501520542032c045009601f40488135133e12f4070849901721664058404b809e024409a813b0092012c0f384bd011e0ea2027c091008a04d409d851300fe012c03283e3018a013c035c09f1b3a289a027c13b00920114048824502a205a4051806a808b267c09d8091009e0114024804b03c602fc04584bd0141022e09d804500960244027804903c602fc25e81e702920ea2022c08b008a388a045c04f133e024406b814303c602fc09f808b0a1a02862838498809f04fc06c80fd0142013c0a2851b032d03f607e8245013d036609d8091049e289c04f827d1619023e09d814b01b203e412180ff011d052e1ce804b07e60ca20a4c431015b093c0564145809e0fbc06b41438276012c11580d6827f024409ac135000504f618c8001094212640a18126826b0c640388004826306ec0e58148824b05b40954121869e04d208fc20712b60f3a052c24702f60292088c69102f1043e123814d032e066c125817c821b1a6c0cb81310335042601a8bfc820b16cc64041018466000a07bc44d024a07a207ac259057a03b62cd85d3065903a66cd8c7e81cf07b45ad40e5806a089a071c2311921036e1d0821e81ab1414233849f03d500e601c8228816f015c05b40d384ea0722065c34b0195006e0cb852501ea006a065c34d17e102fe09d84d90e1102e612481e3033502de54e8d34816303dc08a80a982d203ea052c151032d02860ee8151022a059c07d408f84860394056404d84ca0132041c10f0782) (ReplayFast.packedGroup 5 0x1c340a6400784c2001c1618071001200c406e85be801300240068007056a0b0c0018071004616fc2e285c90bce103c21985030a1a12ec04686110762296c0094009800e0ad4160801700460b0c00685bf0b8a179c2a9400780061cdc0f8400380061c340d540038012000c28f8247001a01140cb8007001600440ce824b02fa00bc007811f00fe01b45318025143100460d282050149002e00180450a3e05dc123800b0b0e069406082bf057a159400f80488017097405240078006011439b801b001600640038111001e00444d2401b8852069406082bd0092017400d4019808a065c39b819d0016006403489a500fe05f415e8051042a005a00cc003008a065c00c82bd0092010400d40198006147c004817d005e003c08f807f005a0062006c0290b6a00140068027006630aa014c005005200ce01d821a8053008c05b4021800a00d401180ea80230064271813c801b00d4002c00d0052010c0af8023006e289c7118005048e00cc1278021058205f40d781a7007e00e401e80110e4a14bc13185d900f236ca021c033001200c4014803d008616d46478a4518c9010e019803f001200c4014803d18d629a464a40338266008c01b8177001200c401c8029007a16d4131815f04c200cc68e86df0bfe082c0038d22807f00140e88028807300dc0028009006200f418d83450196123c0da80bc800b008c0028071043100a60118d35004600146808029007100f6011803d003a34aa01ec01d150900de0a78005804606240024031804600c44c982208063008c0a38d30801b008c006402f81820caa016c4e3079100960a982c10a31008e18c8002801706b40a040018002002a008c001002100860008b0c803b0004356401b8002049a001c00100050066000812e802f0004096401581ca0082009c043007d003e17d801a80133704000c0090b6a0002004c00905a200041fb800d82ee0012004c001001207b40634009801e00041fb800d01920014009807104de069c0d880190136042c004804700290026000800d001204846014015800216c41fb800d007e048459f40138026003c00083f7000a01c4084800107ee0014291854904de25040d781a7001a16c421d832f069e1d5c09086e90dde1b1434388610a5e17640168253033a01e406780d1098a0a7407980f10206056c59f830f0309004e00083f7000a003c00680c900e209bc5f481a7036200640908c64801f004c0078d1a8027003c1084009801a0324004400f80020fdc01b4009803231c2000c009003a00bc026800f000200c4011801302ee009400b8c268027008c0bb8a2280030054011807100020d2c01880128003))) (q (ReplayFast.packedGroup 2 0x1c0ca819d001605f40ac8253001e003401180130022085a009c5b50b62004464f400f832a069c001800d001e008c0388013001a0046148802302c218942f3818106d60b1a007c00f002a03bc59684030199003e0028035004e30d2005c1711522141c0534009800e000c0388195033a09a2003c247000e) (q (ReplayFast.packedGroup 1 0x8c00680650c4a179c0c08433000a0c14000821a800f001c125873700f1001e1238007036a06544ad8205029a1c6c0c1400784c20024038800305c2) (ReplayFast.packedGroup 0 0x6e062400e802b0042053c1238003000e0ff4011800501a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20984 : (runProg 6 (evenMask 217) (s20984,get4 s20984 0) p20984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h83 h85 h89 h101 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s20984 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),Z4508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1180 83),Z5487,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2113,(R Z6833 u89 89),Z2113,Z2113⟩,Z3121⟩,⟨⟨Z385,Z4833,Z385,Z385⟩,⟨(R u96 Z1458 96),Z5800,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2310,Z7277,Z2310,Z2310⟩,Z3420⟩,⟨⟨Z612,Z5047,Z612,Z612⟩,⟨(R u96 Z1647 96),Z6133,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z7505 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5237,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1868,(R (R Z6501 u89 89) u101 101),Z1868,Z1868⟩,Z2823,Z4044⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4644,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5562,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2170 122),(R Z6973 u85 85),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u122 Z3189 122)⟩,⟨⟨Z472,Z4908,Z472,Z472⟩,⟨(R u32 Z1521 32),Z5837,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2346 u101 101),Z7353,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3491⟩,⟨⟨Z656,Z5074,Z656,Z656⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6248 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R Z7637 u85 85) u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,Z3794⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5335,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1967,Z6568,Z1967,Z1967⟩,Z2869,Z4148⟩⟩,⟨⟨⟨Z287,Z4737,Z287,Z287⟩,⟨(R Z1330 u58 58),Z5631,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2219,(R (R Z7107 u85 85) u89 89),Z2219,Z2219⟩,Z3252⟩,⟨⟨(R Z507 u66 66),Z4927,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1559 96),Z5872,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z7425 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3540⟩,⟨⟨Z705,Z5156,Z705,Z705⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6353 u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2708 113),(R Z7672 u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3859⟩,⟨⟨Z1031,Z5393,Z1031,Z1031⟩,⟨Z2020,(R Z6614 u101 101),Z2020,Z2020⟩,(R u122 (R Z2995 u121 121) 122),Z4220⟩⟩,⟨⟨⟨Z336,Z4767,Z336,Z336⟩,⟨(R u123 (R u83 Z1406 83) 123),Z5752,(R u123 (R u83 Z1406 83) 123),(R u123 (R u83 Z1406 83) 123)⟩,⟨(R u48 Z2259 48),Z7201,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨(R u96 Z1604 96),Z6036,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z7452,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3635⟩,⟨⟨Z747,Z5197,Z747,Z747⟩,⟨Z1848,(R (R Z6452 u85 85) u89 89),Z1848,Z1848⟩,⟨Z2776,(R Z7747 u101 101),Z2776,Z2776⟩,Z3883⟩,⟨⟨Z1137,Z5438,Z1137,Z1137⟩,⟨(R u48 Z2050 48),Z6786,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3077 u59 59),Z4344⟩⟩⟩,⟨⟨⟨⟨Z159,Z4536,Z159,Z159⟩,⟨(R u83 Z1193 83),Z5505,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2133 u121 121),(R Z6856 u101 101),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3147⟩,⟨⟨Z403,Z4867,Z403,Z403⟩,⟨Z1484,Z5811,Z1484,Z1484⟩,⟨Z2315,Z7301,Z2315,Z2315⟩,Z3433⟩,⟨⟨Z617,Z5058,Z617,Z617⟩,⟨(R u96 Z1651 96),(R Z6185 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z7525,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3708⟩,⟨⟨Z883,Z5259,Z883,Z883⟩,⟨(R u5 Z1880 5),(R Z6512 u89 89),(R u5 Z1880 5),(R u5 Z1880 5)⟩,Z2833,Z4064⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4672,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1238 96),Z5577,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2177,(R Z6982 u89 89),Z2177,Z2177⟩,(R u122 Z3201 122)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4914,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5852,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z7370 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3508⟩,⟨⟨(R Z666 u69 69),Z5089,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6268,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2647,(R (R Z7644 u85 85) u101 101),Z2647,Z2647⟩,Z3813⟩,⟨⟨Z1005,Z5365,Z1005,Z1005⟩,⟨(R Z1971 u101 101),Z6580,(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2888,Z4164⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4749,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1350,Z5717,Z1350,Z1350⟩,⟨Z2228,(R Z7117 u85 85),Z2228,Z2228⟩,Z3264⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨Z1572,Z5964,Z1572,Z1572⟩,⟨(R u112 Z2388 112),(R Z7429 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3575⟩,⟨⟨Z715,Z5163,Z715,Z715⟩,⟨Z1820,Z6365,Z1820,Z1820⟩,⟨Z2734,(R Z7691 u89 89),Z2734,Z2734⟩,Z3863⟩,⟨⟨(R u5 Z1050 5),Z5409,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R Z2024 u101 101),Z6633,(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R u123 Z3032 123),Z4236⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4771,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5760,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R Z7231 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3351⟩,⟨⟨(R Z563 u67 67),Z5004,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1608 96),(R Z6060 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),(R Z7461 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3642⟩,⟨⟨Z764,Z5203,Z764,Z764⟩,⟨Z1853,(R (R Z6462 u85 85) u101 101),Z1853,Z1853⟩,⟨(R Z2786 u114 114),(R Z7769 u101 101),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3980⟩,⟨⟨Z1141,Z5456,Z1141,Z1141⟩,⟨(R u112 Z2065 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R u122 Z3082 122) 123),Z4396⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4568,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z5516,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2145,(R Z6905 u85 85),Z2145,Z2145⟩,(R Z3154 u121 121)⟩,⟨⟨(R u65 Z437 65),Z4882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1502,Z5816,Z1502,Z1502⟩,⟨Z2331,(R (R Z7335 u85 85) u101 101),Z2331,Z2331⟩,Z3454⟩,⟨⟨Z628,Z5065,Z628,Z628⟩,⟨(R u96 Z1657 96),(R Z6201 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z7546,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3756⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5284,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1931,Z6533,Z1931,Z1931⟩,(R Z2839 u115 115),Z4088⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4704,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1245 96),Z5599,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 Z2182 122),Z6994,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3211⟩,⟨⟨Z491,Z4918,Z491,Z491⟩,⟨(R u32 Z1535 32),Z5864,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z7382,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514⟩,⟨⟨Z671,Z5101,Z671,Z671⟩,⟨Z1770,(R Z6301 u85 85),Z1770,Z1770⟩,⟨Z2671,(R Z7653 u85 85),Z2671,Z2671⟩,Z3826⟩,⟨⟨(R u83 Z1017 83),Z5373,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,(R u57 (R u49 Z2910 49) 57),Z4184⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4753,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1354 u89 89),Z5728,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u123 Z2232 123),(R Z7127 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4955,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5992,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7435 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩,⟨⟨Z719,Z5173,Z719,Z719⟩,⟨Z1830,Z6373,Z1830,Z1830⟩,⟨Z2754,(R Z7704 u89 89),Z2754,Z2754⟩,Z3874⟩,⟨⟨Z1101,Z5414,Z1101,Z1101⟩,⟨(R u48 Z2032 48),Z6656,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z4276⟩⟩,⟨⟨⟨Z357,Z4777,Z357,Z357⟩,⟨(R u96 Z1444 96),Z5773,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z7243 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3393⟩,⟨⟨Z573,Z5011,Z573,Z573⟩,⟨(R u32 Z1634 32),Z6073,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2436 112),(R Z7467 u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨Z773,Z5215,Z773,Z773⟩,⟨Z1858,(R Z6468 u85 85),Z1858,Z1858⟩,⟨Z2797,(R Z7797 u101 101),Z2797,Z2797⟩,Z3996⟩,⟨⟨(R Z1145 u85 85),Z5464,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2073 112),(R Z6823 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z3106 57),Z4432⟩⟩⟩,⟨⟨⟨⟨Z187,Z4604,Z187,Z187⟩,⟨(R u32 Z1216 32),Z5547,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2164,(R Z6934 u85 85),Z2164,Z2164⟩,(R Z3179 u58 58)⟩,⟨⟨(R u65 Z450 65),Z4904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1515 u89 89),Z5832,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2342 u101 101),(R Z7343 u89 89),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3462⟩,⟨⟨Z648,Z5070,Z648,Z648⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6216,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5318,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1950,Z6541,Z1950,Z1950⟩,Z2864,Z4116⟩⟩,⟨⟨⟨Z261,Z4733,Z261,Z261⟩,⟨(R (R Z1275 u9 9) u17 17),Z5617,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2202,Z7021,Z2202,Z2202⟩,(R Z3236 u59 59)⟩,⟨⟨Z498,Z4922,Z498,Z498⟩,⟨(R u96 Z1549 96),Z5868,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7404,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3528⟩,⟨⟨Z697,Z5122,Z697,Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6320 u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7666 u85 85) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3831⟩,⟨⟨(R u83 Z1022 83),Z5382,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1996,(R Z6604 u101 101),Z1996,Z1996⟩,(R u122 Z2985 122),Z4200⟩⟩,⟨⟨⟨Z308,Z4760,Z308,Z308⟩,⟨(R u123 (R u83 Z1395 83) 123),Z5748,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,⟨(R u48 Z2247 48),(R Z7190 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z544,Z4965,Z544,Z544⟩,⟨(R u96 Z1600 96),Z6008,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z7440 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨Z1844,Z6397,Z1844,Z1844⟩,⟨Z2768,(R (R Z7708 u89 89) u101 101),Z2768,Z2768⟩,Z3878⟩,⟨⟨Z1114,Z5422,Z1114,Z1114⟩,⟨(R u48 Z2044 48),Z6700,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3052,Z4308⟩⟩,⟨⟨⟨Z379,Z4782,Z379,Z379⟩,⟨(R u96 Z1451 96),Z5787,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z7271 u101 101),Z2295,Z2295⟩,Z3412⟩,⟨⟨Z591,Z5019,Z591,Z591⟩,⟨(R u96 Z1643 96),Z6084,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z7473,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5225,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1864,(R Z6489 u85 85),Z1864,Z1864⟩,⟨Z2815,(R Z7804 u101 101),Z2815,Z2815⟩,Z4020⟩,⟨⟨Z1152,Z5481,Z1152,Z1152⟩,⟨Z2084,(R Z6829 u89 89),Z2084,Z2084⟩,(R u57 Z3112 57),Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z4512,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨(R u83 Z1181 83),Z5493,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2116,(R Z6834 u89 89),Z2116,Z2116⟩,Z3133⟩,⟨⟨Z386,Z4850,Z386,Z386⟩,⟨Z1466,Z5801,Z1466,Z1466⟩,⟨Z2312,(R Z7296 u89 89),Z2312,Z2312⟩,Z3422⟩,⟨⟨Z613,Z5053,Z613,Z613⟩,⟨(R u96 Z1648 96),(R Z6140 u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R Z7514 u89 89) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3683⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5239,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1869,(R (R Z6502 u89 89) u101 101),Z1869,Z1869⟩,Z2827,Z4048⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4652,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),Z5563,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2171,(R (R Z6974 u85 85) u101 101),Z2171,Z2171⟩,(R u122 Z3190 122)⟩,⟨⟨Z475,Z4910,Z475,Z475⟩,⟨(R u32 Z1522 32),Z5846,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2347 u101 101),Z7355,(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3493⟩,⟨⟨Z657,Z5079,Z657,Z657⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6252 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2628,(R (R Z7638 u85 85) u89 89),Z2628,Z2628⟩,Z3795⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5336,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1968,(R Z6569 u101 101),Z1968,Z1968⟩,Z2870,Z4152⟩⟩,⟨⟨⟨Z288,Z4738,Z288,Z288⟩,⟨(R Z1333 u58 58),Z5646,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u123 Z2223 123),(R (R Z7110 u85 85) u101 101),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u123 Z3254 123)⟩,⟨⟨(R Z509 u66 66),Z4928,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1560 96),Z5930,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R (R Z7426 u85 85) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3561⟩,⟨⟨Z706,Z5157,Z706,Z706⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6356 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2712 113),(R Z7688 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3860⟩,⟨⟨Z1041,Z5394,Z1041,Z1041⟩,⟨Z2021,(R Z6616 u101 101),Z2021,Z2021⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4224⟩⟩,⟨⟨⟨Z346,Z4768,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5757,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),(R Z7207 u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337⟩,⟨⟨(R Z559 u67 67),Z4974,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1605 96),Z6040,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R Z7453 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3637⟩,⟨⟨Z749,Z5198,Z749,Z749⟩,⟨Z1850,(R Z6456 u85 85),Z1850,Z1850⟩,⟨(R Z2781 u114 114),Z7748,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3884⟩,⟨⟨Z1138,Z5442,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6796,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3078 u58 58),Z4348⟩⟩⟩,⟨⟨⟨⟨Z160,Z4548,Z160,Z160⟩,⟨Z1194,Z5506,Z1194,Z1194⟩,⟨(R Z2134 u121 121),(R Z6859 u101 101),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3151⟩,⟨⟨Z404,Z4871,Z404,Z404⟩,⟨Z1485,Z5813,Z1485,Z1485⟩,⟨Z2318,Z7302,Z2318,Z2318⟩,Z3434⟩,⟨⟨Z618,Z5059,Z618,Z618⟩,⟨(R u96 Z1652 96),(R Z6186 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R Z7539 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3710⟩,⟨⟨Z894,Z5261,Z894,Z894⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6516 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2834 u115 115),Z4068⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4676,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1241 96),Z5581,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 Z2179 122),(R (R Z6984 u89 89) u101 101),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u122 Z3202 122)⟩,⟨⟨Z486,Z4915,Z486,Z486⟩,⟨(R u32 Z1532 32),Z5859,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z7377,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3509⟩,⟨⟨(R Z668 u69 69),Z5091,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6272,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2648,(R Z7645 u85 85),Z2648,Z2648⟩,Z3820⟩,⟨⟨(R Z1010 u19 19),Z5368,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R Z1972 u101 101),Z6585,(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z2890,Z4168⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4750,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u122 Z1351 122),Z5718,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u123 Z2229 123),(R Z7118 u89 89),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z519,Z4933,Z519,Z519⟩,⟨(R u32 Z1575 32),(R Z5985 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z7430 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3579⟩,⟨⟨Z716,Z5164,Z716,Z716⟩,⟨Z1821,(R Z6369 u101 101),Z1821,Z1821⟩,⟨Z2748,(R (R Z7697 u89 89) u101 101),Z2748,Z2748⟩,Z3866⟩,⟨⟨(R u5 Z1056 5),Z5410,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R Z2025 u101 101),Z6636,(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R u123 Z3035 123),Z4248⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4773,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1431 32),Z5764,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z7232 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R Z564 u67 67),Z5007,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1628 32),Z6061,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z7462 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3644⟩,⟨⟨Z765,Z5206,Z765,Z765⟩,⟨Z1854,(R (R Z6464 u85 85) u101 101),Z1854,Z1854⟩,⟨Z2787,(R Z7775 u101 101),Z2787,Z2787⟩,Z3984⟩,⟨⟨(R Z1142 u85 85),Z5457,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2067 112),(R Z6819 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 Z3086 123),Z4404⟩⟩⟩,⟨⟨⟨⟨Z184,Z4584,Z184,Z184⟩,⟨(R u32 Z1206 32),Z5520,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2154,(R Z6909 u101 101),Z2154,Z2154⟩,(R Z3156 u121 121)⟩,⟨⟨(R u65 Z441 65),Z4900,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1508,Z5818,Z1508,Z1508⟩,⟨Z2333,(R Z7336 u85 85),Z2333,Z2333⟩,Z3455⟩,⟨⟨Z634,Z5066,Z634,Z634⟩,⟨(R u96 Z1658 96),(R Z6202 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z7551,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3758⟩,⟨⟨Z920,Z5291,Z920,Z920⟩,⟨Z1934,Z6535,Z1934,Z1934⟩,Z2840,Z4092⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4708,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1247 96),Z5600,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2184,(R Z7009 u101 101),Z2184,Z2184⟩,(R Z3233 u59 59)⟩,⟨⟨Z492,Z4919,Z492,Z492⟩,⟨(R u96 Z1546 96),Z5865,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z7399 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515⟩,⟨⟨Z676,Z5114,Z676,Z676⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6302 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2672,(R Z7659 u85 85),Z2672,Z2672⟩,Z3827⟩,⟨⟨(R u83 Z1018 83),Z5374,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1989,(R Z6601 u101 101),Z1989,Z1989⟩,(R u57 (R u49 Z2911 49) 57),Z4188⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4754,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,Z5733,Z1360,Z1360⟩,⟨(R u123 Z2235 123),(R Z7129 u101 101),(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z539,Z4959,Z539,Z539⟩,⟨(R u32 Z1581 32),Z5996,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R (R Z7436 u89 89) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3615⟩,⟨⟨Z720,Z5176,Z720,Z720⟩,⟨Z1832,Z6381,Z1832,Z1832⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7705 u89 89) u101 101),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3875⟩,⟨⟨Z1102,Z5415,Z1102,Z1102⟩,⟨(R u48 Z2038 48),Z6660,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u123 (R Z3048 u121 121) 123),Z4280⟩⟩,⟨⟨⟨Z360,Z4778,Z360,Z360⟩,⟨(R u96 Z1445 96),Z5779,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R Z7244 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨Z574,Z5014,Z574,Z574⟩,⟨(R u32 Z1637 32),Z6076,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2437 112),Z7468,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨Z774,Z5216,Z774,Z774⟩,⟨Z1859,(R Z6472 u85 85),Z1859,Z1859⟩,⟨Z2807,(R Z7798 u101 101),Z2807,Z2807⟩,Z4000⟩,⟨⟨(R Z1146 u85 85),Z5472,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2074 112),(R Z6824 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108,Z4436⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4616,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5548,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2165 122),(R Z6938 u101 101),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R Z3181 u58 58)⟩,⟨⟨(R Z455 u89 89),Z4905,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1516 u85 85),Z5833,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2343 u101 101),(R (R Z7345 u89 89) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3467⟩,⟨⟨Z650,Z5071,Z650,Z650⟩,⟨Z1712,Z6229,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5319,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1962,Z6548,Z1962,Z1962⟩,Z2865,Z4124⟩⟩,⟨⟨⟨Z262,Z4734,Z262,Z262⟩,⟨Z1307,Z5620,Z1307,Z1307⟩,⟨Z2204,(R Z7070 u85 85),Z2204,Z2204⟩,(R u123 Z3248 123)⟩,⟨⟨Z501,Z4923,Z501,Z501⟩,⟨(R u96 Z1556 96),Z5869,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z7410,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3531⟩,⟨⟨Z702,Z5139,Z702,Z702⟩,⟨Z1796,Z6321,Z1796,Z1796⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7667 u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3832⟩,⟨⟨(R u83 Z1023 83),Z5385,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2002,(R Z6608 u101 101),Z2002,Z2002⟩,(R u122 Z2991 122),Z4204⟩⟩,⟨⟨⟨Z310,Z4761,Z310,Z310⟩,⟨(R u83 Z1403 83),Z5749,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u48 Z2248 48),(R Z7191 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨Z548,Z4968,Z548,Z548⟩,⟨(R u96 Z1601 96),Z6012,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z7443 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨Z736,Z5191,Z736,Z736⟩,⟨Z1845,Z6400,Z1845,Z1845⟩,⟨Z2770,(R (R Z7711 u89 89) u101 101),Z2770,Z2770⟩,Z3880⟩,⟨⟨Z1121,Z5432,Z1121,Z1121⟩,⟨(R u48 Z2045 48),Z6757,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3073 u58 58) u59 59),Z4328⟩⟩,⟨⟨⟨Z380,Z4794,Z380,Z380⟩,⟨(R u96 Z1452 96),Z5788,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2300,Z7272,Z2300,Z2300⟩,Z3413⟩,⟨⟨Z593,Z5020,Z593,Z593⟩,⟨(R u96 Z1644 96),Z6085,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2464 48),(R (R Z7501 u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5226,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1865,(R Z6492 u85 85),Z1865,Z1865⟩,⟨Z2816,(R Z7807 u101 101),Z2816,Z2816⟩,Z4024⟩,⟨⟨Z1163,Z5482,Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z6830 u89 89),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3115,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨(R u83 Z1191 83),Z5498,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2130 u121 121),(R Z6838 u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3139⟩,⟨⟨Z391,Z4851,Z391,Z391⟩,⟨Z1479,Z5808,Z1479,Z1479⟩,⟨Z2313,Z7298,Z2313,Z2313⟩,Z3424⟩,⟨⟨Z614,Z5056,Z614,Z614⟩,⟨(R u96 Z1649 96),Z6168,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z7515 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3684⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5241,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1870,(R (R Z6504 u89 89) u101 101),Z1870,Z1870⟩,Z2828,Z4052⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4656,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1235 96),Z5564,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u122 Z2172 122),(R Z6975 u85 85),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u122 Z3191 122)⟩,⟨⟨Z478,Z4912,Z478,Z478⟩,⟨(R u32 Z1523 32),Z5849,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R Z7362 u101 101),Z2348,Z2348⟩,Z3495⟩,⟨⟨Z660,Z5080,Z660,Z660⟩,⟨Z1749,Z6253,Z1749,Z1749⟩,⟨Z2645,(R (R Z7639 u85 85) u89 89),Z2645,Z2645⟩,Z3799⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5337,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1969,(R Z6572 u101 101),Z1969,Z1969⟩,Z2879,Z4156⟩⟩,⟨⟨⟨Z289,Z4740,Z289,Z289⟩,⟨Z1347,Z5649,Z1347,Z1347⟩,⟨(R u123 Z2225 123),(R Z7111 u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R u123 Z3255 123)⟩,⟨⟨(R Z510 u66 66),Z4929,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1561 96),Z5934,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R Z7427 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3564⟩,⟨⟨Z707,Z5158,Z707,Z707⟩,⟨Z1818,(R Z6357 u89 89),Z1818,Z1818⟩,⟨(R u113 Z2718 113),(R (R Z7689 u89 89) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3861⟩,⟨⟨Z1044,Z5396,Z1044,Z1044⟩,⟨Z2022,(R Z6628 u101 101),Z2022,Z2022⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4228⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4769,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5758,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R (R Z7227 u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339⟩,⟨⟨(R Z560 u67 67),Z4977,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1606 96),Z6041,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z7454,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3639⟩,⟨⟨Z761,Z5200,Z761,Z761⟩,⟨Z1851,(R Z6460 u85 85),Z1851,Z1851⟩,⟨(R Z2782 u114 114),Z7753,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3886⟩,⟨⟨Z1139,Z5443,Z1139,Z1139⟩,⟨(R u112 Z2061 112),Z6797,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 (R u122 Z3080 122) 123),Z4352⟩⟩⟩,⟨⟨⟨⟨Z161,Z4556,Z161,Z161⟩,⟨(R Z1198 u85 85),Z5507,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2135 u121 121),(R Z6862 u101 101),(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R Z3152 u121 121)⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨Z1486,Z5814,Z1486,Z1486⟩,⟨Z2319,Z7303,Z2319,Z2319⟩,Z3437⟩,⟨⟨Z621,Z5063,Z621,Z621⟩,⟨(R u96 Z1654 96),(R Z6188 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z7540 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3733⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5263,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R Z6520 u89 89),Z1924,Z1924⟩,(R Z2835 u115 115),Z4080⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4688,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1242 96),Z5583,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2180,(R Z6985 u89 89),Z2180,Z2180⟩,(R u122 Z3203 122)⟩,⟨⟨Z488,Z4916,Z488,Z488⟩,⟨(R u32 Z1533 32),Z5862,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7378,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510⟩,⟨⟨(R Z669 u69 69),Z5093,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6276,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7646 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3821⟩,⟨⟨(R Z1014 u19 19),Z5371,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R Z1974 u101 101),Z6588,(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z2891,Z4172⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4751,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u122 Z1352 122),Z5724,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2230,(R (R Z7120 u89 89) u101 101),Z2230,Z2230⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4935,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z5987 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),(R Z7433 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3591⟩,⟨⟨Z717,Z5167,Z717,Z717⟩,⟨Z1822,(R Z6370 u101 101),Z1822,Z1822⟩,⟨Z2749,(R Z7698 u89 89),Z2749,Z2749⟩,Z3868⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5411,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z2026 u101 101),Z6649,(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R u123 Z3044 123),Z4264⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4774,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5765,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R (R Z7240 u89 89) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3357⟩,⟨⟨Z565,Z5008,Z565,Z565⟩,⟨(R u32 Z1630 32),Z6065,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2434 112),(R Z7463 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3645⟩,⟨⟨Z766,Z5212,Z766,Z766⟩,⟨Z1856,(R Z6465 u85 85),Z1856,Z1856⟩,⟨Z2795,Z7776,Z2795,Z2795⟩,Z3988⟩,⟨⟨(R Z1143 u85 85),Z5458,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z6821 u85 85) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u122 Z3092 122),Z4416⟩⟩⟩,⟨⟨⟨⟨Z185,Z4588,Z185,Z185⟩,⟨(R u32 Z1210 32),Z5537,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2159 u58 58),(R Z6920 u85 85),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3157 u121 121)⟩,⟨⟨(R u65 Z443 65),Z4902,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5822,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2337,(R Z7337 u85 85),Z2337,Z2337⟩,Z3456⟩,⟨⟨Z645,Z5067,Z645,Z645⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2482 112),Z7556,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5309,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,Z2841,Z4100⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4720,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1255,Z5603,Z1255,Z1255⟩,⟨Z2189,(R Z7010 u101 101),Z2189,Z2189⟩,(R Z3234 u59 59)⟩,⟨⟨Z495,Z4920,Z495,Z495⟩,⟨(R u96 Z1547 96),Z5866,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z7400 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3521⟩,⟨⟨Z694,Z5118,Z694,Z694⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6304 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2673,(R (R Z7660 u85 85) u101 101),Z2673,Z2673⟩,Z3828⟩,⟨⟨(R u83 Z1019 83),Z5377,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1990,(R Z6602 u101 101),Z1990,Z1990⟩,(R u57 (R u49 Z2913 49) 57),Z4192⟩⟩,⟨⟨⟨Z300,Z4755,Z300,Z300⟩,⟨(R (R Z1382 u19 19) u59 59),Z5743,(R (R Z1382 u19 19) u59 59),(R (R Z1382 u19 19) u59 59)⟩,⟨Z2237,(R Z7145 u101 101),Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z541,Z4960,Z541,Z541⟩,⟨(R u32 Z1582 32),(R Z6000 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z7437 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z721,Z5177,Z721,Z721⟩,⟨Z1834,Z6384,Z1834,Z1834⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7706 u89 89) u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3876⟩,⟨⟨Z1104,Z5417,Z1104,Z1104⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z4288⟩⟩,⟨⟨⟨Z377,Z4779,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5784,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R Z7247 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨Z588,Z5015,Z588,Z588⟩,⟨(R u32 Z1639 32),Z6080,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2456 48),Z7469,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3654⟩,⟨⟨Z775,Z5217,Z775,Z775⟩,⟨Z1860,(R Z6476 u85 85),Z1860,Z1860⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7799 u101 101),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4008⟩,⟨⟨Z1147,Z5473,Z1147,Z1147⟩,⟨(R u112 Z2076 112),(R Z6825 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109,Z4444⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4620,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5550,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,(R Z6951 u101 101),Z2167,Z2167⟩,Z3182⟩,⟨⟨Z459,Z4906,Z459,Z459⟩,⟨Z1519,Z5834,Z1519,Z1519⟩,⟨Z2344,(R Z7346 u89 89),Z2344,Z2344⟩,Z3488⟩,⟨⟨Z651,Z5072,Z651,Z651⟩,⟨Z1723,Z6236,Z1723,Z1723⟩,⟨(R u112 Z2487 112),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764⟩,⟨⟨(R u83 Z967 83),Z5322,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1963,Z6552,Z1963,Z1963⟩,Z2866,Z4132⟩⟩,⟨⟨⟨Z263,Z4735,Z263,Z263⟩,⟨Z1315,Z5624,Z1315,Z1315⟩,⟨Z2217,(R Z7074 u101 101),Z2217,Z2217⟩,(R u123 Z3249 123)⟩,⟨⟨Z504,Z4924,Z504,Z504⟩,⟨(R u96 Z1557 96),Z5870,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3533⟩,⟨⟨Z703,Z5140,Z703,Z703⟩,⟨(R Z1812 u115 115),Z6324,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7668 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3854⟩,⟨⟨(R u83 Z1024 83),Z5389,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2009,(R Z6609 u101 101),Z2009,Z2009⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4212⟩⟩,⟨⟨⟨Z334,Z4762,Z334,Z334⟩,⟨(R u123 (R u83 Z1404 83) 123),Z5750,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,⟨(R u48 Z2253 48),(R Z7194 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3331⟩,⟨⟨Z550,Z4969,Z550,Z550⟩,⟨(R u96 Z1602 96),Z6028,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z7445 u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3632⟩,⟨⟨Z741,Z5192,Z741,Z741⟩,⟨Z1846,(R (R Z6449 u85 85) u89 89),Z1846,Z1846⟩,⟨Z2774,(R Z7713 u89 89),Z2774,Z2774⟩,Z3881⟩,⟨⟨Z1133,Z5434,Z1133,Z1133⟩,⟨(R u48 Z2047 48),(R Z6781 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3074 u58 58) u59 59),Z4332⟩⟩,⟨⟨⟨Z382,Z4802,Z382,Z382⟩,⟨(R u96 Z1456 96),Z5795,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2306,Z7273,Z2306,Z2306⟩,Z3417⟩,⟨⟨Z594,Z5028,Z594,Z594⟩,⟨(R u96 Z1645 96),Z6100,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z7503 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5228,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1866,(R Z6493 u89 89),Z1866,Z1866⟩,Z2821,Z4028⟩,⟨⟨Z1164,Z5483,Z1164,Z1164⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6831 u89 89) u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u57 Z3117 57),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4520,Z158,Z158⟩,⟨(R u83 Z1192 83),Z5502,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2131,Z6841,Z2131,Z2131⟩,Z3145⟩,⟨⟨Z392,Z4854,Z392,Z392⟩,⟨Z1483,Z5810,Z1483,Z1483⟩,⟨Z2314,(R Z7299 u101 101),Z2314,Z2314⟩,Z3427⟩,⟨⟨Z616,Z5057,Z616,Z616⟩,⟨(R u96 Z1650 96),Z6172,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z7522,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5258,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,(R Z6508 u89 89),Z1873,Z1873⟩,Z2829,Z4056⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4668,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1236 96),Z5565,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u122 Z2176 122),(R Z6976 u85 85),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3193⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4913,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5850,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z7363,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3496⟩,⟨⟨(R Z665 u69 69),Z5083,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1759 u114 114),(R Z6261 u101 101),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2646,(R (R Z7642 u85 85) u89 89),Z2646,Z2646⟩,Z3811⟩,⟨⟨Z989,Z5364,Z989,Z989⟩,⟨Z1970,Z6577,Z1970,Z1970⟩,Z2887,Z4160⟩⟩,⟨⟨⟨Z293,Z4746,Z293,Z293⟩,⟨(R u122 Z1348 122),Z5652,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u123 Z2227 123),(R Z7112 u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3261⟩,⟨⟨(R Z511 u66 66),Z4930,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1570,Z5956,Z1570,Z1570⟩,⟨(R u112 Z2387 112),(R Z7428 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3566⟩,⟨⟨Z714,Z5160,Z714,Z714⟩,⟨Z1819,Z6361,Z1819,Z1819⟩,⟨(R (R Z2731 u85 85) u101 101),(R Z7690 u89 89),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,Z3862⟩,⟨⟨(R u5 Z1045 5),Z5408,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z2023,Z6632,Z2023,Z2023⟩,(R u123 Z3031 123),Z4232⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4770,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5759,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R Z7230 u85 85) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3341⟩,⟨⟨(R Z562 u67 67),Z5002,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1607 96),Z6045,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7460,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3641⟩,⟨⟨Z762,Z5202,Z762,Z762⟩,⟨Z1852,(R (R Z6461 u85 85) u101 101),Z1852,Z1852⟩,⟨(R Z2785 u114 114),Z7758,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3976⟩,⟨⟨Z1140,Z5446,Z1140,Z1140⟩,⟨(R u112 Z2064 112),Z6800,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 (R u122 Z3081 122) 123),Z4364⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4564,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨Z2136,Z6868,Z2136,Z2136⟩,(R Z3153 u121 121)⟩,⟨⟨(R u65 Z434 65),Z4878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,Z5815,Z1490,Z1490⟩,⟨Z2327,(R (R Z7332 u85 85) u89 89),Z2327,Z2327⟩,Z3452⟩,⟨⟨Z622,Z5064,Z622,Z622⟩,⟨(R u96 Z1656 96),(R Z6192 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),(R Z7545 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3735⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5266,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1930,(R Z6532 u89 89),Z1930,Z1930⟩,(R Z2838 u115 115),Z4084⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4692,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1244 96),Z5585,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u122 Z2181 122),(R Z6991 u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3208⟩,⟨⟨Z489,Z4917,Z489,Z489⟩,⟨(R u32 Z1534 32),Z5863,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z7379,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3512⟩,⟨⟨(R Z670 u69 69),Z5097,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1765,Z6293,Z1765,Z1765⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7652 u85 85) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3823⟩,⟨⟨(R u83 Z1016 83),Z5372,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1976,Z6597,Z1976,Z1976⟩,Z2892,Z4176⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4752,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u122 Z1353 122),Z5725,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u123 Z2231 123),(R Z7122 u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4936,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z5988 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R Z7434 u89 89),Z2401,Z2401⟩,Z3613⟩,⟨⟨Z718,Z5171,Z718,Z718⟩,⟨Z1828,(R Z6372 u101 101),Z1828,Z1828⟩,⟨Z2750,(R Z7699 u89 89),Z2750,Z2750⟩,Z3873⟩,⟨⟨Z1095,Z5413,Z1095,Z1095⟩,⟨(R Z2029 u101 101),Z6652,(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z4272⟩⟩,⟨⟨⟨Z353,Z4775,Z353,Z353⟩,⟨(R u96 Z1440 96),Z5767,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z7241 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3359⟩,⟨⟨Z567,Z5010,Z567,Z567⟩,⟨(R u32 Z1631 32),(R Z6072 u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R Z7464 u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3647⟩,⟨⟨Z771,Z5213,Z771,Z771⟩,⟨Z1857,(R Z6466 u85 85),Z1857,Z1857⟩,⟨Z2796,Z7781,Z2796,Z2796⟩,Z3992⟩,⟨⟨(R Z1144 u85 85),Z5459,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2071 112),(R Z6822 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z4428⟩⟩⟩,⟨⟨⟨⟨Z186,Z4600,Z186,Z186⟩,⟨(R u32 Z1215 32),Z5543,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2162 u58 58),(R Z6924 u101 101),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3158⟩,⟨⟨(R u65 Z447 65),Z4903,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5828,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2340,(R Z7339 u85 85),Z2340,Z2340⟩,Z3460⟩,⟨⟨Z647,Z5069,Z647,Z647⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6212,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2483 112),Z7560,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5312,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1946,(R Z6540 u101 101),Z1946,Z1946⟩,Z2853,Z4104⟩⟩,⟨⟨⟨Z247,Z4732,Z247,Z247⟩,⟨(R u57 Z1261 57),Z5607,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2193,(R Z7011 u101 101),Z2193,Z2193⟩,Z3235⟩,⟨⟨Z497,Z4921,Z497,Z497⟩,⟨(R u96 Z1548 96),Z5867,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7403 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3527⟩,⟨⟨Z695,Z5119,Z695,Z695⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6318 u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2674,(R (R Z7661 u85 85) u101 101),Z2674,Z2674⟩,Z3830⟩,⟨⟨(R u83 Z1021 83),Z5381,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1993,(R Z6603 u101 101),Z1993,Z1993⟩,(R u122 Z2984 122),Z4196⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4757,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u83 Z1394 83),Z5744,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u48 Z2243 48),(R Z7151 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z542,Z4961,Z542,Z542⟩,⟨(R u96 Z1599 96),Z6004,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z7438 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨Z723,Z5186,Z723,Z723⟩,⟨Z1843,Z6385,Z1843,Z1843⟩,⟨Z2762,(R (R Z7707 u89 89) u101 101),Z2762,Z2762⟩,Z3877⟩,⟨⟨Z1105,Z5420,Z1105,Z1105⟩,⟨(R u48 Z2041 48),Z6697,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z4296⟩⟩,⟨⟨⟨Z378,Z4780,Z378,Z378⟩,⟨(R u96 Z1450 96),Z5785,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R Z7265 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨Z590,Z5017,Z590,Z590⟩,⟨(R u32 Z1642 32),Z6081,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2460 48),Z7470,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3656⟩,⟨⟨Z777,Z5222,Z777,Z777⟩,⟨Z1863,(R Z6480 u85 85),Z1863,Z1863⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7802 u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4012⟩,⟨⟨Z1148,Z5480,Z1148,Z1148⟩,⟨Z2083,(R Z6828 u85 85),Z2083,Z2083⟩,(R u57 Z3111 57),Z4452⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4632,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5561,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u122 Z2168 122),(R (R Z6971 u85 85) u89 89),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R Z3184 u58 58)⟩,⟨⟨Z471,Z4907,Z471,Z471⟩,⟨(R u32 Z1520 32),Z5836,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2345 u101 101),(R Z7352 u89 89),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3489⟩,⟨⟨Z654,Z5073,Z654,Z654⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6245 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2516 113),(R (R Z7636 u85 85) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5330,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1966,Z6565,Z1966,Z1966⟩,Z2867,Z4140⟩⟩,⟨⟨⟨Z267,Z4736,Z267,Z267⟩,⟨(R Z1329 u58 58),Z5627,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u123 Z2218 123),(R Z7087 u101 101),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u123 Z3250 123)⟩,⟨⟨(R Z506 u66 66),Z4926,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1558 96),Z5871,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z7424 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3534⟩,⟨⟨Z704,Z5143,Z704,Z704⟩,⟨(R (R Z1814 u67 67) u115 115),Z6328,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2680 u114 114),(R Z7669 u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3858⟩,⟨⟨(R u83 Z1025 83),Z5392,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2010,(R Z6612 u101 101),Z2010,Z2010⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4216⟩⟩,⟨⟨⟨Z335,Z4763,Z335,Z335⟩,⟨(R u123 Z1405 123),Z5751,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2254 48),Z7197,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨Z554,Z4971,Z554,Z554⟩,⟨(R u96 Z1603 96),Z6029,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z7446,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3633⟩,⟨⟨Z746,Z5194,Z746,Z746⟩,⟨Z1847,(R (R Z6450 u85 85) u89 89),Z1847,Z1847⟩,⟨Z2775,(R Z7741 u101 101),Z2775,Z2775⟩,Z3882⟩,⟨⟨Z1134,Z5435,Z1134,Z1134⟩,⟨(R u48 Z2048 48),(R Z6785 u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3075 u58 58) u59 59),Z4336⟩⟩,⟨⟨⟨Z383,Z4812,Z383,Z383⟩,⟨(R u96 Z1457 96),Z5797,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z7274,Z2308,Z2308⟩,Z3418⟩,⟨⟨Z595,Z5035,Z595,Z595⟩,⟨(R u96 Z1646 96),(R Z6124 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),(R (R Z7504 u85 85) u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5236,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1867,(R Z6494 u89 89),Z1867,Z1867⟩,Z2822,Z4032⟩,⟨⟨(R Z1173 u19 19),Z5484,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2110,(R Z6832 u89 89),Z2110,Z2110⟩,(R u57 Z3118 57),Z4496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20984 ok20984)
