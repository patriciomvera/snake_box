import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 1107966880112853012) (lf 57349)) (node (lf 101166882300068) (lf 5829873772398985314328) (lf 101166882300068) (lf 101166882300068)) (node (lf 1695823) (lf 7822320309438543102010) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 738665108498317320) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42332338626565) (lf 100066498117656) (lf 8781541981979301953572) (lf 42332338626565)) (node (lf 11879702673) (lf 9150485864056349065240) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 76973061971980) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372058511608756486326) (lf 78074720927756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417811) (lf 981879287706239020) (lf 1126035154961088550) (lf 417811)) (node (lf 16845873339) (lf 8043564134837543878696) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1107975676205760545) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 909804097791148044) (lf 2105473) (lf 2105473))) (node (node (lf 119859250954386) (lf 1144027565989544014) (lf 1108019656671526962) (lf 119859250954386)) (node (lf 1671368) (lf 7600869301964008489006) (lf 1671368) (lf 1671368)) (node (lf 14967070935) (lf 13557309514) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 78072573739022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 9002956945263654748180) (lf 2483200005)) (node (lf 59926672416811) (lf 7895918115857467949080) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858267791) (lf 8043735291414593568844) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946257) (lf 1071931485487153160) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 900809546141335580) (lf 9224317882944665042980) (lf 1171471)) (node (lf 31339638579221) (lf 8043555121041219354652) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443416787) (lf 88520215904270) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 9224038646573628030988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 83418980840614172431630340) (lf 1135002774548742190) (lf 945866977925742634) (lf 83418980840614172431630340)) (node (lf 12685107357) (lf 7600977385056530694184) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 130852689133606) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 1098955282677858316) (lf 3326211) (lf 3326211))) (node (node (lf 6375596047) (lf 6198790635077291409424) (lf 135253218738246) (lf 6375596047)) (node (lf 127007486173319) (lf 7822347324439237607470) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105567) (lf 884769) (lf 2105567) (lf 2105567)) (node (lf 3424565) (lf 9076743918260092289038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3539325) (lf 891802890870767652) (lf 1122313)) (node (lf 103365704188044) (lf 8043537104443686584344) (lf 103365704188044) (lf 103365704188044)) (node (lf 8781650092566125265038) (lf 10805583910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 7748524298456525225992) (lf 2007157) (lf 2007157))) (node (node (lf 113811198828687) (lf 918823944785068062) (lf 108856349114406) (lf 113811198828687)) (node (lf 1098979476296204436) (lf 7600977378459460927516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839151175) (lf 1157515274120101908) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 76973062012940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838725127) (lf 112162401181772) (lf 137447141638186) (lf 5838725127)) (node (lf 12819325103) (lf 6862999537914772619308) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 141303619682346) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 7305649321597894688782) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 7600761199080276983824) (lf 135253487173706) (lf 1351717)) (node (lf 14027399305) (lf 7600896326860307644468) (lf 14027399305) (lf 14027399305)) (node (lf 1925283) (lf 1157560360539963508) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 738671706104954900) (lf 3457353) (lf 3457353)))) (node (node (node (lf 756688309946753158) (lf 837759150552727568) (lf 1098968476816850980) (lf 756688309946753158)) (node (lf 130853696299150) (lf 8043564126041450856472) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027448465) (lf 725157614727577612) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 135249057988616) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 97316511015053) (lf 954855490918711336) (lf 1071967769371164710) (lf 97316511015053)) (node (lf 12416639157) (lf 8855220868584682405918) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101254) (lf 1157560354097512468) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69826975227967) (lf 9395650572) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 972865490711117960) (lf 1144016570873266234) (lf 1107996566926999602) (lf 972865490711117960)) (node (lf 1564849) (lf 7822320301741961707564) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 1157536168196784198) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 1098956382188912654) (lf 3440925) (lf 3440925))) (node (node (lf 25841275035655) (lf 7527055287578597376016) (lf 16375513196) (lf 25841275035655)) (node (lf 128656686547147) (lf 1144024268729729096) (lf 128656686547147) (lf 128656686547147)) (node (lf 7584194605) (lf 7305550239107557474312) (lf 7584194605) (lf 7584194605)) (node (lf 3342675) (lf 1107966880112754708) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155655) (lf 3408241) (lf 891794097328144404) (lf 155655)) (node (lf 828759099802157192) (lf 819740904289173528) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028197556295) (lf 7822338323837052616762) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 7748371176069194350600) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 42333143932933) (lf 954852741401444376) (lf 7748542328248197529636) (lf 42333143932933)) (node (lf 16174686381) (lf 6420178592157042720796) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895442) (lf 1157555955514064908) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710125068344) (lf 9224011624975863758860) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 409642) (lf 14161191059)) (node (lf 4094124085) (lf 7896017203845363302440) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 10804871206) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 115458116829196) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875768844) (lf 981902377450422358) (lf 909835983628353606) (lf 10478164982626875768844)) (node (lf 47834058006599) (lf 963870387493060654) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 1157555959674814538) (lf 14967038159) (lf 14967038159)) (node (lf 3326251) (lf 7748524301755060109326) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 130851816718356) (lf 2617319431)) (node (lf 59927477723179) (lf 9297870665461944008728) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 8043735292514105196622) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188794928) (lf 74770146476040) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863553039) (lf 963859940924637212) (lf 135250937036836) (lf 43433863553039)) (node (lf 64324987412501) (lf 7600842270470639566876) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368533) (lf 9529729038) (lf 14564368533) (lf 14564368533)) (node (lf 1702429936633724986) (lf 7305649320498383061004) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 117108525703317) (lf 900818892459933748) (lf 1107996566926999594) (lf 117108525703317)) (node (lf 16980091061) (lf 9150512894450206359592) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 108862456250410) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 9076897039547911536652) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 7526956208386795044880) (lf 1107994367904022598) (lf 14966841503)) (node (lf 1035941177416278150) (lf 9298086850338686091310) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105565) (lf 16375513121) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 134149948997646) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666164741) (lf 3441023) (lf 90167201546276) (lf 22541666164741)) (node (lf 26941189349391) (lf 9371702677753190219800) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 9076689871766028861448) (lf 8389566517) (lf 8389566517))) (node (node (lf 927837191354318991) (lf 1080953531370700830) (lf 115454224252966) (lf 927837191354318991)) (node (lf 135252682408119) (lf 8043708243428550230044) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986667591) (lf 141297176625172) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672658419772) (lf 891789696731267084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047977422405638) (lf 119858982576218) (lf 909835981346619442) (lf 1252047977422405638)) (node (lf 12819292319) (lf 9371756731943835041836) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 141300532297778) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 738668411462385678) (lf 3277077) (lf 3277077))) (node (node (lf 29139809902597) (lf 6420178585559972954128) (lf 1107996566927278154) (lf 29139809902597)) (node (lf 50033081294923) (lf 8043699249423435006004) (lf 50033081294923) (lf 50033081294923)) (node (lf 892965) (lf 6051162634893771505672) (lf 892965) (lf 892965)) (node (lf 3260747) (lf 90169885884436) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900812294652559497) (lf 954852740864573456) (lf 909817289648783396) (lf 900812294652559497)) (node (lf 1450033) (lf 819754098428903448) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 738678858970333196) (lf 16174948553) (lf 16174948553)) (node (lf 205616728432726) (lf 1125974681821478920) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 114910844559503) (lf 1116985077504344104) (lf 1108000964973576230) (lf 114910844559503)) (node (lf 12416622761) (lf 1080963976731164702) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 141298250367012) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 1107962482066341900) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12550660253) (lf 1117002669690388552) (lf 1098993765584617522) (lf 12550660253)) (node (lf 1548465) (lf 7896125292435443646508) (lf 1548465) (lf 1548465)) (node (lf 9298154428528259072156) (lf 13288874054) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3473695) (lf 909805195020812302) (lf 3473695) (lf 3473695))) (node (node (lf 161630893957126) (lf 963870385479794704) (lf 135255903092846) (lf 161630893957126)) (node (lf 59928820162635) (lf 1117005969500340302) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501005) (lf 8781289765007005958152) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 9932455956) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 9224263830953043476500) (lf 1335431)) (node (lf 32438747488267) (lf 9371648634557661675544) (lf 32438747488267) (lf 32438747488267)) (node (lf 52232104501263) (lf 8855364999165921312826) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773255855) (lf 9002749773083725561864) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 112710479126669) (lf 1134996726496591896) (lf 9002920925262728740900) (lf 112710479126669)) (node (lf 8855234388183685070992) (lf 6420223628153316507676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544200349672429731860) (lf 1157560353560641548) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153058410315284696) (lf 666609714020384780) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 29139004497941) (lf 900815593925050414) (lf 137447141163050) (lf 29139004497941)) (node (lf 4094074925) (lf 963870387090407464) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 108862456250406) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 9076743917160580661260) (lf 2105585) (lf 2105585))) (node (node (lf 10537312397) (lf 1144031964036055126) (lf 115462009143366) (lf 10537312397)) (node (lf 1468220762355195910) (lf 8043618181331607306286) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14966972575) (lf 17248698450) (lf 14966972575) (lf 14966972575)) (node (lf 3506477) (lf 9076689875064563744782) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3277179) (lf 1098959680724369428) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 6641584554839210524696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491847) (lf 9150666037728258162766) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731607728) (lf 1098953083654062088) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 25840603750407) (lf 1134996726765027356) (lf 1107975676206350372) (lf 25840603750407)) (node (lf 134702591025317) (lf 900819991501799452) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206549) (lf 88520216379406) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067032763) (lf 738667311950757900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 954848893111279762) (lf 963869287243235380) (lf 1108000964973576234) (lf 954848893111279762)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 14967070923) (lf 115459526115370) (lf 14967070923) (lf 14967070923)) (node (lf 3211529) (lf 7305577264003856629774) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 9297843639466133225488) (lf 9224480031222948347974) (lf 270365)) (node (lf 48933166964745) (lf 9298140893534214635566) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777825) (lf 17249026170) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 1125977980356362254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926082057) (lf 734170311808974864) (lf 1125990074983694372) (lf 40134926082057)) (node (lf 34637770743823) (lf 6641611576436974796824) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965261) (lf 88519813251080) (lf 7583965261) (lf 7583965261)) (node (lf 134706483601589) (lf 9002920909869565952008) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 26939175854089) (lf 774711505823563816) (lf 134148203626534) (lf 26939175854089)) (node (lf 16510337207) (lf 819747501761691678) (lf 16510337207) (lf 16510337207)) (node (lf 122609976631495) (lf 909815645347594260) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245789) (lf 76973062045708) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5972893717) (lf 139650191876222) (lf 1071965570347876402) (lf 5972893717)) (node (lf 17114325151) (lf 1080963977670688812) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 409633) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 9224110705267177717774) (lf 3326231) (lf 3326231))) (node (node (lf 3020201989) (lf 8043492064049366286352) (lf 14093746258) (lf 3020201989)) (node (lf 1486237360156401674) (lf 9371927873127721943092) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781959) (lf 630578721870413832) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 9076536755975767752724) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885804043) (lf 1134996725959720976) (lf 1071946878650040356) (lf 2885804043)) (node (lf 3288703017) (lf 918834389742878744) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 141296639754252) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 9224470989938833129480) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674566190327676371080) (lf 810742501865848876) (lf 16509747238) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9150666011339979096094) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 11006910500) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824415) (lf 108861046964236) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14698373277) (lf 981896879892283468) (lf 16375513138) (lf 14698373277)) (node (lf 1515681) (lf 7896134299634698403884) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1071965573770756166) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 1071934784022069262) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 8043618164838932889616) (lf 1126034055449444460) (lf 31338833174565)) (node (lf 14027432139) (lf 1080981570527821910) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 1107966880112787476) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1409359877) (lf 3277175) (lf 9224281845351552991252) (lf 1409359877)) (node (lf 1342104577746755594) (lf 819742003800817688) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912858300615) (lf 9298122885732774887482) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762365821102) (lf 74770146443272) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 112160656195725) (lf 783715955829489692) (lf 945846088949710884) (lf 112160656195725)) (node (lf 1378133375302656018) (lf 8043537106642709839900) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 119311307530389) (lf 88520215805966) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410180837560) (lf 666609717912698892) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801155093) (lf 963865988708352046) (lf 108858899480618) (lf 46732801155093)) (node (lf 8389107757) (lf 7527109343968265453608) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 1318950) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 134149814779916) (lf 3227907) (lf 3227907))) (node (node (lf 14832345229) (lf 1144046257687216240) (lf 9224317901636362715206) (lf 14832345229)) (node (lf 113812943986823) (lf 9371783754641110941742) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 1108000967859552338) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277107) (lf 9076707889463073259534) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9076897043945958047764) (lf 9597689991)) (node (lf 846773498580074636) (lf 7527028270378879615000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297862) (lf 9150666042126304673878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 1098953083654127624) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 810737553727979550) (lf 9224443983734231646244) (lf 96217938927759)) (node (lf 134702322458773) (lf 7527109337371195686940) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 1098966829294845966) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034555501134042) (lf 9224110704167666089996) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 5838675987) (lf 1135006073083625524) (lf 16509747242) (lf 5838675987)) (node (lf 4228243487) (lf 7600842279266732589100) (lf 4228243487) (lf 4228243487)) (node (lf 16846119123) (lf 2105386) (lf 16846119123) (lf 16846119123)) (node (lf 3293455) (lf 9224038647673139658766) (lf 3293455) (lf 3293455))) (node (node (lf 1319069) (lf 6420169578360718196752) (lf 9224317903835385970762) (lf 1319069)) (node (lf 14564270279) (lf 9372062977818008420398) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 141303619682412) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 9076897040647423164430) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92919001391241) (lf 774708755769425936) (lf 945846087204552740) (lf 92919001391241)) (node (lf 131403519221903) (lf 7527055291976643887128) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 9127075848) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 9076743914961557405704) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072140) (lf 837761900606865448) (lf 1071965570347876390) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 8043555122140730982430) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 9932382228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606779068) (lf 1125976880844193804) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 119307280490633) (lf 963872585778118714) (lf 945866977925742642) (lf 119307280490633)) (node (lf 499769) (lf 7822257251347178405932) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 141303216980018) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 909805195020779534) (lf 3490073) (lf 3490073))) (node (node (lf 810742502202319010) (lf 7600833256674315042832) (lf 9076870056433054236754) (lf 810742502202319010)) (node (lf 129207314784459) (lf 1144016572148334650) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 6051171642093026263048) (lf 16846250187) (lf 16846250187)) (node (lf 3195219) (lf 9932423188) (lf 3195219) (lf 3195219)))) (node (node (node (lf 15944059559947) (lf 756694357796782104) (lf 7453376408669798318116) (lf 15944059559947)) (node (lf 7583703081) (lf 981884784526180376) (lf 7583703081) (lf 7583703081)) (node (lf 1522263958689046546) (lf 909815644810723340) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9372063017957968363702) (lf 639588116256112652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1204243) (lf 918828892922937388) (lf 135247849947174) (lf 1204243)) (node (lf 33539064487979) (lf 6641611585233067819048) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 1157555957124677668) (lf 8120901657) (lf 8120901657)) (node (lf 140203773386943) (lf 9076689873965052117004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698373267) (lf 1144026466477916236) (lf 137447141638194) (lf 14698373267)) (node (lf 2105505) (lf 9371900847131911159852) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1157560357452955718) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 891790796242960398) (lf 3326247) (lf 3326247))) (node (node (lf 10920724719606218129416) (lf 9371864802941729341456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 121509793849485) (lf 1144046258962284656) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 9002677715489687502856) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 9932521492) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7453376399873705295892) (lf 90117)) (node (lf 96768365985928) (lf 6198808653873847435288) (lf 96768365985928) (lf 96768365985928)) (node (lf 61028331806795) (lf 7896107285733515526202) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192090831) (lf 738665109035188232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 24740957921293) (lf 837759151089598488) (lf 9002902910864219226148) (lf 24740957921293)) (node (lf 16174686383) (lf 9150666008041444212760) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 88520082161676) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2039929) (lf 639588120148426764) (lf 2039929) (lf 2039929))) (node (node (lf 679955) (lf 1080958479508570156) (lf 108856349179946) (lf 679955)) (node (lf 16845889723) (lf 819754099502645288) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1107975676944629796) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 9002920912068589207564) (lf 1056895) (lf 1056895))) (node (node (lf 119859250970770) (lf 963886879429279828) (lf 1126035154961088562) (lf 119859250970770)) (node (lf 1736904) (lf 8043591159733843034158) (lf 1736904) (lf 1736904)) (node (lf 14967070927) (lf 17248632906) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 1071934784022134798) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9076743921558627172372) (lf 1105927)) (node (lf 33538124898341) (lf 8043492068447412797464) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 9371900864724097204300) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242032) (lf 1098953083654029320) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 25839664226311) (lf 918823944650850332) (lf 11006738468) (lf 25839664226311)) (node (lf 33538661834789) (lf 9297933718055750565916) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916693) (lf 891801246435426318) (lf 14295916693) (lf 14295916693)) (node (lf 69827243499579) (lf 738667307253137420) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 83418980840616371454885892) (lf 1144009973803499566) (lf 13556596778) (lf 83418980840616371454885892)) (node (lf 16980091067) (lf 8043699242826365239336) (lf 16980091067) (lf 16980091067)) (node (lf 14832853203) (lf 141303216980006) (lf 14832853203) (lf 14832853203)) (node (lf 3350935) (lf 1107962482066817036) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613844549646) (lf 6346364587667236257808) (lf 137452242026566) (lf 10551960982613844549646)) (node (lf 127008023044231) (lf 7896134300734210031662) (lf 127008023044231) (lf 127008023044231)) (node (lf 1826977) (lf 1056876) (lf 1826977) (lf 1826977)) (node (lf 3391803) (lf 9224317870850037137422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 909817289648685092) (lf 13745036271621)) (node (lf 846773498580074636) (lf 8855193843688383250456) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092016033906830) (lf 141303753916449) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206245908614) (lf 927831144039825438) (lf 111055640805414) (lf 783713206245908614)) (node (lf 1098981675319459988) (lf 7822338307344378200092) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7986667603) (lf 88520618459156) (lf 7986667603) (lf 7986667603)) (node (lf 9372076526007534436538) (lf 1071933684510408716) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1252017190694174726) (lf 113261912809550) (lf 1108016358136594474) (lf 1252017190694174726)) (node (lf 12819325087) (lf 7527082324569524437036) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 141303753916458) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 7453223274187839537166) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 7895909104260166680592) (lf 137452510462026) (lf 29140078370853)) (node (lf 14564270217) (lf 8043618184630142189620) (lf 14564270217) (lf 14564270217)) (node (lf 1990819) (lf 1157562559563251828) (lf 1990819) (lf 1990819)) (node (lf 3539273) (lf 7305649324896429572116) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900803498022609030) (lf 900809545336029200) (lf 1107975676205809700) (lf 900803498022609030)) (node (lf 1071961176731410574) (lf 9150368770466037219352) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432137) (lf 725160913262510092) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 137448081276936) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114908697059469) (lf 963862690173468712) (lf 14093533222) (lf 114908697059469)) (node (lf 12416639145) (lf 819754098831556638) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 1125981278890631188) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186634747998) (lf 76973062111244) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 972878685320454292) (lf 927851485340483656) (lf 14093533234) (lf 972878685320454292)) (node (lf 1564833) (lf 7896107278036934131756) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 945864784204152902) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1107963581577871374) (lf 3473693) (lf 3473693))) (node (node (lf 1324083581899038726) (lf 7600842263873569800208) (lf 16509747308) (lf 1324083581899038726)) (node (lf 128657491853515) (lf 963882482657837132) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727060930637) (lf 7453124191697502322696) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391829) (lf 1125981278890672148) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 8781541973183208931348) (lf 155659)) (node (lf 32438747504683) (lf 7379400274593406222360) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 8855355991966666555450) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 90169080578056) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 42334217805837) (lf 963859940656201752) (lf 111061680865316) (lf 42334217805837)) (node (lf 11879653521) (lf 819742004069253148) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113170) (lf 1098966829160628236) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775554777) (lf 6051198665889813790732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1728659) (lf 810743601377476654) (lf 7248166954) (lf 1728659)) (node (lf 4094124077) (lf 900819992307105832) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 17247322150) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 945832894810177548) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958036) (lf 1080981569252753494) (lf 9002920943954426413126) (lf 10478164998020239958036)) (node (lf 1468220762757857351) (lf 1116992774823936046) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 1098989370558283850) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 108861181181966) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 134150351650836) (lf 4764803079)) (node (lf 59926403964941) (lf 9371657641756916432920) (lf 59926403964941) (lf 59926403964941)) (node (lf 131406606491851) (lf 9371900865823608832078) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191877809) (lf 9127149576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 25840603750411) (lf 981874339434151964) (lf 137449960325156) (lf 25840603750411)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 10805690382) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204713140467) (lf 7453223273088327909388) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 117110136316053) (lf 918833290969448500) (lf 14093533226) (lf 117110136316053)) (node (lf 12684992669) (lf 9371873823335123632168) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 141300532297770) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 6051198666989325418510) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 7600743184681767469072) (lf 9003083073541012045894) (lf 999903581619609742)) (node (lf 1035945575462789254) (lf 9371873826633658515502) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810593) (lf 16375619700) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 135249460641806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 1071946878649942052) (lf 22541666230281)) (node (lf 34637770743847) (lf 6420241640352802766872) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965263) (lf 725160912994074632) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 9224263824355973709832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310790) (lf 1116982328389730334) (lf 409638) (lf 927837191354310790)) (node (lf 135252682408119) (lf 9371873816738053865500) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 88520618557460) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 909804095509184524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 131953610481776) (lf 945864778902454322) (lf 1253401)) (node (lf 17114325175) (lf 837769597792239660) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 111061479538738) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 8781388847497343172622) (lf 3211543) (lf 3211543))) (node (node (lf 3557105701) (lf 819742003263946768) (lf 9076870052035007725642) (lf 3557105701)) (node (lf 43435877294091) (lf 9371864822732938641460) (lf 43435877294091) (lf 43435877294091)) (node (lf 958501) (lf 630578717172793352) (lf 958501) (lf 958501)) (node (lf 3293515) (lf 738671709997269012) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006739467) (lf 963859940119330832) (lf 945846087204618276) (lf 1006739467)) (node (lf 3288719401) (lf 7379508360984463310872) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1157515273583230988) (lf 14027399313) (lf 14027399313)) (node (lf 205617131085910) (lf 9003083039456151584776) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 97316510998665) (lf 1134999476013858856) (lf 884774) (lf 97316510998665)) (node (lf 12416622745) (lf 1135007172259708958) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 891802896977936420) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 1125976880844259340) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14698143901) (lf 1135017068199903304) (lf 1108000964973576242) (lf 14698143901)) (node (lf 1548449) (lf 9298077842039919706156) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 13288611910) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 945833992576647182) (lf 3490079) (lf 3490079))) (node (node (lf 161631296610310) (lf 1144014370574942224) (lf 137454926381166) (lf 161631296610310)) (node (lf 59929625469003) (lf 1144027567264612430) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389500973) (lf 6051198663690790535176) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 81371108556820) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 111060607123476) (lf 1335443)) (node (lf 10994520702001000833034) (lf 6198817661073102192664) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 61028197523471) (lf 9298086856935755857978) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 9076536749378697986056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552868493) (lf 1144003925751349272) (lf 9076707901557701165092) (lf 112711552868493)) (node (lf 1378133375302656018) (lf 7379454319987958022172) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 102762974726248130400632852) (lf 725160913396727822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 909835981346619434) (lf 46731190542357)) (node (lf 4094074909) (lf 981884785599922216) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 111061479538726) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 9224317869750525509644) (lf 3162371) (lf 3162371))) (node (node (lf 12684861589) (lf 1144034163059310682) (lf 945864780647383110) (lf 12684861589)) (node (lf 1468220762757849094) (lf 8855274920576303972398) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 17114587295) (lf 141301337915474) (lf 17114587295) (lf 17114587295)) (node (lf 3162419) (lf 111060204470286) (lf 3162419) (lf 3162419)))) (node (node (node (lf 319495) (lf 3342715) (lf 1107966880113328148) (lf 319495)) (node (lf 90673421238059478307602444) (lf 819747501359038488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439662223) (lf 9372062995410194464846) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663295664) (lf 1107960283043020808) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43433863667727) (lf 756694358199435294) (lf 1125990074984267812) (lf 43433863667727)) (node (lf 134702591025301) (lf 963870386285101084) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 1071934784021995534) (lf 16443416725) (lf 16443416725)) (node (lf 140204578660539) (lf 8781388846397831544844) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 954862087250813074) (lf 981883685752750132) (lf 884778) (lf 954862087250813074)) (node (lf 4228341807) (lf 9371927866530652176424) (lf 4228341807) (lf 4228341807)) (node (lf 16846151899) (lf 141301337702442) (lf 16846151899) (lf 16846151899)) (node (lf 3244301) (lf 7453151216593801478158) (lf 3244301) (lf 3244301))) (node (node (lf 270361) (lf 9371630615761105649680) (lf 115462277578826) (lf 270361)) (node (lf 12101460473106039095304) (lf 9150666020136072118318) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 130849266565153) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 9003083042754686468110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 734172510832263184) (lf 90163309264932) (lf 79791760605869319544422404)) (node (lf 61027123585067) (lf 819750799893970968) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448785) (lf 891801246032773128) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 115457848393736) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898505) (lf 783718705078321192) (lf 135247849472038) (lf 44531361898505)) (node (lf 1515577) (lf 7379454321087469649950) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 1157536164841340948) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067245757) (lf 1071933684510441484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5972893705) (lf 918836589504331834) (lf 1098987168514752562) (lf 5972893705)) (node (lf 9371806279240076607646) (lf 1116992774689718316) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 1318962) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 78068144455694) (lf 3375385) (lf 3375385))) (node (node (lf 3557072901) (lf 8043537100045640073232) (lf 130855977467986) (lf 3557072901)) (node (lf 1486237360290619402) (lf 963872587053187130) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 135255904018630) (lf 8781280757807751200776) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408207) (lf 9224110708565712601108) (lf 3408207) (lf 3408207)))) (node (node (node (lf 5033287691) (lf 1144003925214478352) (lf 1098968476816916516) (lf 5033287691)) (node (lf 3288702993) (lf 927841588997636120) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 88520081686540) (lf 50033618231379) (lf 50033618231379)) (node (lf 135805995245751) (lf 6051171644292049518604) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252850316) (lf 100067102187564) (lf 16778215462) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 9298275992726942973982) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 17248321572) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 891789699281633292) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12550660243) (lf 1080976071694614604) (lf 16509747250) (lf 12550660243)) (node (lf 2105529) (lf 8043708252224643252268) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 1157555959406379078) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 1098956382188945422) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 7600977371862391160848) (lf 9224480056511715786868) (lf 22542605918217)) (node (lf 114912724082829) (lf 1135024766056366166) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 7748299118475156291592) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440993) (lf 891794094777843732) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2483101701) (lf 3309943) (lf 115458653700116) (lf 2483101701)) (node (lf 1342104577880973322) (lf 7379409281792660979736) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 131405666967755) (lf 8855419042361449857082) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762097385646) (lf 945830694041731080) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112161729937549) (lf 810737553593761820) (lf 8781596025174830497828) (lf 112161729937549)) (node (lf 168229171781650) (lf 819749700650762268) (lf 168229171781650) (lf 168229171781650)) (node (lf 14832804051) (lf 141296773939214) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315))) (node (node (lf 29139004465157) (lf 981880387217866798) (lf 1071965570347876394) (lf 29139004465157)) (node (lf 8389107741) (lf 7600896320263237877800) (lf 8389107741) (lf 8389107741)) (node (lf 12765696389844770185298) (lf 2105382) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3260675) (lf 135249326424076) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615890572) (lf 1135043456478969976) (lf 13288439878) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 7822320302841473335342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827037) (lf 1157560358258262098) (lf 1827037) (lf 1827037)) (node (lf 3309875) (lf 115458251046926) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 9224470996535902896148) (lf 13355786375)) (node (lf 103365905588388) (lf 7600815246673852039192) (lf 103365905588388) (lf 103365905588388)) (node (lf 8191291231262545068174) (lf 9298276023513268551766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 1107960283043086344) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 100066498166814) (lf 9076897052742051069988) (lf 113810124972175)) (node (lf 846777897163456660) (lf 7600896313666168111132) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973401683) (lf 1107974028549603342) (lf 5973401683) (lf 5973401683)) (node (lf 9372081034555501134010) (lf 76969169698828) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 5838725145) (lf 1144013272338382900) (lf 16778215466) (lf 5838725145)) (node (lf 8523341871) (lf 8855220876281263800364) (lf 8523341871) (lf 8523341871)) (node (lf 16846119115) (lf 17247862826) (lf 16846119115) (lf 16846119115)) (node (lf 3375377) (lf 738668406764765198) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 6641530507245635469328) (lf 13556875338) (lf 1319065)) (node (lf 13490512009) (lf 963870387895713844) (lf 13490512009) (lf 13490512009)) (node (lf 1990887) (lf 141304022384748) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 9224480000436622770190) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187435657) (lf 783715955024183312) (lf 11006197796) (lf 110511187435657)) (node (lf 131404458745999) (lf 7600842268271616311320) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 10805641224) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 9127690248) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429036952849072136) (lf 900812295390167080) (lf 1107994367903711270) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 819750800296624158) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176198) (lf 10805739540) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153060609204125884) (lf 891789696731332620) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 119309428007061) (lf 1080966176089964602) (lf 13556596786) (lf 119309428007061)) (node (lf 96718788214909369626001440) (lf 7896044227642150830124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 141303619682354) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 9529769998) (lf 3522841) (lf 3522841))) (node (node (lf 94569275629730) (lf 7895981161854204739600) (lf 9224444009022999085138) (lf 94569275629730)) (node (lf 129207314800843) (lf 954873084379824200) (lf 129207314800843) (lf 129207314800843)) (node (lf 137454927306954) (lf 639585916427550728) (lf 137454927306954) (lf 137454927306954)) (node (lf 3227987) (lf 81371108524052) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740152582155) (lf 774708756306296856) (lf 7748524313849688014884) (lf 24740152582155)) (node (lf 7583703057) (lf 1116992773347541016) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302098) (lf 945844441829752844) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 9372063017957968232630) (lf 7305550241306580729868) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 172051) (lf 927836092177694764) (lf 1108016358136594470) (lf 172051)) (node (lf 34638576115755) (lf 819750800967712808) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 1098968476816801825) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 9224263826554996965388) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102265185861778) (lf 1080977171206242382) (lf 1099009158747635762) (lf 102265185861778)) (node (lf 9445588753034933305504) (lf 9371909854331165917228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 1126008769299300422) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 909805195020877838) (lf 3424553) (lf 3424553))) (node (node (lf 97318121808009) (lf 8043708236831480463376) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 1135043457754038392) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740367253550) (lf 9076464691784659927048) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3539297) (lf 81371108622356) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 7748524305053594992660) (lf 155653)) (node (lf 101166412497032) (lf 6346382606463792283672) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535523106831) (lf 9150485882748046737466) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735759) (lf 7305649318299359805448) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42333143965709) (lf 900809545872900120) (lf 9076689887159191650340) (lf 42333143965709)) (node (lf 11879686313) (lf 9298275989428408090648) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 141296640294924) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 113643749955258445950812216) (lf 8781289767206029213708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 1116987276527599660) (lf 111055640870954) (lf 5570453523)) (node (lf 137451705696443) (lf 7379508369780556333096) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 1125990077601628196) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 9076707888363561631756) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 1117009266760155220) (lf 7748542346939895201862) (lf 1286173)) (node (lf 1736908) (lf 9371756733043346669614) (lf 1736908) (lf 1736908)) (node (lf 17114587355) (lf 111061479817290) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 1107963581577969678) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 9224317874148572020756) (lf 1006706695)) (node (lf 24741897609229) (lf 8855148807692109463576) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439695047) (lf 9150666036628746534988) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 1107960283042988040) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 25840603766799) (lf 927831143905607708) (lf 130852890460196) (lf 25840603766799)) (node (lf 29140480991253) (lf 9371720694350722990108) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 909815644944941070) (lf 134704470319253) (lf 134704470319253)) (node (lf 1702429936701104186) (lf 738667307521572876) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 117108257235091) (lf 100067639058484) (lf 1071967769371164714) (lf 117108257235091)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 12685058221) (lf 12685058221)) (node (lf 14832853195) (lf 10804936746) (lf 14832853195) (lf 14832853195)) (node (lf 3416479) (lf 1125976880844734476) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 6420151563962208682000) (lf 1071965570348187718) (lf 12819095695)) (node (lf 1035945575865450695) (lf 8855364992568851546158) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810649) (lf 2105452) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 9530343438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 945846087204519972) (lf 22541129293829)) (node (lf 1433647) (lf 9150341748868272947224) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 141304022384673) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 891787500258377736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927828394321764486) (lf 963859941058854942) (lf 344102) (lf 927828394321764486)) (node (lf 9002857885867424645268) (lf 8043699236229295472668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376054855) (lf 141297176592404) (lf 6376054855) (lf 6376054855)) (node (lf 2072701) (lf 1107962482066243596) (lf 2072701) (lf 2072701))) (node (node (lf 10256777031044749737990) (lf 116560447692884) (lf 1108019656671526954) (lf 10256777031044749737990)) (node (lf 17114325179) (lf 7822230229749414133804) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 141304022384682) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 7748371179367729233934) (lf 3522833) (lf 3522833))) (node (node (lf 24741763391493) (lf 9371648630159615164432) (lf 1071967769371443274) (lf 24741763391493)) (node (lf 972891882211819656) (lf 9371783757939645825076) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 133056612319394) (lf 5239505895649074839560) (lf 133056612319394) (lf 133056612319394)) (node (lf 3195211) (lf 7453223277486374420500) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900812294115631238) (lf 918823943845543952) (lf 1125990074983727140) (lf 900812294115631238)) (node (lf 1071961176731410574) (lf 9297942723055982067736) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948557) (lf 1157506477490077708) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 1071931485487726600) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 981877088682983464) (lf 115455969345574) (lf 97316511015049)) (node (lf 12416639129) (lf 7600869293167915466782) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1125981279361122324) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 1071933684510507020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 963880282359513160) (lf 115455969345586) (lf 972878685320454280)) (node (lf 2105535) (lf 9150485875051465343020) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 1157540566243360838) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 78068681359374) (lf 3490077) (lf 3490077))) (node (node (lf 161631296618535) (lf 8855220860888101011472) (lf 16778215532) (lf 161631296618535)) (node (lf 128657491869899) (lf 1144026467752984652) (lf 128657491869899) (lf 128657491869899)) (node (lf 68727060930605) (lf 78074452492296) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424597) (lf 909808493555695636) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1161938600137375748) (lf 3457393) (lf 9002902902068126203924) (lf 1161938600137375748)) (node (lf 25841543503883) (lf 7526974227183351070744) (lf 25841543503883) (lf 25841543503883)) (node (lf 61029271330891) (lf 9298077849736501100602) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203773452495) (lf 738665112927502344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 1080953530968047640) (lf 909817291930681380) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 1157559254048997388) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 666609713215078412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 100067236405294) (lf 130849266090026) (lf 1220629)) (node (lf 4094124061) (lf 927841590071377960) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 10804936742) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 8781596011980690964492) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020239958028) (lf 1117010366271782998) (lf 9076707920249398837318) (lf 10478164998020239958028)) (node (lf 12027664488512367419398) (lf 1144014372588208174) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038111) (lf 14093533217) (lf 14967038111) (lf 14967038111)) (node (lf 3440941) (lf 891790798793261070) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3219847) (lf 135249863294996) (lf 122887)) (node (lf 59926403915789) (lf 6346436649659320827928) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 8855401038958056620110) (lf 122609439694991) (lf 122609439694991)) (node (lf 140753663541456) (lf 74774038790152) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 43432789794827) (lf 1080953531236483100) (lf 1071946878650515492) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 7600869292068403839004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482325) (lf 9530515470) (lf 16443482325) (lf 16443482325)) (node (lf 140204713140443) (lf 7748371178268217606156) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117110136348821) (lf 927840490224205876) (lf 115455969345578) (lf 117110136348821)) (node (lf 16980091053) (lf 7896161319033439420456) (lf 16980091053) (lf 16980091053)) (node (lf 14967070931) (lf 111061479538730) (lf 14967070931) (lf 14967070931)) (node (lf 3547567) (lf 666610812995141646) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 8043465042451602014224) (lf 9076870049835984470086) (lf 1318945)) (node (lf 1035945575865442438) (lf 8855401021365870575662) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777873) (lf 17248977012) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 137448483930126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 1098968476816818212) (lf 40133852274697)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 88519813152776) (lf 5436465169) (lf 5436465169)) (node (lf 7852433461) (lf 111059801817096) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 7248166950) (lf 1187857)) (node (lf 16510288055) (lf 8043735265026314502172) (lf 16510288055) (lf 16510288055)) (node (lf 135804250415315) (lf 141297176690708) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 945832893065019404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893641) (lf 136351656992888) (lf 13288128562) (lf 1677893641)) (node (lf 12819226783) (lf 927841590339813420) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 115459526115378) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 9002749776382260445198) (lf 3277079) (lf 3277079))) (node (node (lf 2751766533) (lf 7526983229984559317008) (lf 9076897073632771997770) (lf 2751766533)) (node (lf 50033081278475) (lf 8043708256622689763380) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577847527) (lf 630578717978099720) (lf 16577847527) (lf 16577847527)) (node (lf 3342667) (lf 8781388850795878055956) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 1080953530431176720) (lf 11006263332) (lf 2885787659)) (node (lf 3288719377) (lf 837769596450062360) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 88520081588236) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 9224443968341068857352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114910844559497) (lf 1144006675268616232) (lf 15972810790) (lf 114910844559497)) (node (lf 16711622837) (lf 7600977379558972555294) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 11006148641) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889951) (lf 7453376395475658784780) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12550643859) (lf 927853684363739212) (lf 884786) (lf 12550643859)) (node (lf 2105533) (lf 9371864818334892130348) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 17248600134) (lf 6376087639) (lf 6376087639)) (node (lf 3522847) (lf 9529802766) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 7527109330774125920272) (lf 135256305746036) (lf 1384489)) (node (lf 59928551710733) (lf 1144030865799495764) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 666607514191822856) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 1071938082556952596) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 10872832134) (lf 3211639) (lf 909808495837659156) (lf 10872832134)) (node (lf 1342104577880981547) (lf 6346391613663047041048) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100949364644900102929465358) (lf 9371873833230728282170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762366017710) (lf 9224110701968642834440) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552966797) (lf 756694358065217564) (lf 9224281854147646013476) (lf 112711552966797)) (node (lf 168229171789875) (lf 7527028272577902870556) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230484) (lf 738668412871671822) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9445854497302812229816) (lf 7748299120674179547148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29138736029701) (lf 927837191689322542) (lf 945864778902454314) (lf 29138736029701)) (node (lf 8389107765) (lf 1116992774421282856) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978131) (lf 115459526115366) (lf 67626206978131) (lf 67626206978131)) (node (lf 3195139) (lf 9396125708) (lf 3195139) (lf 3195139))) (node (node (lf 14832345237) (lf 1117024659922944112) (lf 8781596043866528170054) (lf 14832345237)) (node (lf 118211393167559) (lf 9150422825756193669166) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371950412022486253726) (lf 1157555960211685458) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195187) (lf 909805197302775822) (lf 3195187) (lf 3195187)))) (node (node (node (lf 581639) (lf 3375485) (lf 9003083046053221351444) (lf 581639)) (node (lf 97318390243469) (lf 6862945483724127797272) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 9371927890719907987540) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 9127215112) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723237347941498886) (lf 774708756708950046) (lf 9003083054849314373668) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 981884784794615836) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 1071945231530573838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 138005018534075) (lf 9002749775282748817420) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 954862087519248530) (lf 1080962877555081268) (lf 15972810794) (lf 954862087519248530)) (node (lf 4228341791) (lf 9372062974519473537064) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 344097) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211535) (lf 81373390077966) (lf 3211535) (lf 3211535))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 945866979670638666) (lf 270353)) (node (lf 1477229061658451976) (lf 9298239972726016966702) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1712289) (lf 130852689133676) (lf 1712289) (lf 1712289)) (node (lf 3211591) (lf 9076870019049658892302) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370119) (lf 734173610343907344) (lf 891802890870800420) (lf 110511187370119)) (node (lf 61026049810447) (lf 6862972505321892069400) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965257) (lf 909815644542287880) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 945830695786921992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361882121) (lf 810740302842593320) (lf 945864778902454310) (lf 44531361882121)) (node (lf 3825639465) (lf 7527046288075924013086) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 945844442366623764) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 1098955282677317644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107194376) (lf 927843788759089210) (lf 1107994367903711282) (lf 84628054252200188107194376)) (node (lf 516145) (lf 1144014372453990444) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 2105394) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 78068681326606) (lf 3408153) (lf 3408153))) (node (node (lf 10773132750418941878276) (lf 6420241635954756255760) (lf 134154512400466) (lf 10773132750418941878276)) (node (lf 120410416455883) (lf 981886985562701882) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 9076428662987640897544) (lf 16846282987) (lf 16846282987)) (node (lf 3457359) (lf 81367216209940) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033517067) (lf 734172511369134104) (lf 1107975676205875236) (lf 5033517067)) (node (lf 7583703085) (lf 954863186761908248) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 141296639819788) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310192311) (lf 639588115450806284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850312) (lf 837764099630121004) (lf 130849266565158) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 7527046293573482151976) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 90167201529889) (lf 8120901705) (lf 8120901705)) (node (lf 140204578693311) (lf 8781541968785162420236) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 14698143891) (lf 1117004868713644108) (lf 16778215474) (lf 14698143891)) (node (lf 1450145) (lf 8855364991469339918380) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1098987171535028294) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 1107963581577904142) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663433) (lf 7896125277042280857616) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738507) (lf 1144034164334379098) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 81372987424776) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 909808493555761172) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1409392645) (lf 3342711) (lf 945837292856688660) (lf 1409392645)) (node (lf 1417261) (lf 7600770210677578252312) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 9298239979323086733370) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372022478413690945710) (lf 9127116808) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112161730035853) (lf 100066498150428) (lf 9002956954059747770404) (lf 112161730035853)) (node (lf 1482805) (lf 6862963500321660567580) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 88520215838734) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979483) (lf 9002677717688710758412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46732801187861) (lf 1080959579020197934) (lf 1098987168514752554) (lf 46732801187861)) (node (lf 12685107381) (lf 7822320299542938452008) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185290) (lf 17247862822) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3293443) (lf 137448349712396) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 1144050655733727352) (lf 130855172161606) (lf 1302559)) (node (lf 118210990497927) (lf 9150485876150976970798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 1126015366369067090) (lf 1827033) (lf 1827033)) (node (lf 3326259) (lf 945833994321805326) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 90162772361252) (lf 13355835527)) (node (lf 96768634421388) (lf 7822176175558769311768) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781587041621250719886) (lf 9298239996915272777818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577880275) (lf 1125974681821003784) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 837759151492251678) (lf 9224471005331995918372) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 8043618171436002656284) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376054867) (lf 1125988427059118094) (lf 6376054867) (lf 6376054867)) (node (lf 9372081034555501002938) (lf 945832893064986636) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 5838675975) (lf 102266796531770) (lf 130849266565162) (lf 5838675975)) (node (lf 8523341855) (lf 9297942734051098345516) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 130852689133610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 738668407033200654) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 819740903752302608) (lf 130855440597066) (lf 1319057)) (node (lf 114912455614601) (lf 1144014372990861364) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 1157559260625666158) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 738671705299648532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261177481) (lf 810737552788455440) (lf 90167201579044) (lf 110512261177481)) (node (lf 104465417232526) (lf 7822203197156533583896) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448521) (lf 17248092168) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 130851011411976) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907429036952849055752) (lf 918826693899681832) (lf 13556596774) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101266) (lf 17248190484) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2089087) (lf 909804095509250060) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007049) (lf 1116994973108994106) (lf 111057922768946) (lf 119309428007049)) (node (lf 1564861) (lf 8043618180232095678508) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 141303753916466) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 78072573640718) (lf 3375389) (lf 3375389))) (node (node (lf 98967322140834) (lf 9371720687753653223440) (lf 9224480037820018114642) (lf 98967322140834)) (node (lf 1053962173398221003) (lf 963880283634581576) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8389533805) (lf 639585916695986184) (lf 8389533805) (lf 8389533805)) (node (lf 3277139) (lf 1071938082556919828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 24740957888523) (lf 783715955561054232) (lf 108862657576996) (lf 24740957888523)) (node (lf 11879702701) (lf 1135007171857055768) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519826) (lf 1157540562351046668) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9150697582724241866934) (lf 7453124193896525578252) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 954857689941966892) (lf 1108019656671526950) (lf 3422724115)) (node (lf 67623924949035) (lf 7379481348182792060968) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 1098968479837356068) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 7748542315054057996300) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119857371906194) (lf 1117005968225271886) (lf 1108016358136594482) (lf 119857371906194)) (node (lf 14295867593) (lf 9371927868729675431980) (lf 14295867593) (lf 14295867593)) (node (lf 6375989279) (lf 945866983227408458) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 945833992576712718) (lf 3457321) (lf 3457321))) (node (node (lf 101716168319113) (lf 9150666003643397701648) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 1144050657008795768) (lf 14832738445) (lf 14832738445)) (node (lf 1648379043718479918) (lf 9224038644374604775432) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3211631) (lf 1071938082557018132) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 108861583835156) (lf 90119)) (node (lf 101166882300040) (lf 6420169582758764707864) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232104534087) (lf 7600977394952135344186) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735727) (lf 7453223270889304653832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 927831143637172248) (lf 9224263839749136498724) (lf 42334217707533)) (node (lf 11879686289) (lf 6346391615862070296604) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 1071945231396356108) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710259286072) (lf 9076437672385918910476) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1220755) (lf 1135001675037114412) (lf 115454224252970) (lf 1220755)) (node (lf 1548349) (lf 7600869298665473605672) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1157562554194542628) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 9224281840953506480140) (lf 1056889) (lf 1056889))) (node (node (lf 10478020867438799912972) (lf 1135023665269669972) (lf 111063962566726) (lf 10478020867438799912972)) (node (lf 1630279) (lf 927841590474031150) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 1071967772794011722) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 1125977980355887118) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3506553) (lf 9932996628) (lf 73735)) (node (lf 59926403964965) (lf 9150296712871999160344) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 9298276018015710412876) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 1125974681820905480) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43432789811215) (lf 954852741669879836) (lf 134151425392676) (lf 43432789811215)) (node (lf 64324987412517) (lf 7527055294175667142684) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 945844441963970574) (lf 16443449557) (lf 16443449557)) (node (lf 1702428837122097210) (lf 738667308058443788) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 99516339658901) (lf 837768497676632116) (lf 1098989367538040874) (lf 99516339658901)) (node (lf 12685058205) (lf 8043708250025619996712) (lf 12685058205) (lf 12685058205)) (node (lf 16846135515) (lf 17247387690) (lf 16846135515) (lf 16846135515)) (node (lf 3449251) (lf 9003083041655174840332) (lf 3449251) (lf 3449251))) (node (node (lf 14966579343) (lf 819738704729014288) (lf 1098987168515063878) (lf 14966579343)) (node (lf 963883583378350214) (lf 9150512897748741242926) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810641) (lf 17248927854) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 130851414065166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133315338245) (lf 3408255) (lf 11006165028) (lf 40133315338245)) (node (lf 26941189349415) (lf 9297915701458217795608) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 725156514947497992) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 9002902895471056437256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837190414786694) (lf 981874339568369694) (lf 135247849406502) (lf 927837190414786694)) (node (lf 12752191671) (lf 9371864809538799108124) (lf 12752191671) (lf 12752191671)) (node (lf 7986733143) (lf 88520618491924) (lf 7986733143) (lf 7986733143)) (node (lf 68727732084845) (lf 76969169731596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252047977019752454) (lf 117659959320662) (lf 1126034055449444394) (lf 1252047977019752454)) (node (lf 12819292335) (lf 8043591158634331406380) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 108862456250418) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 90169483231246) (lf 3178773) (lf 3178773))) (node (node (lf 3020234789) (lf 6346391609265000529936) (lf 1098989367538319434) (lf 3020234789)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 958573) (lf 5460866824533992112136) (lf 958573) (lf 958573)) (node (lf 3244363) (lf 7748371182666264117268) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652502150) (lf 927831143100301328) (lf 891802890870865956) (lf 900812294652502150)) (node (lf 130854635823246) (lf 9371729699350954491928) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027432081) (lf 738667307118895116) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1098953083654602760) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059465) (lf 1080956280485314600) (lf 1071972167417741350) (lf 114908697059465)) (node (lf 16711622839) (lf 981884784928833566) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 90162772344865) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 1098955282677383180) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7969822190145161560200) (lf 1080973872671359048) (lf 1071972167417741362) (lf 7969822190145161560200)) (node (lf 1548473) (lf 7600977387255553949740) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 13288128545) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 891790796242894862) (lf 3359007) (lf 3359007))) (node (node (lf 1324083581899038726) (lf 8043591143241168617488) (lf 134156391448686) (lf 1324083581899038726)) (node (lf 1679437) (lf 1080977172481310798) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 639585921125171208) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539285) (lf 945837291111530516) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9076689878363098628116) (lf 1204359)) (node (lf 32438613270539) (lf 8043483061248158040088) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028197556239) (lf 7822347331036307374138) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407143362735) (lf 8781388844198808289288) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 95118293082253) (lf 1116982327987077144) (lf 8781559996377811468324) (lf 95118293082253)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 1107974028415385612) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641107641) (lf 666609713483513868) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15944596496389) (lf 837765199141748782) (lf 135247849472042) (lf 15944596496389)) (node (lf 8389107771) (lf 954863187835650088) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 17247387686) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 9002956940865608237068) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 1135024764781297750) (lf 9224281872839343685702) (lf 85837127663781805736230924)) (node (lf 1468216364308684806) (lf 7600896323561772761134) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587343) (lf 14094180434) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 8781541969884674048014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3244411) (lf 137448886583316) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 6420223625954293252120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532717199) (lf 9371909873022863589454) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731607728) (lf 1071931485487185928) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 43433863536651) (lf 1116982328255512604) (lf 1098968476817391652) (lf 43433863536651)) (node (lf 101716973625493) (lf 8043591149838238384156) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803989) (lf 17248141326) (lf 14832803989) (lf 14832803989)) (node (lf 140204713140411) (lf 90169349013516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 810733705035423890) (lf 954862087988478004) (lf 1098993765584617514) (lf 810733705035423890)) (node (lf 16980091037) (lf 8043744278822639026216) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 141300800765994) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 666610813532012558) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 8855121781696298680336) (lf 9224471024023693590598) (lf 270367)) (node (lf 1646665) (lf 9371909855430677545006) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 17248993398) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 1071934784022609934) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 1107975676205776932) (lf 40134926016521)) (node (lf 61026049810471) (lf 8043555118842196099096) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 88519813185544) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 909801898767892488) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 130849266090022) (lf 9346855575561)) (node (lf 135252682408119) (lf 9371927859933582409756) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415303) (lf 891801246838079508) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792886373586534460) (lf 9395585036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3825410069) (lf 138550680248444) (lf 108858899480626) (lf 3825410069)) (node (lf 17114325167) (lf 963870387358842924) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 141301337702450) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 9076536752677232869390) (lf 3293463) (lf 3293463))) (node (node (lf 3557138469) (lf 7600770206279531741200) (lf 9224480033421971603530) (lf 3557138469)) (node (lf 1486230763086635018) (lf 9371873829932193398836) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 9002749779680795328532) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033271307) (lf 1116982327450206224) (lf 90167201644580) (lf 5033271307)) (node (lf 7583703087) (lf 900819991233363992) (lf 7583703087) (lf 7583703087)) (node (lf 8855378520966094717072) (lf 88520081621004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672183) (lf 9076897037348888281096) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6493974569610265067656) (lf 783720904101576748) (lf 16375513126) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 7896134291938117009438) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 11007172644) (lf 5973385289) (lf 5973385289)) (node (lf 140204578889919) (lf 7748524300655548481548) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14698127507) (lf 963882481382768716) (lf 15972810802) (lf 14698127507)) (node (lf 1515697) (lf 7822347323339725979692) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 108862456561734) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 78072573673486) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 7600896307069098344464) (lf 137455329034356) (lf 26940786663461)) (node (lf 12249124504285802504204) (lf 981902378725490774) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792233005) (lf 666607514997129224) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 1098959680723828756) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 9002920916466635718676) (lf 872488965)) (node (lf 1342097980676988938) (lf 6420178589958019465240) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 100949364644900102929432590) (lf 8043735281518988918842) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 74769609572360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94568470151309) (lf 774708756574732316) (lf 115459727441956) (lf 94568470151309)) (node (lf 168228769128466) (lf 7600815248872875294748) (lf 168228769128466) (lf 168228769128466)) (node (lf 14564368595) (lf 1157515273717448718) (lf 14564368595) (lf 14564368595)) (node (lf 1153058410315055288) (lf 81373255860236) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46730922074117) (lf 954858789453594670) (lf 13288128554) (lf 46730922074117)) (node (lf 4094009373) (lf 1144014372185554984) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 311329) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 130851279847436) (lf 3219847) (lf 3219847))) (node (node (lf 12684861581) (lf 1135039058432458864) (lf 9076743949046417866822) (lf 12684861581)) (node (lf 127007486189767) (lf 9297996778346138517550) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 1157559258746617938) (lf 778329) (lf 778329)) (node (lf 3227955) (lf 8781559984283183562766) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 9076870022348193775636) (lf 4765048839)) (node (lf 103915460010125) (lf 7379454317788934766616) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491791) (lf 9298276022413756923988) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846332147) (lf 74774038855688) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723245044522893318) (lf 783715955963707422) (lf 9076870031144286797860) (lf 81605370723245044522893318)) (node (lf 134702859460773) (lf 1144014371380248604) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1157555955648282638) (lf 1761367) (lf 1761367)) (node (lf 138004481663163) (lf 9076536751577721241612) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 2080579603) (lf 1116991674574110772) (lf 16375513130) (lf 2080579603)) (node (lf 8523341883) (lf 7527055302971760164908) (lf 8523341883) (lf 8523341883)) (node (lf 14698569931) (lf 1318954) (lf 14698569931) (lf 14698569931)) (node (lf 3244303) (lf 8781316789903305113614) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 6198808649475800924176) (lf 9076743951245441122378) (lf 1319071)) (node (lf 14027399367) (lf 9298276001523035996206) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 141303216980076) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227975) (lf 9224443971639603740686) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261111943) (lf 756694357259911184) (lf 909817289648717860) (lf 110512261111943)) (node (lf 61026049777679) (lf 7379481339386699038744) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 945844441561317384) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 9002956938666584981512) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82208726765350394861289480) (lf 100066833752104) (lf 13288128550) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 7600833264370896437278) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1157540562887917588) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 1107962482066276364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094446217) (lf 954865386523361338) (lf 1126008766681628722) (lf 101715094446217)) (node (lf 1056831) (lf 7379535393577343860780) (lf 1056831) (lf 1056831)) (node (lf 14832853197) (lf 17247862834) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 891790796242862094) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 6862963493724590800912) (lf 137453047332946) (lf 99517413531813)) (node (lf 129206509478091) (lf 1135009372893577274) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 5460875831733246869512) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 945837291111497748) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1155085) (lf 734173610880778264) (lf 1125990074983792676) (lf 1155085)) (node (lf 3288670225) (lf 963870386016665624) (lf 3288670225) (lf 3288670225)) (node (lf 12470404365078758055954) (lf 891801246301208588) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372063017957968363734) (lf 639588115719241740) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252833928) (lf 900814494413422636) (lf 134148204101670) (lf 7674638256168252833928)) (node (lf 1531963) (lf 8043555127638289121320) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 141298250907684) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388959) (lf 9002902897670079692812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14698373279) (lf 1135019267223158860) (lf 134148204101682) (lf 14698373279)) (node (lf 2105521) (lf 9371873825534146887724) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 1107994370789785670) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1125977980355821582) (lf 3309863) (lf 3309863))) (node (node (lf 10920724719606218145800) (lf 8043699229632225706000) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13758980237) (lf 1117024661198012528) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 8781316786604770230280) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490145) (lf 945837291111596052) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2483134469) (lf 3408249) (lf 8781596016378737475604) (lf 2483134469)) (node (lf 26941055131685) (lf 7822131139562495524888) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 9372062992111659581512) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 74774038757384) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453732493) (lf 837759151358033948) (lf 9076743930354720194596) (lf 918828892453732493)) (node (lf 31339638579237) (lf 7527046286976412385308) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 141296773971982) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827377979451) (lf 9076464693983683182604) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801122309) (lf 1116988376039227438) (lf 1107994367903711274) (lf 46732801122309)) (node (lf 12685107373) (lf 9150485872852442087464) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 130849265991713) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 1071933684510982156) (lf 3318163) (lf 3318163))) (node (node (lf 4228112399) (lf 5756068777307456864272) (lf 134153707094086) (lf 4228112399)) (node (lf 127008023109831) (lf 9298059828740921819182) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025)) (node (lf 3391797) (lf 8781596013080202592270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 108861181722759) (lf 3506557) (lf 90163309232164) (lf 108861181722759)) (node (lf 103365905588364) (lf 7895963151853741735960) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125297806) (lf 88520082333708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315731) (lf 7453376393276635529224) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124955783) (lf 900809546275553310) (lf 9224480012531250675748) (lf 113810124955783)) (node (lf 1098981675520925844) (lf 9297996768450533867548) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426781003847) (lf 738678859507204116) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034554964132026) (lf 9395552268) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838725139) (lf 109963377926216) (lf 134148204101674) (lf 5838725139)) (node (lf 12819325111) (lf 9371729710346070769708) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 141303216980010) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 738668407570071566) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 6862891436130552741904) (lf 134153975529546) (lf 1351843)) (node (lf 119310502125705) (lf 7527109350565335220276) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 1108019657409740916) (lf 1990891) (lf 1990891)) (node (lf 3424585) (lf 738671705568083988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261243017) (lf 100066498052112) (lf 1071946878649974820) (lf 110512261243017)) (node (lf 130854635831471) (lf 7895990173451506008088) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948559) (lf 1157555955245629448) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 134149546344456) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 79724190736521) (lf 927833893154439208) (lf 111057922768934) (lf 79724190736521)) (node (lf 8120639513) (lf 7600842271570151194654) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068102) (lf 1157555956050935828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827243729007) (lf 945832893065084940) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 828750302635262088) (lf 1135009371618508858) (lf 1071967769371164722) (lf 828750302635262088)) (node (lf 1564857) (lf 8855274919476792344620) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 909835987185123398) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 1071934784022036494) (lf 3391773) (lf 3391773))) (node (node (lf 98967590576290) (lf 819750799357100048) (lf 15972810860) (lf 98967590576290)) (node (lf 119860593524939) (lf 981894682144096328) (lf 119860593524939) (lf 119860593524939)) (node (lf 7584194637) (lf 639585917232857096) (lf 7584194637) (lf 7584194637)) (node (lf 3293523) (lf 1098959680723795988) (lf 3293523) (lf 3293523)))) (node (node (node (lf 15944059559941) (lf 810737553325326360) (lf 891802893421166628) (lf 15944059559941)) (node (lf 11879702697) (lf 1144014371111813144) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 10805673996) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957162926262) (lf 7748272099076415275020) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5570207763) (lf 963864889196724268) (lf 1126034055449444390) (lf 5570207763)) (node (lf 11585104751533025091626) (lf 7600842277067709333544) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885015) (lf 1098968477689872420) (lf 16711885015) (lf 16711885015)) (node (lf 9445881518900173848766) (lf 111060070252556) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 119859250970780) (lf 1135020366734786638) (lf 1126030756914511922) (lf 119859250970780)) (node (lf 14228750536) (lf 9150666019036560490540) (lf 14228750536) (lf 14228750536)) (node (lf 8523603999) (lf 945866981079924810) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 9529868302) (lf 3522857) (lf 3522857))) (node (node (lf 828759099802157192) (lf 9298275985030361579536) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 990906280989769868) (lf 1144052856032051324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740299874350) (lf 738665108229881864) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3244399) (lf 1098959680723894292) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p35605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c443194b6387aa2f7a248c0cd092248e4961801b002e006494d8b62a53b160c66092d317bd4a6e0208af899a70f9c10e801905ee0c7c94e929b25aa0dec1fb8cd2a5ab0fdc6684add8152029c56e52d397ba140c2db4491a472006400b801b00821242967c27f040d33062aa8557070912460668af9092132fe6608cbf06f54b2638785090d314b0e083812ea57328740528a5aa5630d1c5375275a4ea029c5394bdf88ba2f7c2db4a539432029452952398082291a683c3d507fd291e94c867f8a1612f628383828413010c02280d101a606d40508019002e06dc104867f05a60d7c0d5856b0b0e16342c88593097a05a45238a49148228fc51a8703066e1a8c51982e705c2291451886670612307e3728b35a5920d6a523c36f06be0284171825d258512f605081b706be06ac2c9858d0b0e166c2b5837306ce06d460f8a031492290451f87030a8e0d640c48a3d0eba1d7c39787250fd21fc42cc84bd09d6146c522869b0d3a2cd45234c1f814206dc1af81ab0b220b8c9618c0586de0d7c12e4c038f9e0052600c1bf03fd19fe33f83490412010c0228a330cfe2f6e1b08bda97bf0ee421d4bdd87aa0e121ccc39900292f6e0208206973f10ec22085d70c2919fe10481b7008601140508041035616445cf467b8cf616ec33f4b9f973e0b1c5194b9f840e09fc16392c2973b18ec33b4b9b858e1a025b2c2fd05352d8e04b92b91d152d8639687fa96af161c0c04b358ca61b5a57dc2c714dd2be61428206892304bc04b8d07037e3a2a104c1b7008e011406880d3036a028400c80170036010410482d306be0dbc17582ef05ca0bcc0d5859d0b0e16342c8859302c22be4248812916262c441ac8b0e892301142488af98e061c1c59a4491808a03440508019002e0974248474ba4721d2a558c72710412a460c487a98b321d7c41c87f0892306d42488a910626061c3af87250f520d6c58b833b15f52a4654b80a91521124657c80a9160d08260db815f253213942ce85a50b5e141c285850d0a0206ac083834306920d341a8820902d62f6c24887030e0e307a248cbdf0a824b3c5ee43598a824b3a104c209161508be9588186841304d4558836106ba0d640c3875f0ec21d8c39287270e521fc43f2878f0412075c15c8b570a9a124424a8b9b16c208bc10586db173a190c5cf4b6196c62d845b24b9b980630145b0c70709792d5e5b08c011736082c117435986ba0d6418683171802300c6028b570a9a131c0eb864105794b3e2b692cea5a30df404d52cf89ce11cc2cc8491259b1fc4965c8390fc51fde39587f70b3131a684284c1213d0fbe18c83ee8f9f0e6401f478d8e1a1c3c3888a29144e28942a583190c8613c42f2849504661f94411878c8f2331a404a838487df153c2f7823307de1e443fc87cea5931e9c963c84510854b16416874aa583191496052c394a602a453952c1855a0d6c3cf88390f51131e38384950fc61c943f8881f0b32131c34252bf8a121a5a95ec4690c654aee25982bca573004c0ef4d07825e077c7454c69850a0c940eb8c6b18d20dea682cd051a0e0dea3d0c18f055a1d8441187a0a56f18ec2e252b5864a0af2959c1bb02bd4ac63b2835b0e561eba662ccc3198a0dea957c5630db54ab60db81bb14254aae6938d2506f54aa66848d0b06f54a7e097929f02692b7656e8165142d4a9e85e85c721654a967f585c71fdd4946928874aa54720043c252a187ce0f4294fc50725314a766638cc906f54a6e001921d879e487410c41658376142c0b252998376059294bd2510ee14a563e387daa527494c23e5291902e1cda25ec4bd09761662947c5cd0b891c5e3da87170f8a0f3a946c6eb0b9a1a02945c5cf21491ba6381857b0dd14a2638186e8a50f20e43af52858e12189c1ad880d101e1eb2941c4a3091120be40b882e8fa321143e85281a43a482293fd27b042d49f6937927ba43e1e0293cc2b903bd49de2e6867ca4eb001400081e3028649ce3ba874d90021d3291bc63d246d496e92d838e8f771fb43dd527187a6487410d526f80e2093410d526d802a00e4103526b8b8e36b2934c65d0969499e3de821b0e471c8c3c452658f0e498e006871f8e3e1c72907d20f071d49863918778a4bf1de41c9925d8e461ef239ac82d0e6948c691881eaa4b71eec3f68776a4b30ebc1c0525788fa49561c992538f6a494641687d88f8f205c3e3482b87ee0e123a3c82b0e8d2f9e2fc85f517cd49062dd870f0e1a490423d848d0cb636b2927c6450c86493614c923f08f5492e3f687dea49320043ee5247806e07a2922c3bb0751490e23e9241853648fe3ef87ed0f3548f625b8676a47700bc12b81eaa47320b43ca52378e1e1c2c1b98365246b0b1c33c523383d248c63b887170f2a0a6a149c2930f2a48be41680330ee207a2916c1eb245747e43ca476f90561dba914c8010f31489e1e89225801a1f1c911c8170e31488606f8039018d487e8fc81e6a41301d41e84b3d8e221c349048b3ca43b1e1c90dc7ed0f95486601e8014a42f171c6a052158812484e1e992118726483e90087c4a41b1c3c38584d50ced482e06f80c6a4131c4438685e70bde2ed259ecb3d0bc62cea903c039002933e61138cf8a40b172467952038f0e086a900c82d0f6947fe40b8782a3fb07ac8fdc78123f320b43b851f788120e4a8fac03703d5) (ReplayFast.packedGroup 6 0xc140c1479188fa18c600687dd10021c6a263c5cd0c2512462e783ac86b30bf46ab43118e1a1c2c29c86b884131de492e83908343042c00a419f8a3211ea0c3c70b0b1e16da0afc15f061e0c2c551415f953a0c6455f40d395621eaa068c7a9031d011e2d0870b173d010e0238043008a034406981b5014200640208209030e06e40af82d306e60c443c88a13146e02940cf81a1014e28bc51d8631092228f43cf84e50b3a169427e8509147e29141ac8a3314820b845188647098e15245b18a388923117443c83730372158428185b70922163c2c48a41149228fc51982e705c229145188667152228d43e7816c8f230c440da80a105c6287c510819f0342029c53782f105c60ba41b982d31452289c528879114ed289e0dc8a7514e629a453d84f10c8e131c383853f0a92289c538858316c528a61718503145229445358a7694a30b8c5394a298a06158417882e305d20dcc1b781b914e629a453d845d092216dc53c858f14fe199c5488bdf14d928861718a1882db05b400a4a1f85c60c44529479189fa29aa188c1b505de0b9418881a1014e2c2c17982e505de0bac1b982d30372142c0b08129161a11742488a1f0f222c245988b2d165e1c1c27886470a82288250fcb1316062c3c58a854109e2191c263431185ca0bbc568415f8412011c02180450082057c1888a13014a28bc1178a328f3f28f422e84910f2229041ac8a3e8f2311740dc85890f3d0c460b28ad3014a2bf41178b0a82bf061c1048047008601040af831114ad1e3622d83808623010400d80170032034c0688043008e08240c3815f06221e3450f84fd0a12140c96780a5036a028456e887d14be298c52e870706b21e445304a1fa59e287a513ca7506b229e250fc1a1014a06d40668add14d6297c5148a5d09ce287c380870d0e1e299453186430a9628862cc92cd0929287e22e849114c20d64382870714ca298c32a86988f1b4b3c3c648358b321b9496387ee8f1b21dc0da80cd01422b743c684fd0a12140c5108a27143e1c1c1ac8a230f2305bc601478d88ba29ac5108835144e1c1c5148a1f06b2288c24883650f1a1e4450a4a29864e06e42b0812d03360aec0eb92d0906b117438786990cae124432a8a1f144628a43828358892306e4248479f870a15942db43118082006c00c80d301a2010c0238209030e057c54992cf062112462ad8490855b1e7c1564311814a06e40da80a115ba294418884e50b3a16942d784fd0a12140c52f8a6314ba1c1c16c864706b2131c530854916c62962188c45d014a06840cf81b5106a298c38382d914d6297c5298a5506221c34532831525810c460dc83110b6d29562ad856114c20d6452e431189d60b6438385830b1e2984533866715222954540828514960c44582c35b0f561c9c410868695230b643838a9094d711741ca83c4906b02940d0819f037206d4050870f0d3229ac34b864114be199465f8a5314c219bc533870306b22974329883514c92a4e02080430412061c0af8a9295f72cd43744835862a151434e86e50d96210c4228834952721dc103828503be0812548c3090d46307a540c1b906420cfc1bd4a6b88ba06e42c485b71487158450dc5650709282e25981070265057e0dc815f02ca1cbe0948382845f0d1c16341878412011c021804501a206d400c8017030e0b4c521872f146e2b4c54982eb05e6067c582822f163d1cbe16982e905de0bc45358a1b14161cbc5404a43830e0dbc1af82090086011406880a10032005c0208a9115f6284c052825d145d18c622e837306de1c0c3848a49148618443184afb86e60dc416981b50142142c17582e505e60584568819f014e2bec0838cbf02f92bee5838b29045e2a5a548c18706de0d7c104804301420b8c177825d14a51cbe0cf822f86261c1c11742938152029c50b41878412011c021804501a606d400c801700820a4c0c38a3715a62a4c94c81a109ca141c2868b1d163e15343838a90830f0a4c1048043008a06d406680a10032005c00d804102ca284c43c80a5033e06840538a2f14762bec0c38c651d16318c0ee81db197e0c9413e817f06820dea0c3c04102ca28ec22e8879030e28c491c8097064a09f404c8cd325a605fc0bd855707aa042c13182bf0a7a183c30586098c6e17120c3ca030032005c18981870eba1cbc421860924730d1c5194609812e09f404c8a3b19a605fc0bd85830aae0f54085843f146614f4304861105961a6c5218a490cca1c243724afb82ca2bea645c27d047d2bee083887918050a4e1048047008648e41498a579436029452b92b115f52f7e1a0825c97b71ed41c844918b0616da149cbdb0082010c023820924720a4c56e82450922006c5ef8017003203346458097008a0b1c93a8e8ca537140c25a4add95ba4ae2645c28519150a4e5ef8491053a082402280cd0142006400b801b000a4a6c1ba8377050a025c65f8e8d02fe0bdc1498e90a4fb093493e529b9916025c6328c6306f60c740bf8cbf88ba4a72646c5030709322e0eb8325197d2f7e24892390412011c02180cd0082041c0988bdf253605ec13f8017063a12cc645837b190a171c6464c8b9906171c64552bd8e224af294dcadd2572041c94d8130a5a716842d1837aa5371174281810702fa15542c1929b06ea0ddc2db529b88ba140c600839907892f7e1be80988c67)) (q (ReplayFast.packedGroup 6 0x1fb43d287cb1066482435385e91b491d6e6c187110e161864200875b0b9a0db41b28db117be2ef4182837306ca2f56164870d04662f5434e8bd6977b01d42e785cd05fa343c6a48d5d006e2f841e987c50f9620b43f687b50f0e0e4c5de84bf1a9d2f8635186a1157d2f7e03a85a90b42144429e83d30f961fb43c38bbd8b7a042c12180751676086410e85bd1b4a089c0ed8cf296770bf46aa4ae180ea48724f2c5f313ca029c5704b39967617cc59c49f3991208ac6db49e1a50208623fdc5f90e491fa64f089f3016627323adc5b30b421d6c2e7843a8e6f02dc00692230e6d1d6e388870b06ee0d9412e86188ea71c0c3a9875b108a1ecc42187e90ff61b9c28e84030b312e7e14380f296c717f41e7921b10052cc62c584d8965f47ec10a4b2d88da0a3c07a4b29865e1b6258fc4630aae16da313c7090c4d2c7623580f2962f09bc3124b158cb2157c36b419b8372066a589c31b0d992c3e1728b02961b166c2cf83fe961713f42c4845d0b6d0de61b585ab06f21ac436c4b0983620c5c041818e960f0a9c1558ff2960714040b14afd807203940fd806495bb369c1278d1a95a7092c9424209841207a2551c5d115452afe385870d06e60d941638bfe956f0b740fc4aa38c7a48323e1c3f701311d163a287b30f852a4e40887438ff21d0a53fc27b08b2036253dcd6d0982364253ac4db14df27ac33d4a6d844e33ca522c553148a298c3674a6b87760e02533c635147a123432d4a65837e202a395c55306361caa531c83f0ecb1fe43b24a5f8c6a17123b6c3bb00cd1cb6396876c94bb0eec03249c594ba271404589dc94bb02140438aa494b300ec00a466386e60d9433147278e4e1f9424a4a578636154c3658a370d09062e0d8810d031529560d8818a94631c3c3868a308eaf208c3ab40d381a60d6a023c7110e1616cc023861894a706440984a5184aa348a413c1b10ae61ea63d4818c8eb30b7c3428155104e1fe43ac4a499ada360c2048da6948b0c6c0c74a3b8c8a28ea392c37306ca1c923a0c10702611ca639487408e571b3c41f872b0eca062a3b3c8450ecd29062468384947f20b440a4a3d820a1c3c386870b0c6a19dc32e84b7053a28d623c923f052d289e1bb836d047527ae1b98365058d20863ba880da4520a5a405c10700291f8e28c8a1283bb06fc0ee47c1825a196a3dfc30502f51e8625983848f170dcc1b282ca8efb0dcc1b692bb05751d7e0d887a08e4b0b1c1194663859208ca314c7291019115641282c5901e1f02156c7bf1046202a121c37706e649b2119c7110e1e1c34385870117fe2fe45fe866317c2115427a824316aa09d42f2862910161c9c3df83b5046601dc38582ad14fe198c5f085b306f20ddc020804d01ee27aa119c70b0e222fe43318be108aa1c3c5fe870d17fe090c5aa85e50e0209d431488090e4a1e2c3af877d1b7219145de8319055a29fc0d98a4106e60db411981c1058a04b44108ab684871c2c3888bf90e1a2ffc51f870b055a29fc0d9871117f21f8c1218077012a024c55b89eb04f628f439e87250ebe2082121c7e30e161c3c5fe870d17fe289c3228bbd055a29fc16f871117f2198c5f084f508aa0ddc1b682430382075c1da8b170f8609e40fc877f8e5a1dfa513c70b0e1e2ff41568a7f05be1df43888bf90cc62f8427a84550e1a2ffc3808db90d12178c4128be50e521f041da87e38e160ab453f866317c201040268a3513d50ab6520870b0e1e2ff43318be109ea1c345ff870106ee0db43f18a49144e04340958129177a2adc18a82d90d12291440f82430e4a07041564a4994821c2c3878bfd0e1a2ffc3228bbd0256289a3f1c70b0e222fe438687e317fd291603b870b0e222fe43878bfd0cc62f8427a870d17fe1c0451c8a450bc627ac0498be48efb1c2c3888bf90e1a2ffc3878bfd0cc62f846d285e317ca17945aa8641148213d42d7837906e612cc3be8077012602544f58ab7148a0b7c524477d8e161c445fc8cdd0e1a2ffc6d285e516aa16bc2d4837906ee0dcc1b6824303362adc3be8a4982c629fa3bec1c10e161c445fc870f17fa198c5f084f50e020b7c0888689177a20940eb8729162e1df413c805103f1290633183828fc72d542f28da48cc71c2c3888bf90e1a2ffc51f837d0e161c445fc870f17fa290458b82dd0cc601043868bff0e0216bc1bc837317da190c278854b0d12207c39287e31b4a17945aa8a3513d6012c53f8167021a1252522c70d0e162ffc18d8553036a1c3c5fe87010d12291440f4a418cc601041bb8373040d2086386870b17fe154c18d818c8cc720845208662948b1c943af818c90431c2c3878bfd0b5e0dcc16f8a49253229fa331cc5d0e161c3c5fe8bed09e21c345ff86430e021a2441287290efa2084393873f0e222fe46d285e317ca17945aa837706da291451e8243038236b40fc866303ae2c5a51ec077012627ac0da8a3c94930b7416f8b1700be29fa522c27904f62c5c02e89ea94831c2c3888bf90e1a2ffc1be8a3f97ca178c6d24a3d88b2037251dc3150d9d28e618d85530d121b3c51bc81f106f20e441b4a358b660de41bb809301ed28c631c84a10cb528a66e18d4105fa356a30dcd3b190a089467b46198c3616e430c4a278b5e0de41b98162862318fc1884a2180e60f3a50fcd3b1b6e093c68e4a1385fa1f3e08292428f3f) (q (ReplayFast.packedGroup 6 0x744006803700520e0c8cd83bb1cb5072608284c30baa36846d1824b048e01d417b82f90fba144401985cb23c218dc36186dd0cd6206c40c88150fda2004416871d0eea1e540e481e88fbb041423e87d90fba1f7c41688010fda20543e4879b0cd619a41e982970af61b9c16c8b348f670d6c3d987b08f970a6c10d8779a5461e623a9c5cf086a00f41d6459781be026a0f0c5c9214a425c08285c7214e18dc0f085970bda08ac75787530fda1ddc3cd878304160a6a3a9c1e1020a175403a871d0e9e1f2c3ef8d4f079e14443a9821b05ee1b0c36e87830ef21e9440e84c30cd51e0e0f591f503ca008c017802920fa07b47a38e0b01be29723a9c5130a2e041467680750416092c14d8795098620b46858771102a00cc0a386690cd607a400682df09f2045c024875302a9078608287810f0e1e0c41687ed102e1dc438e87df0f2e0a6c14b82f705f20bec0f081eb23ea008c017802920fa3d1c7058d5b8b9e10d49224597a14e18dc0828ced214a33c403a8219042e0bdc17c82fb048e130c6ad87ed0f36206c14b86690cd60b641ad87a70f6221143d9884310521b9c2cb86889ab704142ea871d0fbe11f428886c30dba19ac40c8815100220b43ba879503c20a5a6a7c7df0f964824520c47b0f570f9c52041e180ea091c0f0877b806607a20f0c29d19da33c40f082d5001a0d6c3d588230ef607e400b80191d5e3f240c88107026a06042468d498a2211ea0e4c29703c207240064d2f87a6347694a847c88873db41278f5a887b095c12a90c084cf110c2cf843c84c309841b08266841300dc1044d0b820a11e267cc63f0b893226018921297db13246d7471b8e36003253ac233246e29d25f4c6c71b592f7e36f8dae975b033c05a4baba4021e525cac40117a91ce63f687388e3313241c9466399f234fa2e9c77907a61e943e6439f8e320032132c3f707c108ce68d823301420d941bb85d304ca17346d7839f0b7208cc050836506ee174c13285cf0b9a183c122870f06e60b246b68663172a102c5d78d82972b2eb45ea4b8b946236b22e9cb8b0ba617446d745d39a36174c2dc839f04660284386870b0b6616840858b9508822ebc6448bab175208cc644839f0b720c446d38db11b061a7403983d3177b1f1441687712475174e68d8bbd1a16174a5dec39f02162e5611980a10e221c2c2d985af0b42173430c8b9508752e2e1cf85b917161e2c1888bbc8f1719943c54bbd8b9e369c5f68db0975f14dc1f24bad8cce2fa25c5c66504660284388870b0b6616842e98619171610ea5cac4e1172a0e7a5c5c665177a0e7a5c4c801103120c64008830873f08cc0508b8906ca0ddc2e78265073e12dc2e8837317162f7c68d439f971217442d785a109ba0e7c11980a117120d941bb85cf04ca1c443858b8b0ff62eb42f98bae97172e242e78da6873f08cc0508b8906ca0ddc2e782650ba216bc2d0839f09ba2e2c6d3439f846602841b283770b9e09942e88373073e346c6d38bdf9b5e095c5ef4b8994ea2e22685c2330b9a342a687cd1d1a852e2611980a106ee0d9412e8373059216bc2d084d91a1e2e22669c53b0d7132266698c891ae5348e388870d174a17945d44a5194a2342e12682571a7d29465288d0a9a3b34cc25f8d2a9a1f34e41268d1a99ef48043c04cd3881e104c6b04c8988163622642c5a90b42042c29e4c3d828e045414b4c1b8e221c343928c3d0d3e306a632c3e7070130ce9358da4986300dc92d91f48fff205c3ff4c2fa44a0f4a616c6df0e49300e2e38d9694eb1c3c38585af0b4229d25ffc1eb0e3f003438f877697ab00dc5ea45ff8dbe205c3ff85fe974f2e9c6168d78974f13245ff4ba398662e9c2fa8c3097171c443858b8b174508ce69c8c030ba21c2c2dd85b90e1a08cc35c870f0b5e168429c8a7497e31c445f84c2d89863592608c4c1006a2f5a601c70b0b7616e438682330d721aec6578c11180600f41bb836504be0dcc164817701960e7c56e8b89971236ba60fc4c30f9d305620082450c3130462e78c038e1616ec2dc870d0d72144435d82f70a7235546b68daf0eb63642119c2331a712ffe2608d9a97a71fb43ef847c8cf71c3c38585af0b42136c33d4b958b7614dc245423384662f4c1b68365060a0ddc12f8db10e1e1c343858d5515ba0bf45cc8b97172a1a745c885371b2204149279240977b14dc5de4bfd898211f25f3c7fb0e221c2c60885f518292f5e1c987b5801a1ed4416871497a717342e78bd304662f5c6574bdb905a2f6a5ebc5b9085e0f9428885cf0b9a14dc6d88daf1ada35546c882fd0eb712fc3e742338eb635145fe823293d70df432d42339a7e34bc2d985a106ee0d9412f8bd70ba234ac21c84090e2227ac1198be7170d2f5e69f8bd71a852f4e1b2837306da2f4a5fec5cd06ca0dcc1b685cf17a7351418282c9046634ac6a1870d0b5e168427084c917a61a7c5f94bdf859e2e223adc75b17be2b741bb83650eb6097c2e8836d060a36c42d985a1087229246aa82fd171d2fe636f85fe97131c3c5c44bed8dbe08ca5c5cc2f0bea30b25c4cb8b0466199c5c44bdf8eb636c46d78da717af1b7c33147fd905a1ff25ead25f03d51d6e6c185cd1b621d6c59d837306da0d941828bd4977b16ec2d785a10216138424547899b8228c46cd475b8eb609146d880750a222cec10d87870f12) (ReplayFast.packedGroup 6 0x4b8631f83b9076e429c67784a10a42122284ec5c721394b7e00490969fe703ec7f943b5876a0b142cc45218a4214ac2db52b189420e1294ac63f091547f607080969b470acc32f4cf1804e006438d4b6388be18ba341c7c50f9228fc91492490d0619a23ffc3d3252a11ea2fdc5d50c1106660be81b9033216da289c7390f0d10363188478839301d4206411780660522004c1c90dc217246d1824f0012144c2fd81170f071e0c3c04117849e01d410b821b04560bdc2f08b6308123aa43ff83d10a2228ec08180331f8607ac3bb874f2496045a3ffc7c50f0747e435fc03303d517ee12786be8a27002425f907c881b0f3c5b187cd0bc2088639182168013093c26182210f0e47f49258009005211e47058403891a08a61dd8382844333c467684c3049e1afc03a8217044208ac11485e11d5e2d8c2068403020600cc3c187770ee61dd43a7921b24961ffc5c4814707a211e42fd866909e6144c3d8c2df0f611ff61db83a88d7f01d41f385ed0bbe085c3c087870ffa492c95885fc8d7b1afc2df86bca5bb095410b46e18b92411a2fdc2530dc217ea293c2330b760edc1dc8397018e032c0de81a7034a16dc37f85270d854b6e204838aa5b31dac1ad52d7820a4b3c10487b9245249245c482971a1611f4335866905aa145c37384f110931a245588848a5ab093401781eaa5a347f410b52cf806e0e426dcc7d50b311a0e3418db8a59b171c82652c187060e0427d855d0b6d4afe27f8694839317c40e48a90a5770ebc2468382839317c41e384710d36072295cc24d042d4ac61e492af870a123423a52a387ce0e1494ec48d08f203e400a528183da076a93ac5ed24114846018840b24220f3a936c381070a0ebc246839124a6342a935c14d0032009c92ec1470e9a1c6a92dd2630f360a5a927c105091a12cc68590290fc2491600c8720a43b0c0490e52438c6e175436186c10de61b4c1bd52418b8e45c2248c665020a356c238880b092240ac2008435079e3ea43e287c9005a4b149149249028e48e614b81191a1548de21a8490a447119c07a521d86060dea909c50d026512462ea8491075213f495e84dd241b1bc4309481f903e20dc36550c187fa0e127f9c01924c5370e067808c822f11e49318117028d36e60828d0b052e123414e865e9b4717248524da1851a18ca67eccfd0b6d365e19686da9b1313ec1c14d79820a123c1548a349ae710041d44d658c6e1b443604d61804a033c00b839f0e6602326adc5d50b9e29125b0c31f047d2a46865810521d620b4823807516c22a443ed87e123fe1e745edc21905322c4e10e829d03bd2a4654890d721da04145898d0b091a0e0c1d7803505362eac1c84b61905a411c8758a9121ae01d4876810516262d843ec87e124924804962879d0b8e43bc5ed84b31fb200d40a38297022a1c6a6a7c3cf19170ebc6324bdb87060ebc5cfc03507212d8617b882d208e43ac54890d700ea43b40828b130baa346468d83c71a1611f424685110b8e43bc1c183850c6e0ebc23186c10d861b4437883ff0b6e28ec1e18fd91c3a00ac00c8b1797b61c52548d0ed0baa2a42589c5d5097e435c548c5cf148a295e2e390ee948b06fc3044a3b820e06440c04a398002047c08b874b852e1d2c0a349e5877600ec031483987da0f3a416c5c921d5209e335847d0dba144436140d183620342411c3371521205e2fc89e4901f1c1452b4801836229123afc3130ebd1fe63828a388eb31c1c3ac47f58a8e209a38cc0350e311cae0d8872a85270a4c95c47f38e122c5a3f8c70516251fb63838a3a8f4b0b8c16346898e0e1a22343c7070d0d06360d8818c831306c40c4418f8362063a372c7030dc91b9e38186e68dc71c0c37140d7836a035a342c7070d091b2638286c881bb06d406e40d9836a0362311c7090c4505560d981548d971c1436546cf8e0a1b3a366c7050d99189638486248ed71fe43b547218f4a1c823cec7a50f391d463d287508e9f1fb43a747d5901e1f523c7c80f0f1d1f9641187e48fd720e43f547a390721e8a3a4c8010e911cce40b87328e6320b439845998fea16623f7c7f30b311ebe3f885988f5b1fbc2cc435b8f5e0d6a389c7ad06b50036389800c8e431c8400647158e2a0032596c71104661c2c30941a3835e068a06dc1b501b52c563868b1496531c3c95f4b1d8e1a2ca2587c1bd173d2c0e0de8b1c94ff06ec5814845863e322a421c1b514fd011e1198046903b1c3495740f7837a03da078c1bd01e103be0de80ee81eb06f407a40f3837a03ca0d5c1b7035518be388862e8c5b1c4431641678376059a0b0c1bb02c1058e0dd81628db71c3436d46998e1e1a6237fc70b0dfd1a5e38786968d2b1c3c34a46938e1e1a4a348c70f0d21076e0df81da83b306fc0ec41df837e077a37ec70b0df91bee38586fa8db31c3436c46d78e1a1b5a36ac70d0da920660de8b2c902b06ec58747df85361de410c47b186b616645b087b0839307243cc908a8f4f17248da47998b9246ea0e4c1c90ee345b42e4906c8e3b1b7403a85110a2e1b0c37382f710860864422822903c31e9c1ad41c983c2428c8e88075020a07248ef8799105a1dc40f5871d005e3e923ccc7810f2a085c0e782968e3b07ac8fa80230052466c6ad8e5a8393477c08280750986072414d879b0f321fb4400871d0fbe1e146858219091a)))) (q (q (ReplayFast.packedGroup 6 0x11e4413848d147216e49769263006a435a0f2c24f03c94bbe1428a6500ea199468d8d191fb2130c9358e1d03fa4bbc11b80df06f6069406180c5048a10040e4530180ea077414e84c30ef20a5c3ca879b147e492c33584790bf212341c283e724360f3a97fc24f0ef1353e00481bf0029110e0828f5b0886353a97ec40f04aa0722977c63703ae08fc36986610cba129c34b52e5820a0a5a971d24b0f763fe42618479091a0e0c1d792db229a0eec7f98e34a5c3406c00c8e52a5bf499410c4ff3804e3fca96bcbd5253b12dc940c53902164a52922c1bf0b893c66080829a9b5708749404491892200240df81a08a2f14e436144918922145c8e94a918b9e0ea228bcdab0922145c00481bf00ea3c640f68c971ab6464401b81e70ee61dd48ff9229042e08740ef9279053a406c54891629e3300246d584910a2e01d40ed821d042e1e0464b91f91ab647d48c84dab8922438a5c4cf09046e077c14e82b520362a4607e82968923145c2488009152201d45c481ed03ca45ba5c4cb8922dd36a628892088923145c2488a91006e12fc00481bf1b5607b40f387770f7636a26d5c491097e00245488517037e01d40ed821d042e1e043c392011b53492c92783af253a0e0a6b5d265042d353e0f28cad83da1de2248ca910a2e12442e78ca90b9e002403a8cad03da45340f2c10503ca1dcc3ba91ff2452085c5898296995b01d40ee82b9200e453407f87788923002454885d50a2e06fc30484911953171c8cf4be388ca18ca248c009037e17543048be300ea07b465691ff042e08740ef82e9092209fc654820707ce29aa656c77303c932a603a91ff0f8e085c1e7821d0802077c1d482e9187b0eec1034be380ea171c8b88b89820a1de2355c5c71e31124600481bf0baa182403a86ab0b8e45c40828779101640ac261926b092207ec72f46ab801206fc2ea85c507ce0e047a686150d56177c2f48bb48ef307740ed829d043a0a5c3bc82169093132493547dd8a0e058a38ec29d03b91b765c487748cd306740a4452780624bba28bc5270a2e474c0048245037e01d41e386650baa325c8c8860922c6438c12680371f36299400a82cd203603e4264926b1ca619a46a780cb018e482c0d3817302ea039c78484e31aca0fb41ff8be28cd31f143e487cd258a48a461e87208a2f145c1228a9104960934548800900ea0f1c34d85c723ce46747d38637097e00dc8b78a6525ae49b43419029075e0f9c9358383079e39742ae84012416031c07383fe822f040c08b45179522091c126824b048a171c4248009152206fc03a8a65002a130c07c85170f76492c23c848d07060ebc9279007229a00cc51c92628a2f2a4400481bf002a171c07c8ca9098617543bb879b103619a433580370a2e1b746a78619018e0a3c23686328a2f171c00480750d3629149208da91b56145a334c81b0f361e1c3bb84c30b8e01d434d919f1ace35ac8a680330c6e0a6c17c81e90cd619a43ee82dd0e3932a626187c50f9248049248479091a0e0c1d7924f233e453431b868290933e2c7d484bf10921eec92592cf075e0e0c24684b308f203fc79a4849801206fc34d881b0f361ddc25f8cad195201d400a80f91efe145e96b829b10920be428b87dc9a9f01d4200924519ee353a08bc4c3022d493e25f92cea48b16ec2ea8075080218341e783d307ce14441c286c30d720bdc191855f04321b6c10e865903bd475607f8d7380524912293c5271ae6474a59acb350dcd35ce0048d5b192f171c8ea45279522325c12682450b9e16ec00481bf00ea19946b98fa70a4e299400a838301f212342e391e7205245bc26180330d06342c92783cf0fc2397420087212416007478b4d738b9e19941f38a6b0702149c6f483111ae5149e1cb85cf0b72149c00a817301954a8e246847aa46f171c7d44f4da57a0a3414481da9ae7202c79b4c97849a09140048075192e3d342e391e70c6e299481484c322de49ac3418e5d079e0eec6b94f4d837e01d41f38a6b1cba00544058f4d01f240a49248cf09e9b06fc26192a2992f002433285d51ab6171c7d48435246e201630b828f018d17f615881dc8bdb119c5874311898649aa004c009062217242f688050b8e3d140e48409081e41f431f800f007a17f464b8f4d0eee4b84250921b25c53d161279046900b20140e48409081e41ec01e8f44900b093c82245fd804607ac01e8f3a844308843e645eda5be17240858cef19e64b942958014839301d40e485df0bda17f410b872310094bee914871aa5f3107c3fe526b81f649aa97bc6c30d724bd619186daa5e70ca436d52f185ce1a52902d20501314bbe2058d4ea5db0eec1d48401079e0f9c1bf52e784321b863bc82988623172418886e125ce4b7a295c63f002614aa973c63f20fa4b9497392e90a224824975c3e707094ba60858488a5cf18fc3e292010a724b9a424c03723ea07a4125866b0cd213d437382dd10914b9e24184b707060ebc967452b87060e14244848709fa14aa972c5c70942429a96fc5c925bd0b464a382cd85a20d7c1664d4f9a9e0e3a971c48906fe14441f39208a40b0cac11d452b8a562c7a188c5c90622003c00892df0c7e171c94585c50baa481485a92e119fb12841c14311a5be171c94590a50baa0c4431f85d50b8a004c97083a907560e041c1841f0862132c2ae84a119f9) (ReplayFast.packedGroup 6 0xffc5d48d1b2632041c1bb836d047e11d41b9880f0c36076c5358206901f16bc1b981630e1a16a42d0836d153e2dac56a8a4d05be13e409d8b6909ba199440786410c86191425a82bf16892ea60ba8ba8a633042c29c817ca47b360c6d280471b361244699416d97da011c386870b247a1af40b6870d0e1617042e186b8a47b011c91e816f82de005291ec70d0e1617042e18d5582e21aea635c0a7014a0882513c475008e1c3400a8a27037e31ac4834d1b808e2fb40b980150e1a1c2c679c5c10b861ae40bb86ba982b037c0314bed88ea36c25d4c0470e1a005451381bf120e027430d41759b4a011c388837306ca005451382c711e617944a541738e1a1c2c0ba81730d79289e0238015037e289a5d2c18d10862e2e3948762967f0b7c27c880e967b189c59cc62910492b765d9872488eb11d469c4a6784661c3c3868a6695a300cc91844759b0601d434d8a51008e08cc5688401075a12dc59f8b3907ce0e142469319167a364459d84750fb647fc4178adc967b011c528823307520eec1d684b71b06128c98d4b399b4a1a6c2d485a1167a2ce429e4b3d9b062cfc03a83d10f9a1c8c3e4883116792cfe6d28d830a322ce46c84ad19b0601d434d80470e1a0db41b28ad107a61c9428c8be10d3a36440d0830512bd2b466c180750d3616a42d087c90f9a20c43918ad10a7a364428c8b3d96762b766d2869b06da0d9435382190bca0c1460d4ad196723692528c2330e221c3c3858d1b1a7235b46d2803715a2091456e86150c3216fc2008a510f8a48041c984b70cee2e9c59cc5c7171529463888ad1048a1c2c69c8add0c3210046c1807514a236c467981bf07a628cc28c810b1b212b4668d8d6d14ea2b42588c38f19163582568cd831a7201d45288db11676086a53ac78123f247d2536c26f0bea11643138a9301b529466798d39037e011c00a8d831b4a011c0858a75092236ba519c0470029090e5688b11027628ca023cd39008e00f41218d1b049a32ba121cd8300ea090c10e8217008e00ec1b6837704760dcc10381dd053a1e149148d5502020a5a023c2431b06011c1228d6d00ea087410b878123f247d468d4a4989460e12023c0470486087411987110e16292452886150c3216fc05f8a6d0f6e35b401182330e1e1c2c38c8393247a36ba536c243043a360c03a800f23fe1f1c10c8c1505ee14440c14a519492360c6d285b30b4210e456e87110e1a2ce45d44a498e221c2c20086191491011e121821d1b0601d41bb836504ba011c52882170f021e1c900921b14d92ce611085e3174929b66c18d6d0a4e32ba121cb3914da0ddc1b981db2642090c25b8a6f17da35b2121c24314da2ce2528cb3f14a1090e1bb837303b64c84121837706ca09746c18075008e32bc6d28d6d15ba2cf4908424396720044536824303b52ce60088cf303b6090c67981db06ee0dcc9908b3899e733cc2e48da496730ddc1b28b3904ba011a59ccb391b4d29be387870b14dd48d6119870f0e1616bc2d0837306ca042c91a84dc967316cc2d0837706ca10fc1318b388e8b1d141d9532da49211ea536ca6d1b494cae03880b4a65306440838134a64f067412280ca97d32fa455f4dbb807206825f3c53707c5144e28980b6971f2f9c5c74d458bce17946064d238b660ddc1b282630b4210fc6dd8d451a454c961d78cb69b770f9c6a282211a71351612a8d38996f102c018920f144129465288cb69a0b0ffc1c04ce984661c4438585d50c2608cc388870b06ee0d9421a85d504ba1852635c37706e60db41b28dbb1a0a089c6a2461b8c364c94674822b18d54c96113822d18e14c8e0cd817aa64300ec10347a983620c5c04587a8982b1c443858075042e30541e94a5d8076297298ad31502fd4c7e2d785a10c7618fc26e531d8e521da298dcd3918ba337403a926aa4e301d493853198b52168498bc47f0a79349e387870d0c6a196c24682331a6628f4693524d820a4932110c07504411c760f6871c844308841e7531586da0d94182531384661c44385837706ca097c12e842f0c254c466c887cf1aa94c3e11987110e16109c309530d84ae00bc0f3530b80760eaa984c8e711da17d44695307924617cc48e4ba38e1a306c2fa8ba31721370e01e81a0976320dc3d74ba38bea2ec23fdc7fb0e221c3c3858ba29ac301d41e74bb18d3e2ec25c9c3d50a792e3e5c787110e162e4c5cc4c9b80d6370a5efc06b1ac12ee66cd86df1b3d2e4e2f98b9297672f7c6d84b75a58e4a2259fc255049e326a59cc7110e162ce23fdc7fb0e221c3c3858bb30be62ee259ccb7516722cfa5bac7fb0e221c2c5ba85f516ed4c160368216a60701b417e87de8487003c12153018c221bfa97fc32b047d4bbe141862ea5db017c1778166a5d3129c971c3b907054b8631f853925d11ed63da838ea4170b941644d4f819603145c4c28101ed28fe0148e40904f10241e741c988120722248cd4f01f200242488a650886438c80d91631b22363c97e8f9b00ea093c97f80330d0607243bb87750802498c914801d25c23c245c481fb03fa037c905837b069a0312221c0091a9e299407c849100ea110c971877721961a0e12786be8887353c07c800914ca124497e85c700ea110c98081ed03ca346c68c90ef1fb24bbc31b84c303be49ac341829d05d2387414b81fb0f2a1e6c90e8a3f2496)) (q (ReplayFast.packedGroup 6 0xdce0238b1e86db011c5854365808e32fa1acc04715010b0e02385b68583011c1bd423385860d9c1604175897e0e2a023c175008e18dc6194047808e05d42ec870d0e16334a0bac04706ee0dcc1b683651b6205d42df83d7261e2cb4200842f04662f842d08d2b193e00c41ac8d430c7a4aac699810524ae16840ba83591a8618f469985bf008e0f5c98784c11a550d6602383d702ea16fc596842f0b42327c9878d2b006236c41198be1080219941ac8d331a1e495c08283ea86b305d42d083590c72485a2d0c233167636c21accdb104660d6469d4233808e05d42df83d7261e34e46b6804702ea16fc1eb8b2d085e32bc6d281750b7e1c44385823307ae18541228b2d0802011c98780710062086c3c092010726171c6d6863514622e9a23ac031071d0fae1bb837306da0d9495543d787ae1c921f4c51108020f921ebcda506da0d941828db107d20f5c34f80470e220ddc1b685eb0bd22d7c60583f7047d0fa62ee83d782ea0fa41eb86350b8e28a21ebcda706da0d940ba83e9060a0f5c23880470e221c341bb8c1d0bea17cc5cb8c1304c610a433d867314f630621ebc3eb02ea0f5c31e83e99766369a1ebc3eb02ea364c1f483d687d705d46d88da51b2218e45f443e98c6a300a1ebcbb91b2905d602382330e221c2c0ba85d7262618521aacdab042905d61aa81751b6e34ec6d8837706da0d946ab830505fa097c5c7435582ea36c469d836d06ca355c18282fd1b6e011c119870d0e160ddc1b2825f143e2e644878b970d3a17141ed8ba282eb05d46d882330e1a1c2c1bb836d06ca0c141aa83d70b8a06fc11d88f512121a7c48343d782ea011c2eb8da686ab011c388870d06aa175c6ac8d3f05fa27cc1eb8c1d07ee35121ebc0470e2217942f7872518161a741ec8c1a86ab011c11987110e1617140df93130c2a198a0bacdb104661c44386837706da0d940ba8be106aa17140df823b060a23d44ad85e512bd0d566d8817506aa1a743924355957e36c40ba8be1008e1c44386836d06ca0c1460e85f318260f5c2ef8c0c82eb171c6d882330e1e1c3438581750cee0d5432d865d091a0a7469c8c2d1aba0bf4926878882eb05d456e43559b6230b46e041759b5a12dc6d881751546349c59d931082eb16bc2d08a3109b505ce0f681dc82db08ac982415391d6239c2f288d0808f369423a80471b0608cc387870d0e0216bc2d485a106e605b40ba872507d20fac1aa81531876266c68d8af3035e068440584dd02c61994310875d09e6054461b8ccd19ae28f425a415382ea0f9c5288a6b14a22fb4387816d06aa1c440ba8da50bc630e41bb836d0bde2dfc11f8ce9132a0f9c02385af06e64a64310815318be0e040b986b7072a202c504415383661c3c0b6871102ea36942f18d8307d60fa439284750e02054c3be8af10eba1e2c5fb477d97da1c3c0b6871102ea36942f18995008e05ca3aec57f067a20d2310c7110e1e1c3454185e3150916ce19e86e686ab36940ba83550cca05b4387870d06e60d942d985e305962fea2d9c3550cca05b4388870f06e60d941658bf686ab12dc23a8a5106aa12ec2d98aa31b5d16ce6cf86211b350d5623a84b70eba29440238233075a36940ba87250aee360c1f583ed07d205b4387870d0e0216cc2d087f70b32213439486e30dca17c41aa833d067610fc05080d90efa178c5db80bd13fd1df6388870f15e202ec4fe475d988a310c310c2330e1e1c2c5ce417582ea29445f68ce91b4d05d65288da50c42011c119817517da06fc00a875d07560eec62e85af06e64a640b6870f0e1a202c66e814d0bba2a123aed31f24691ade2f8816d0b6616841bb8365087e098c3fd46218e4a1c3c0238175037e2fb431081730e2205b4578833d0afe17c46d284751b0616bc2d083730342202c0b18a83027630e426e86650dca21343b581a30142103c691417382e60052310c16d0e221c3c6128da50e1a1774613448199e21d340a1417588ea36c42d4817514a2011c119870f0e1a16bc2d0862107560e0c519848109ba18ec083877d24d105d600981748c4329441bb83bb06da08ec6c18621096e28cc083931a8c4305b46d2837306ca29bc16787110e1e1c345fb8bfb0bca2d4a30dc6b702f505b668d816d101e05d498c861a82eb011c386837306ca05d400a82c7129d186e00987251a3605b430d880f1b063694528804704661c3c385880b144e12443108ce90c7619dc25b875d14ce282497e8cae9413360c0238a0894cf12dc2d7837302c6360c52880470b6616841ca843f182a4c6a504c0c501be4c6a3aecd9519be35645338d791b7918862d7837302c6346c0b6880f0b420d9426e923d0596310c6ae8ce10c3601dc0b68d1b0e4a11d43868b3f09d615dc3ae862115d604ec53e475d951604ec50446219b4a11d438887010636154c0c6875d250e4b1c3d786e50dc60cf43108ae8967f2fcc5598a771af22cfa513c5af06e6369438685a106ca332451384dd0596350c3338b44944f0d941b6837306ee4aac69982330e1e1c2c31d8d270cee350425b8d78901f203c0ba8a2696d34b1c3734b4597e617745f8461b82da16cc2d483ff1752346c30d880f990a4c5230dc16d0b6616a41ff8ba91a364c64083861b0b6616a41ff8da5008e360c1f68c7d18e231d41c2838109224a6c5338c908c3729440b685b30b52) (q (ReplayFast.packedGroup 6 0x4bc60dd81b9025d4bb614080f4a5b70d3c37e52cb8dd619e2960d251028d2d7e0818b5ea57315542ae83e2a557141434843f388360fcc1f043e987260fa423e52a38a6a1d743c583e4a51f1354243528d8f9a0f4293cc28304b9149e03985268f6306cc3d84d8389e6360a582c1b316092ee60398bb88a2701c4289472580661c92407c035101d1ea62a887a8947303f451c48238ae2208a504c3b7141133c607d8cf0a42301cc90843d79aca0f5a400c31b10011d660d98758a4d3116c6d84da784f6369a313c26f0c4d32be0df8cae93c301d44f04c9b802e326a2d0c5d50b4106262a881888cc70c64331472b8e0a1caa6cfc6551b3d363e27c8d8e9a8b11646a24bf78aa62fda092c507024908162598382840708141b78202898f1754263524385ca058a33dc5810cf51d762ec875ca47b18ec946477d8c761df291ac03703cd1db601d876c8fe3154c3f847a5868e1e926c8c3451b21346e1958d1a993f0d4464f4ba986a22ea290ec5090ce516be17985ae8e1713fc38545b785e616da596c345165917762b185dca42f142c9764b1d8ace2c728afc1bf24f1370600a8063020e36f617781629b6f0cb42af86d89b6311741c04daf8826095c5ea4dad86c20dbc1634da788b203645498d449b4b13241c84d9f86520bb436b85a50d31366e13e825c9b2b141434c46278bee189a6c9c5b907e20e0422e83e09b231acc2c286fc9b1f0b7c3434d8382261d560aa849525961d526b6d2a3026135a625f926c9acb06dc0dc817e9abb173452f4d598c7a13542454d57885e31726a9c0372461351613d86249a87298c0c647b189f21ec26a0c6df0cd5306e07e8c1a9a7f04ec4f44b8b9716037268ecd1d07a134ee25f8bd49a73103c12a8220960b0b7c27c8b049a6f00f406145b38afe16ca40fc81f0d111c4e3948712824b04940b14a518dd619e4528928c96ff0fdc13283e316fe0d941c0471788120e0c1c283af07ce1c5c96d4d338aae3592695c0712571345e2de920698b331640f98d169a4f157c19781290335348e03380f49a3702545414d0f850e03da674c4a7095a0b0a670c1050f21337e01b872099bb0eac22e83ac99af058428085070905334e19282ba8a27144c10d4ccd87c6116c1f24cc98aae0ffa65fc3bb261532be11e88f8993f164c37d4aeb8aae0e0c2318aea9923042c5d78537190b16fc2454c7d8b7e196c176866098eb0fdc1ef4c738bb24bda55fc3db07aa2afa3c5c45b0c7e148431f92950f16122262ec5d707c9307601e80c497bb30646398c1d0a2231742008bdd091a0f54005800707020ebc1c7932d0f712f765ee8c5c97db0ebc5f64c739ad231741ea83db16fe31166128c4498e3318c0358c9298bf06f40dc809918ed131e37584c698bb31740de81b7018a30dc6b4800f183a14440db81b902f6354c17b87ce98bb06f40dc8cab00d61f0c63f4c47837a06dc1ba836304be0322622cc3b18de01c46304c438016001c9184c3b80da01ac64e47cf89821f3a60ecc1d0a6e363a61cc1bd0376018261bc1bd036e30ce01e8429018930b60de81b9012d309e613807500e63272613cd2d00e23292612c1bd0372026260ec1b703720dac1b18c1d00ea30346984c1d836e06e41b583631afa303608593190f7d302e6068c0a98370a9414c4c199b0201d469b4c138016001c636923118e5303603a806d18f1302e637806f1a59300e2bf833d03452fee0808cca97ef0c6c3654bf381fa496a5f8d2fb05352fb60de81bb03da012c0348c4697d310040624be1814a3182120c55b033508f611e836904812ee6018840b17ad2ede033806109fa11ac16144e384f6116431344df89c6167426f4bb389fa13625d4c59303552e9e1fb83809747140c27d83aa973308d411b82c0972f0d2c2c586750dfd2e3e1dc83aa962b0ca458a4b7f88520f8256ec39515ba0e042ae838296d7175c21783e096bf130423c4b53850e076a59dcb3b16a6103c209914896a7457c2059150968b156436c4b3f8db2198259dcf831ef210247bd4b2d8b0a1acc37d4b1f8a122c2e282838294670d3c51946bd8d7a1b0c31b86da95e72afc1f04af18c261874141863295d716041618ae989fa362256ec36d0b120e0c27d82c2957f0e141f183810a06160c2aa845d0585289e2c08a2695470b9416347ff8a321ffa542c5cf0c2d2a0e2b2819a950315840cd4a7d83be0ba40ed41fd83fa077253dc4690c5d29be28c847c94cf116c21f4a5189fe1a6251ec58f0df928ce2c7930080a705340294a318a3234ba514c5830b12122a513c4fd06e5287e20783d294130fd41dc82c293ff0d242c681aa93fb0d0c0d549f38b22164c30e495f850a0c7c160495b80e21c8241ac4650c5d203e0a483930ea21ef23fdc5b900760eec535838307560ea41fe845b0f1713ec3c4c58905851df62e686eb0ced1d7629a83e28e4b0404388c71f03d11c3e30980bd0c291c362ec83e28e1719c497847018bca177a35bc4ff0d2d19ee27d847f09b919ce17886988cc7154c04585ef0c43063453186cc8bbf09d43124189810a06222eec32d0db116de28681628b5f143434c45a98baa1b622d0c63b251d14ae1a786128a43155c2ae8488893f027404c828701e90fae24f813502620bac94c4047808e14aa1ebc04724850e2e02392c08333011c0cc437b808e14821bbc0472439) (ReplayFast.packedGroup 6 0x51c465a8c99049e10241105471881634e4110824d1a4151be001800125a151b6a3590c125c60b0aa35c4a9095e0b0a9a2c0fd2689056e0ad8132a63f0bc457c521d963e487498f81dca8d3164c37f52138aba12d25a9c505242507ee0fd8b5300d1519e0ee895f03bd04ae283812aa8cb3d647af84091ead518e27d855f0585518619486d6a4ef1bf493b86faa8bf0bac0938162a8bb1abc37d545b8d5e327aa2cc12914fd1d1627a804f0e8a036aa2bc3c90a8651563d794538fd614721d9c3890765105e1c4841699eb514ca2a801483ef07dc640c77f1051319e6338cf5044a3202a2ac87b041621f2a29c883002951460cd8a830ac20e126c6c2870471319e113822b18cd22f645e80149aa3120c31e82ca99db023c5874cd999da33641528d50946f28dc344456588ce02442b283fe9acf359c2608d8ca89f07ec0ed53b3805e4ecc9aec02f26b951362598132a8970a1497f5449898611e2a23cb5f25762e7a98ac3270335127624e94308fe70b9498a478f85ca4a62118c2750f1e18a4118824f0fe5511619c81a295c70b845715443849e079aa20c1cf053150fe0ef81db053a07b49ad543d8aaa1614161412b8256058aa1dc4df09ba13f41d454398c661862a1bc5a509c11fe632287f8a86b0c2416a81e0a86718e4007940f090d50c631c8488a85f1424348542d8c6e198432d850905da1a5a906c5cf08624832090c14d00320482a15c6390942121aa14c5bb0b720f8c244848b0aba13ec3c454278aaa13ec2c082c2a81f503c1c1542592ee32bc2f28972a847484c32f542186920b22a0fcccd030e0f92a0ec65d0cb619f419382e1025a0aeaa0dc50d05e61a5aa0cc305068605f2a0bc013282b06440be5413944e0fd41b683e4a823162c361540f870a289c244540d925224b41c4893096af2d5c0bd540b849a09548735409923a23bc2f28920a80f093412b910c975b4a445d6540585720772a01c42926ad500614e817382e61c929ffc5d121510fa63de87e107d132260398c88a66f041499b4d838a9a360a029c01900a54a8e2ec92a295d72bac1c248018e0a20029c6c0fd27194e2601e93888c4f112c3134c15807230521f9c5d707e54ff606f803900c94fee17b8182a7f306440bd53f7816e14449f9c2f727e54fd6126807117fd4fce0ce8182a7db051c9f68296a7e314c41f253ef849a2b4252fc1bf14bd4fb614e814b02654f96019925a83fb0ac40fe52538f721ef4914926127c90e4601b847924a60e429c2c5d927094d5e2ec9356a7d712fc23c87d90fc247e43ce93e5a7ca4b929f4d3e5052d4f9e01b824f06a94f9614e81dd27c707b49234355a7c60a7414c87950f2e47e48ff835503cd4f8e0ee81df03da087459781e6a7c313ec33e46a58e061c1435253df8a32102492b53dd875e2e7a9edc28d0c5d4f662eb8d5ca7af20dc367539b8c6a48a4418829927361a9a9bfc4c326fd4f560838ff8a7a70d4437f53d180ce018c9e7c28b040128d62618a34a79b004c2fd53cb8e3e48ea9e4c24f1ed94ebe26193af1a154dfe28c8d4126fe11f29e3c027029a051a73ec06d1cf94f160198bf0a787095410d53c1860a05fa9bdc03326f54efe03a93bd85fa2fc2354c5f90d514dee17e937aa777146417e9270a77301d41e953b7805e0bf40389392a76b034c34253b38eee07a29d8c58b0df933e62ea8cf8a733042c9cc535180e24d429bcd3790ced4ebe3ec87e123f21e743bd93ad8e3a4b929d5c2fd1c294ea62b0849ea74f17641f252b78bb24ada93fc2b922be077410e81ed24fd4e9612782171b56079a9d1c1071f7d4e860838fcc9b6f197c6db865c8a4b14941ef539f86960b1a029c02700a54e7615b81de8d6f198432d82ed0d6d4e6e362829d0cc14e66083902497ff00cc5ff53978552420a9a8c02f26a14e561a7861114794e4e932926ea7230bdc14d538f863a0afa9c6c2a9052d115634384550765165e10e8596a7170d9c0b1443388661084161538989ae10cc1d64dc19b8201929c3c36104754e1629d83e2a70701b476e5351a4c64d429c0c0df013135ae12a8d6aa6ff492c40d537d868e09729bdc24f24614de633e834b14794dde26783aaa6eb0b9c34c4c89881632229b9d201267d165e1f38596a6e3041c7f4536f821642226c7c2fd04352ac60838fc88fcb2ac46c744938fca124a907d20f079d209e3e68826a6db2eac14c536b845608629b4c3f518e545de1559176a6cf2e7c9298b5ea6cb1d1c3c95363851218ca9b0c2a51d394d7e2178e80a6bb01ac931535b904207a29acc5030a0e30529abc53b07c94d5601b802b1c354d4e1528feaa6a31e1c695534fa4e6045a9a6c0df00c14d2e06f8096a4ab495423c529389824a4c5cf5349897e0e429a3c1ed00c14d161548120a67300d499c534381be003c60a8dbd9b7a01929a0c81d0d814cf6019933ca67f130401a8392a67b093c6b5533b8c66185a99cc4c124aa2d7a99bc0350c622d7a5cfc4c1173d4cd62cd85a509b54cce16092d30b62136a998c1f31bc94cbe144828f0135488e04b922301394cb6192823aa6430af41938130a63f0bb434c531b85d64c562809298a627040c92bc4c1006a495a988c31d05794c3e175813097770d3c33c4ae3867e0b023c4c3e5199a1e22534cbbb15c604ec534530b81320cac04d530188123e5297bc34d0355))))) (q (q (q (ReplayFast.packedGroup 6 0x1de60de81b7037226e405989b48c3706dc0dc8087014e021454342d785ae02144ef42d7837a06e44ec808b13810b3e26084c91b31088662a814d19a10856624926b1925084e09d8bd6821f34ac058d1fb25a9028e16780a3042a088410e80b11a1a04046888d09037a06dc0dc8c0d1a2a1f7c17b8d6502f614440078be924ad02c616780b10066085469480a30442186c10e8371036e06e41b5837506c606ec6a382c7181a04049998d630d6a48f46bb87df09860bdc53b8ab31aca05ec288810719c2043c66740b1842a06dc0dc8213001e1de40bd82d7036e06e40bd82f70a2208741b58375016227823bcc00f0ba706dc0dc817c8427028c10a81bd036e06e406180c5048a1004109817d0a2206dc0dc817b05ee49c416bcc0d05ee144469887cf1a49084e05181bd036e030c30d80c50c1610043078245059e085411094830b460dc41b585ab0216084c6b285110a7a291408382bf03ba07b42e9923484270b3c1b8836b014606f40db80c30c360314305860f021610041228037042a0884a41821d05ee1ad40838a45057e07740f692350eee1dcc3dd91ff0726084c2608d3084430dc40de81b703720dac1ba836317ba01d4a3f817d255234a498c800f1a62030c06284c1048a2e5210ac0a3059e06f40db81b91abe344c10a82450192030c200800f007208845ee817c8443315400781b9037608846688131091a4ce42518d7c8443003c01b80fb1ae600643de8bd7267e12dc6be942b1b16171c6c24215859e357c6898d2d14ea087410b821d17ba359417b8214814736041b58375014602c61f38c25047d028ea4182cf184e0d8c6cd85a30b6a10ec3bc80a31932328c10e80b10a220f444f087c50f920bdc8fc9229036e06e40bd80f927d23282058cca3184e08746b282f704321e043c391f927c606f40db81b9037605f4007810700c2324c7f98c48814708740de81b7037206ec051840b1a2234ac1268787243608844e489b9134a0b5c904851101624d440be810f020e333a16bc21d07ce309463b8089026e4d42110cd2b0f0e486c126840b036e06e40dd8293014e2a2411083d107ce021462f42218a2202c49a8810f00fe333c63b810728ed02c628881b7037203e40be40a3843a06dc0dc80b113be278c57082211ac231ac17b830d0666093412480a30f8a1f1c688920105ae01fc1cf80f902f50b5e0db81bb052611d462081bd036e06b40dd83af009a115c62680dd00d21d0c0eb835b05ae2b924f1c9df037606dc149821d07ce30940428c6d18ee00dc695824d0f0248048fc838f17da48d24efc1b703722aa40528a8e816308740de81b7037206ec4f189cf1356270412680b11a22277c1f38c2518da02241c083af08ea1ef409b872093bf0dc40db81b906d60dd41b18ae11ac20bdc3e3817b01f2041c1cf810f19891de616785a30b6a10ec1b18d9b06e206f40db81b906d60dd40dd8d2d255234a464e840b13be273c3bc89aa93bf06dc1b5837503760a4c11f840b006e06f40dc81bb01320f9c65b8a21075e01343e28c4f23f201a43dfc1ed03d11de63bc809907ce04ec908461b8b4616d41678439188e0dd41b1825f043a06f40db81b906d606ec11f809907ce1efc30d89df1abe344c6c38ca50826095c52d813715bd277ea398ca31a7235c23dfc37506c6097c2d185b5087251d4696461b8c3635c46c394711969186e30d8d3928e6328a30dcd13194a095ca379350859f0b3c2d18371037a06dc2da83630c3602846cd87bf1a7a348421f824d058e2e1c4ef80a715b51efe60694830d6a356c2ea85cf06e206f41b58375037649143bc87bf020e279415f820703b91de61b58375047d186e606861a8d6b168c1b585ab06c60c1429e8d648c370b3c61e85cf290608742d181b7037216ac60e8c27193a32943bc800f02fa14f435a861a8ef330746538ca1020a173c1b8836b06ea29946498cb907561f7c17e8cbd1ab60afc3bc4cb9896e1f8c6bc8cbd1ab632e260ec1bd036e10d460e4c3d837a06dc1ba836304be34dc65a42cf843a0b3c1ba83630be2097c0de81b7037230f40be8bdd1a6e327464c8ca1049e0404a378bfe987b0dd41b185f104be06f40db800f020e30f2606c1b703720dac1b18c0c987b030c6138c9d1932324c12782170f0247e43c381bd037600cc7f99443268e31223bccc3d03b90b3ea4485a30b6a17c4050843f059e174431d83710c360ea4a438c27290606fc10e81bd03720dac1ba81bb047e026461e89e5002a0f9ca4280f91a721de46a55245a48a520a30dd483037e171400781b703720dac1ba823f0c3651da167c5b50be20dd431782cea913168c0db81b906d616ac1b18305102f359429e810b02f50b3e1b185a30be21bfca4385b5014210fc1ba825f06e20b3c40b8b86a90f0dc41b5837506c6521aa42c5a30b6a17c4050843f06ea0d8c12f837106d634b462792a9081e095ca42481786e20d8c16781bd036e205c5c6548784aa095c9545485837a06ec52d89e300962bfaa41c37506d608eaa40c219193951fe6b2947d86d60d8c182547b82024f92a3cc10301f633523dfc1b703720dac1b194770d6a18fc3df46b58b4606dc0dc85ab0a7a1ad40bd54778b62168c0db85b5033151d6a3a8d71194634e4694547586e206dc1b5837506c606eca398d3d2552327420782572422296c09d8adea8e7) (ReplayFast.packedGroup 6 0x1c0c2bb813f014a1c846248ca7197a511463087e11066035425d86a70ece11ec2a587ac86f336441ba836304c60bdc0dc81bd0f8606dc1b585b503760de411f862f134626945128a15142e28ac04185f5190d269609f89d0934716d41ba862f037a06ec4d789a3136626944d885f50bca36d24e8c36b037206f43e18375047e0d8c1318069037627440418a4b073e02948ff948093a306e40de87c300d2318463780a5172926b60dc81bd0f8606dc1b58375037626b45118a0f14c208fc0528c53149d174e1ea838088ef0dc41ba8207048607744f143d3837a06dc01e8375183a030c1b1825e82830f4c63c413d833206f40db81bb004e050409e8a1908ee279462d4477805a008c0de81b713d2328c61c87a5018506660cc8a75037206f403481bb011227444f285d318a2277c0808a65029a11dc50692c294cb01a492e49df80d22fbc6a645d3986e06e40de87c317ba174c0838c711aca0bdc0dd89e514ea0dc41b182c7156a2acc53c49d18332022453a837106d60dd41b1933313be2f745454089837a06ec0448c82842b00b462089e5194506665538069037a06dc0dc819918d6302c98c821528f2274439087cd13be00f4062840114ca33841e98d7c94cb0f4c6a549df80d2358c6708d4693a306f40db81bb0046009c062840113a202264f2808893a3315c6978c5488ef06f40dd8ccf13be27940138c4a842b0dc40dc836b03764b0c0838131091a12cc15e8a65004600f423b8d6283332a9c0dc81bb184e066410a89d11946333c6b1802d020e04c4246847693a3309c03481bd0376279462089d11882309c0dc81bb020e04c42468477037606e4961829d00d23534080925a93bf01a44e8ccd519c2332a10ac06915b614e46498d65199600b417b810117e106666138aa700d206dc0dc81991946351c0168ce12632358a0ccc10d184e06f40dd89e5042a06ec0de89e5184e06649358c4e833306ec0de89e51882309c051819905ee30b44ef419981f601a439087cd021a06f40db8c9d021614e40cc8c8f07a62e5405489d0833308840cc4c9d80d203ec38a92c518a205340a28c8f1afa33846a54c8f8e421f341e980b31729277e0348c2701f606ec0de89e518821c843e687e101460dd41b18d650a7227646be8c7b04ba277a4ecc06919c2352c4ec920898a301a46288ce118ad2a9e35a8adb154e323c6af8ca3199e01cc07d8069102e351c17b93c51a21323e35a8adb0216174c5ee8c8f102e0bdc08585d3037606f44f2806917ba03ec64e8c51278a313264ecbdd24d5323e40b82f700d2332c08093c5198506662d885a3037a06dc0dc85b50376066450789ad149e020c63c4c5381063182553c6b502162b6c0de81b70376174c5ee8c53154e279401e8221018a10041e987c700d2320c1cf8bfb81f62fea553caa705ee174c5ee80691abe333c07d808915aa34a2629c6b50216174c5ee8adb00d2314c66780fb01124972629c6b5037600f4629888b0341314e0de81b7007a031408585d309aa19ec1ca838288ef01a4081863108ed2fbe0818790956705340888113191d2a2e1638bee95134dac6b74a718c7e120a4f1c9e318b5090e0db81bb048527a601a802718a502062e884dc80d301a40dc81bd00ff1f0c544406998fe2a2c4f48c7f010201a403f49e998fe007456d8cda810331fc00f8cee80ff007400b8c4b037606f44f28ccf0b62168c1b8836319aa136c26082c700fd01a664c81bb03724b0c0838131091a0a7456d80170b62168c0de81b70ba605ec28882f7191e279426d808100fe01a409d837d14e101fe0de81b9156601fc4f44c8f98ae493462841d7891a4d9a034c1bb037a27940348c8f03ae4bc2534c2a914d12a2e0de81b70372326454541d783ae00140008c9d09823454a1f8d4c993b00140008d11287e351a64cc37106c60b1a647c1bd0376003c0314c838066009c6264a8b951601fc4e54bdf844a2f7a635c0a31859317e4d48a87010a311e04589a2950f06f40dc81bb13522814043899e949b13045eb4a0d853a496a4e6c9cd150d26a60dc81bb141a06f40dd8a4d010626a2546c22b196127360de81b70372311c54680831399311e0de81b70372022c04389b49883009c0168c48975b13043c84ad5837a06dc3908b950f9a09141e9840101912a1e0de81b703722b545438085138d26f6016806d037a06e40dd80b3014e2e544de8137175a268a572c02d00da06e40dd821b172a144c3c081370e6a4cac61e808715c930f60dc81bb140a02145264bed8bae0f825f4ca751ac52eb6045899e972b498c9014ae5810628324dec1bd036e06ec4e681371351022601980351a2102060de81b9011202044de48178b4606dc0dc85ab102d2b865d6839e95bf09344774a75821629d256dc10913a929d60db81b914e92a9e0db81b902f52a26051809694eb14dc0be483980de20e2522c0370e3e48d24facc7b18f2323c63784431905278e68c81f319dd276e28887908fd3270c4ed808b13e90b5e0de81b703720b5c3f489e3166e020c55349e3814a02a457649df97ba144490483d308020b5a058c0b124dd27661f392ae93ab06e40dd84a30261272607e92fb271926e60828ce124c614443cd93911ac91de6204920e8c374bec14c460b8b4606f40db85b50876182c06142d7837a06dc16b861b0ef2022c4e380b313a9)) (q (ReplayFast.packedGroup 6 0x150c948818d016e28743b28251029e0d6a0ccc0cf027231dc03d85b10b4606dc2da8c7b09b613040bc843b18f2102c5774179819e31dc260810300f601f403c806913b6085209cc0cf00f601f42d885a306d60dd40bc8a75042a136c288823f027104de03c8069026e04ec39087bd071904e606a807900d2273409c80a704c604dc10941798b4616d41ba8363014610ec12e82d682732734121813b037a06e43f440cf80f601f403c8069037a06dc0dc81bb070e279406a851102fe0bdc09c8179020608840cc8b950a22085405189cd00f201a462780cf048604ec4dc8d2483330e1c06a8511042a028c4e6806900fa01e408187210f9a498c3c38245014a02cc16b8243027626e469281b703720e1c06a851102fe0bdc03c82191a9601e40de81b9079e022c0cc89c2844301e4034810324c61e1c0db81b9070e0354288817f05ee31bc9378c6c82f304e41c380d50a2206dc0dc817f05ee01ec03e807900d205e463d8c6f15b6318c07d8b95049a31b20bcc139070e035428881b7037205fc17b81bb037a279403d807d00f201a40bc8adb0442312c62780fb172a0934626422195b60e1c06a8511042a028c4e68139036e06e40bf82f700f601f403c8069019e090c09b814d198e08845ca4243837a06ec4d48c47150d088609c838701aa144410a80a3048a0b5c0db81b902fe0dac1b1830503324a020bcc38701aa144410a80a3139a06dc0dc817f05ee01a469889bd15ca093468a4139870e03540dd81bd13ca01ec6308c4902f204e46534215a70a51fa0bcc07d00f201a408192630f3606dc0dc851102fe0bdc14d8ca0827306f40dd8a7515b6028c649814d18bd01f60de81bb006a085203dc07900d206f40db81b9037601f40bf817d05ee03e4007810b0186091403d8d31172a00d40138d6313ca315a03dc1b7037201f40be80f900f201a409c808924c61e6c0de81b7037201f40be800f018a05fc17b807b01460dc41b182c704863c646a34139837a06dc00780c5080203e403c8069182101f603d807900d2144406a803500fa0bdc09c813d0e421f843e68179098227646708d2482f3035401a807900d235f456a8d30827b040c0808d4c827301ec28880d500fa05e405181bd0376275409c80fb18c6273409b8c5e827301ec28880d500fa05e44ea813900720bdc01a807900d206f40db813d08020324122822118f22b54637422181aa01f417b80a3037a06ec62f80d5006a01e403492630eee08848fa8ad51a1104f606a8035014601e40de81bb0282273409e8c5e84c726a40438c3c827b01a406a803500f2084a09ccc0d0b4601ec2da851101aa0e1c0de81b7018a10e42008035014601e403485b106e20d8c0dd86b509b60b1c91e89f5059e27345eb813714ed01f61c385b10b4606f40db81b90b6a16ac0bd88170026003c0858107018a030c1c28439096a183c305860880f706f40db81b906ea0d8c5b5807b02f6003c12f80c280f74e14a3e4079836e06e41b5836317ba05fc03c8c2518161c341824079836e06e45ee817d001e05fc0de8139018630641fb8845193204f403e807b00f22a6a09ec139036e06e45ee817d001e06f40618c1907ee09140bf82f7182501f613185a3036e06e45ee817d021616c409e84db037a34fc0de81b7037226d403e89c684c706f40dd89a7037206ec03d8079140904f60db81b917ba05f400781bd027a03142148c18848706ec0de89e5020e0dc41b58375040e076c15d847703330e541c0413d988a04e609c80a318760fdc63f4139987606e40de809718fd03560cc80d517ba06dc1b88363027204ec1638ae682732f741b8836303760b1c53c40d5827a066406a8139020603ec6b18adb199d04e60cc813d01aa351c09e80690e42066409e80d50fc20a4c66782631abe1f3425b837902720b2c6b1848f04850b2e6678371036e0dac1b181bb0216121ca15863d1aea0afc1658a688273066409e80d50526333c034871b0e9204e425b934508f635d46b1810b28550de60cc813d01aa0a4c66780690e361d2409c848d268a11ec6ba84a11ac50a4e0dc81bb15b6041c6b68d6284c7066409e80d5037206ec5f4847b091a1d040cc813d01aa01a4667826327ca3442131c199027a03545f484c31aee123c6ba8635091a04e40dc81bb053a04741528661141e33ac29d81df0bba0e12121cd7525420e14958848d08f6358a09cc1bd037201fc0cc813d01aa34a409d813900d20dac1ba8c7704860e7c8ff823f033204f406a81b71ade08ac10c8ad90a7635ec17e8d468487066409d8139027a035403480a31abe273439083e7251905060349225028103560dd81bd13ca12dc1b881b706c6035409d82c713960dc41b182c706ea081c121804b18b503561e980d501460dd41b1825d037606f44f2837103720dd4103809703b6278c50189a1145a28bc956808317c103561e985a3037a06dc0dc836b0b560dd41b187c314ea0de413180d5135a05ec29d8013001e041c37e83d5052608fc36c89a287ab12dc53a83db07aa0e5c1d581bb037a279425b83710b560d8c2e28385058e4a6c3288476872f0e5c1c04293896e06dc0dd83ad0526174465384c319750de62da837506c6173c21385d704ba4cea06ac2f714ea06e40de87c307a606ec4f28069036e06b41ba836304c626b429d8d9106f22844500899f140e) (q (ReplayFast.packedGroup 6 0x170c2e089090d721a748bc82a5054e1caa308c3150e0a169c29f8345102e17c430889030c0e181447788fb049a092c2b7844707921ecc3eb84148c2317c418a84510c464a14404824b106e23bc3678611054e23ec1e4915c902f18bc12f890311de11441278ad28e1b06fc18f87ef01320a1c11d462191d6225418a870d102e267c18f89a10d3618824d0c0132831267e04e8ee2902f01dc11287ef11a11fd60e2878b8aaa1fa2386c2a5054e26ca1fcc447079210520e2c5cb038a0384009813507f203842d2870d054a24bc4928113248621fa386c5c30cc245c2290c27d04bd0fe607085c30cc2226c1529170838b0384009813501c2170c330902a81d7172c075418b81c224ac49c831b0a7e1a6c33187f111e220fc3f7876500ee0632075c0eb0b4e166c0c581c5054a098c86841c581c214fc49c889b06361b3c41f8765031a01dc11287ef11e1062e07085c30cc243da075c5cb01c2169c2cd85c301d63f7c0a1c2630cc103ae07085a70b36004c1bb813481c326ac0c589af044e050c78a88171346170c00987f50a4217044d0899f1a660c743c5870d0cb60bb42ab86b9068a03540a189ab135e062c11389b1037e0aec08682f70c820a741fc809701c20a2c07589b3038a26d486690df1eba387c08289ad00ea009497d49b583e6393c71b8de700ea04140179392936723ac395889493634394785809701c20a0414580eb1f3a395412681f311a526be0a1870d135e430476849af8b9226aa4d6c105053126ae0a1870d037e430475741438e1a268c00981bf0b861e2c4d0865b05da1fd42e0899f1a660c7415d81310aae0bdc0c58521053a050c11582252092004c0be819d029606fc83789ab2131050e0098131029605f40df89ad20a6416408282990f2a4b140df9053020a43140ce814b028526b6862801302fa0674116910b225a26ae08282990f2a4b140a1c0330285267e3fa85571346004c4d3818083171fd42ab89a3102e062c4cf49a994c62fda4d3c013134d062e40b878b120e268c44b831b0fea170c38689a10cb60bb4320853f0b8206fc34d8d3317ee0c7441f82bb0eca062a4cfc013133e23d44d3c31d2831267e00982f70301257e0df895312f21a7c328899f045a08ac8324651837e257c32890b285ff063417f822b044a42ca4d2c01302f5268e2e1878b0e1a268432d82ed037e0c9c0ca82ba934306fc1198195037e1c34119801302620bac15e831d198206024cfc1bf1d72089c76c495f9e4a3b8c17e8ed08f171c3400981bf0652159c3c58233261e0af23c5c5590026159c3c5817d068606023c5c0130ab21b4419485670f1520ce041808511f1205e38681bf0ff7430411e47f58e1a0e123f7c1bf0479124e2b6847309ce124c3f747e9802606023d6c6410a7e0c6c6a186ce8f170c140c0478983e623623a0c56f088e515a386c5a70b3606fc131837704651ad62e58f208ca308948a0460f837e0da41b782ba8c1722c42f788a28b6b21ec48288fd0b86004c478865f0266191c08c902a8b630b7434345ab84f6036a15fc36906de0afa2d1c2eb2565152e08484a300d1144e2c18116897705f41908304889f00cc227447780660404227c1eb24e60522219c0ff0f2a1f6491c429583d648ac14a43d587aa380c70882a91bd50f561ea8e39055637ba1eac2a7054a37e21e9ce5f1c160a9c71a43958b120e0422d8178871b18e42508068871700bc126851280d301a4243437b870a0e0c1f3932486f3117423484c680d301a4a07437780d251aa1bac06928c50dce034946c86e301a4a0f436d80d21e221b5c06928650d96034942886c701a4a1e42d780d2509a167c06915c50b2e0349466858701a4a0942c180d210ca149c0692545098e0348ce884a301a45bf424380d22e62110c069176d08560348abe842701a451341bd80d22baa0ddc06915b906e6034878a836f01a44af41ad80d21fea0ccc0691411061e0348af2808f01a4023417980d20e2a0a8c06906f5053e0348376828301a41b9413d80d20db209cc06906c904de0348186822f01a416140d580d20b02067c3b707e20e0205bc069007a0e9ca1383e48147146468e408982061afc94b84788103045c99386be80ff024c687407d834e353a03dc52d091501a60dc81bd00fe01a203cc081075101a60348bfb15b604f2034c5ab00f616d41ff8089006a29d403482f71aca144429d807d0146367417e8d3080d329d403c8069016e34549e28d4c816f0224034803500f21c843de84c1016e4d5c200933e8113022403d85b50b560ffc06a851128fe01e403492630f0e06dc0dc80d50a2205fc17b8c7f019e2a2469440cfa6ae01e403492630f3631fc0de81b71866109c0678f191a49033e03c806924c61e1c10c8a8d00f201a49318787172a086412a822b1b6902de03c806913b651fa051c4c100f201a4670807d80f2353426089de80f701ec65580cf00f601a409c8c77014601f463d8103098205e45dc8c7880fb31dc6378c3f00fa01e403485a3037a06dc0dc85b5037629d456d843b18f2318c20580fb0282498c39085110f0e1f340bf8d6105ee2e5410c80a51356270409b8151062e113c3fa40a3819e04e463b8c6f187e01ec03e807900d2168c0de81b7035a06e42da81bb033229d456d80a3087631e4631840b01f62bb456b8141139e2a3c1cf8273062e) (ReplayFast.packedGroup 6 0x159c1d793fd1dd120063f480110b02163406582450fea45ca3fdc01303051fd689c8075002604049fd87ca8fdb060c25dc013068212ea3f4c0130b8216f43f485810b1a162c3f687f504c11fb63f4858b227217042de861d0ff63ed412787ec8ff744e412687ed859a24323f4c7e92272170c00980110b8216f41d68f91049a1fb448a840f235a187437885852362122c48d8519232d1fb689c87e90b7a00441d68f91049a00bc8aa81bf210a167403a80130b82098460282cd0202159c4a38ef90fda16142c3861311760a0c09d825d11020d049fc81628fdb455489c80750b86004c2e0848b1292465c28c87cb23620bdc37886c28fd31fa43f68261002617042de85810b1a162c3fac613050609741a081828fdb1fb420582cd12851fb60df8f4f0fda3e8432484a10b963ee23f6c2cd0982251a3f4d1390b86004c2e085bd0fd209341278f851f6a1874378858b0b0a3eec24582fd1f4214643e747e98b86004c2e085bd122a102c2048fb50c3a1bc42c585851f76122c48d85191f411cae2e180130e551f5e1bb83828933170c0098499090d1eb607e82a526b5168e71981bf20c6443c7f882a5059a053449285a311011e2e4a38389127d1d8e13f825c8e57140c27e84868d8f011c00885bd07562a442c486b5883e045a324c5c30026121c2c084888c47170c00980110b7a13441d685830915182e26881168ad307cc00d8a448acf089400f926526091556229854f01b21b3441b873c8717047408c8874843f266c4c38647127107fe0df8202836f0a14600418b8022018c2e18013037e4cb411d812f06ce0cb40ff887112d6197449c88eb009e0f52070c97d071225a206bc3230609011e070855d0abe062c0db8047071625dc483808b043d011e070855f0aba062c0db8561008e035c0df88970c1641bc25684af215e0aa47e5438b808e035c0df855507161924830438b8aaa087c02380d7037e0e2c32490ae8717062c0db85c101c24ae42ae804701ae06fc11588f9095e0fb41c54555895a038210fc0e10aba15840c581b7013a035c0df84ad095e087a1c5d0691f8a0aa484841b781c215842ae870c831703842b0878a81c30e2c02380d701c2170c00981bf0cc2286c09a85551f9e062c3fd81b68317155407085c30cc2035c0df90af037e03842e1866101ae15540c5822b21823ad22aad0c1031603840098a1b026a011c2aa8649130d1566154906e8aab011c06b81bf0c9622c408e823d0ce6241a10fceb5008e035c0df8e8b05523a9a0c5c5c301c2198402380d7002606fc82990610552087c7df4047948615642b4818b01c224e406b85c3002606fc2aa8661125e04d48308fbf0d8e123c832804720b115562ac85550acd15a63118a1b1982188c0708013026a226c49780d7037e15a41fe823d11e219cc089887f01c2169492189248ce73f2c1158e8a8c4715542b085678fd2038449c80e10ac2226c2ae892b01ae06fc38688f1013a17bc0458eb08a7f298c52a42ab85563a42118c22d07da32ba0dbc8fd023a225a06bc5c90b4e166c0db837701ae08c40c541b781ae062c0db8231a6a6442a0dbc0d7031603842e18013026a159c330910b054e44fa0c5c0e10026062c0db821f943604d20dbc0e10316170c0db913f071619820dbc18b0b86004c0db8523091106de070818b125e44b42478fea831703842ae855f0ac21554495889b0fd2062c478809d0287022c76840d7948606fc0db87fb01c2050c06b81b7836e15640708143127215742aa87e9031623c404e82250f5a1ad20c5c31f0315035e49785c3036e1564330893901ae1694478821f0ce6089443f89370226190c400421f81c2050c06b8013026a485c49485a505de059c02c885d08ae010449785c3036e15643308939063614fc4788673044a087c49b80dd0c864f5c39e41438ab203842d3859b0b86050c2ac80e10b4e166c118837701d518861778200896312c415282ab22e112c681582a71ff1071627a81c4836f035c0db828d0b4e18ca0e2c2d90fda191451b41b781c2226c0e280d7037e08c42ae81b704970da41b382008463170c0098661026a03aa0dbc0e1113607144588315115a035c29f8013046204bc09a84b105de155445581b71342227c3509179054e47c20dbc8a308a222c42e185c10d361b0435c86cd068a06dc41e4231915a228c22880e111360714458831501ae14fc2e185c101d61904330865d0d9e1554178883d04961b0435c8345036f06dc06a809d112e09fc112889904623b02125c5550495071607081c51135035e2ac80d68c230cb40df8289047515662af838b8ac60e12125c013134206020e2c0130abe04d42ac81c504960c8c4d0424b802615640c041c58da203ae07582a522ed03ae7fd82a72061035e070853f0026170407581c5257215742aa87f505ee184449c889b11aa24ac499831b036207bc0f881f30c42092c4d0817d063e067404e88f1044a3c040c683c90ec60e2c496872901ae3a0c05d885c8497038449c87050a7e170c2e0869b0d721b341a2883d108218a43d9824b1216097c2f886070c4624d2310c0e111360da40c5c18b134118463fa81c50aaa15742e092b901d614fc31081ef03e2070c3868907112e23e44808705062a06c4395861106d2268434d86cd107e21043b287b3031a092c04288ef05022162395c901120e)))) (q (q (ReplayFast.packedGroup 6 0x128c9474a6989464b82532c4a525c1298e1d68cdd026d29860818bfc948715c438181b1061a290a527cb0901062e2a525c6eb0baa185250cc4571431105e2248416948b02ec5d44a438d462cd20fbc1f70b6120ee2c5883a831b154c18d818c887f160c21f4a37869e1bea517c02903e61eb2516c4fd022d28ae2c2853c8b57138c54985aa944f358403a9224944b06c42a98bb10fe1288e1468a7a85b30b643444a1d8ca61a6250dc33503452866052826d01b5151e2a38a19158615045624a198a86152456645478a9a15442a38c208d0b13c434242f385e6143494c4a1780aa059250ac463022d01fe233807e94230e040328ba70ac9283e28682f30d2911462288624882f15d420b4a0d8cda4afa41dc34528b91c9e393883a94131c2419b85f30d3e15ec59a45ab88b216aa503ca09140e44641168ec8941341fc754822b20a9281e11382251de5281607381aa940704a43ee4a0188b6341a4efc63d09a6122a4ecc31d13430d0406a47ff892e045a3fac82b05ae31d209cc13907c51f6e2eb83f7030d1aa603a92d08d2313240a3436b89420daa173c519020a0bf43ff847b0fb647fc41786a90435063e17385bd0b861fd40c789a10b3a163c2c486810d21271e4548880935b142422e81169343063c0238b1f24d2045a3bfc9a1135a214230fd1e7054e45ba0c7c2f305ce22044a182ed0c3e277c4e387f5008e004417882d306ce0dbc1af877f00c2019c284942f022e204c40b825f031d205e2e085bd0dee184a409c36f0c651dfe17382ed124a187c4ec41f984f209c4481418f837e24944a5890d04f2189c40888130eca1dfc0fc81c311e608e40498077102e250418981110aa2063a2fac91512f617d44c049f58026004467a461f93be271c3fa8047002216f41798041163e045c30f8a0110a2013c4fa88849403277c0238b1f022e187c02089c70fea00442de89a113eb1a441e289e589ae0eb230fc36f13be010407a89e5034e187c2ce87f5002217042de836f06be032c12f86130dee1a424f2c36f13be010407a89c70fea16f417382f313ca2204028863312cd27a6426876b18052796284869127120f124efc9df05e60bb417889e313b20b9c49249e380220184235806693bf0bcc17382f11366271a4edc88700a2258a4d9c9b3110127663fa81bf07a5275623389d188d60e024e7c117139b11944e5c4690701271e17382f111ad270e230845d10ae270602688da9373237447388570136234404385e71ba11fd63fa868f05ce0bcc93489b8937b0a9470549b99102011c08b85890b2222a24dac467070126ce025885f08d624ca4d8c96308d6219a4d7d06d03e6432a4d6c04f11091fd617987f505ce22024d5c1bf0475227e04d8eb08feb0bc417388d70fea227c173804b10bd1fd600982ed05e651343fa495f91f2257c4bb47f58fea0bb41738e35037e249470582a51be9268e46f88db0712238a4d0c04b00a2218a4cfc58b0d71264686282fd1c4d261e0df8e012756380a48dc8d3038623ba44fc7f50d1e011c1b7889f08ce045c07a81a7123524ce46b8051127d246e3fa868f113e119c008835f06de03dc07a80130122011c08b80cb04be246c2c2817c9237119c2e085bd15e124062c0817c913f227c1c048a9928e04ec45d48a1914222a41c488a4914f046408888a6913f1fd434780470b86004c00885c10b7a0d9c1af846b022e0f141d683850b0216342c58653113d1fd6346868f0c82011c00882f105da0b9c179836706de0184033846b022e15ac3fa8653124a1db41be84a109be24040df88811282253c4a389430366153c2238705062a13b43d788370d9e178c2f792bd04762d42480c5c3002617041b3835f0b0616442c7889e915702f4602489f8d721e7a3fac68f05e60bc434682ed05ce1fd41c2481791e6023c44e47f5802604cc023801100ce018423581170c92010432081bf05a60d9c1b7881704722a0c1dd87f509be251444f8d831139227e0df887f10f6222c1c581c31fa2130c7e348178022018432082d300ee024c048881690830c3418b83131681205e02087f5128a22742a68d8310fe21ec1c5880183861d7a3fac8e110f2360c44a4621837e18822bfc5790afe2642342c64705b21a122b4c1bf024e0aea03dc07b0b22160c89c82cd0ad2200440b87f522aa10c4130890c902f09341278f9108623ed2400c569059a170c009807b0b12160c2458591227220043fa8947049a13047d048018ad2170c009807b0b12160c2458591080244e403a8f850ff645ac12682f724ce4cfa2b4c5c3002601ec2c4858309161644200913900ea10dc2b488010ff645ac8be82f7267e093c93348018ad201ec21b82cd0b86004c2c485830916164489c87f5128e093c3e5c4c123b115a603d84370b3a011c16085910b0644e48aa91ad049e1fd203dc7e9034e00443f480cb059a091403d80a10ad644e403a8013020222ec3e5833505ee0bf40d1876b109a1b944a885678b0a060a03dc5bd002220041d687e9227201d40df907522aa205c03d82f7034e03143fd8567020614b48b54567806e159c2b48ee901be38ea40bc0110b8216f4122824f019627cc8be407b8b7a004440083ad22aa00dc0df90750fd244e403a821b0f0247e491a81ed03e638ec89c807504361e0490081bf20ea170c009881700f645aa40bc103173e) (ReplayFast.packedGroup 6 0x2a760598a1a9533255449688df122a09aca1a4a978b7a2e740c785c317352a56487943511a526662de8b9d031e170c34085c10d7617be19f82c68ab3179c2f7899681d706fc0758fcb0ab242ba2fac5f5260e17e42fb8998949f06fc9884a438846045a2a8c54f0aa222c24fdc6ad0d5e060a4e1c1bf0082080c179877f138621e24fbc97711f2293c45149f18e121c1c4ca48ad869e0d0435d464f9bea193c7e44899915a228444c88a50bee46724f7c0a51f4d27b60ce84b7138d279e340941a8c0306d4274860093bb155c2c0811693af053c35d49d38986251a4e2d0e90fd246da4dfc22b193526ee2e884d5074926de5d589a98a5a045a423c3c30706141c03148419ce608ac7a44801823a0aa41538e8a8fd7003c56c83aa8833135421284190ba2045c4d685050756003c31145bf8b7e16ec57847af8c7a122a095c2eb0255124e2cf85d709251a4e01b86928f470934695802f24f51d7e17792b28def14c463a46e98056005c93146d58322025a368c53717ce0f7c2df8425083212242458a8909f6158408b4693a88647ec54d46718da20ffa32ac42508320ddc54781990709193e0f98fd88c5b02ec0d546038b3a16945c9460188ae1eba2d4c40b277515c618086ba8a8f1ab40c0451d86521952249c42b15e1027e04f8493163e063c0238697022e1bdc3164493813e16f42e184930a3a1a046d686328a3b011c27f81170b120c4a28dc111022624ba146c28d0401124e0c7833708a72ca41c143138b8216f4578862c813f027c189833707060c4c4098b28866f194c95542f185e2077c10043138b9a18b217fc1f31c550b5687680d183e6397204fc09f0b521684316409f8b52027c31a80d083b31414284837e8363070c757411d9d6a4d84773409f813e034631983690da9027e6cf85a90cca1904329868d0c6636842e2836104d20da41448283051e26a40ec862d163a2d142f8860127b2180c04f84930e06034408e8b3716862a7c57a8b67067606c418982d515f504762a3866505fe0c1408e833685ff151c5628bc9164630843af89f6823b0bfc08e4337977e2c646048ab90ebe27b217fc703066e1a8c3748847258e4a1c3d182ff152a114c555411d96422b045e38c0705aa0cdc52140d1813e151c0ec8665060a034408e851b079215c44f78bc1181e2aec28e8b1a8ae30f242b88703066e1a8c9448847258e4a1c3d182ff0c9e114c55642ff86160bfa28dc9f90116021c4df89bb136e1a8c0e19094823b19c408e833706762e4208ec7030dd2211c28d9287157a2f0c60b89f1023a2c22338c9fb15922f345938c290a3b021c400451b90961ca496384470a3a114c54c89d30a362c0228ec447155e279c5c1851b811602a406c4453838650d46338ce681a31c0c33280d115422d745a38af716e606c419b857b16ea50d2068c66501a219c45a58571066e1a8c94488470fd614741e48b4c81a315c438180d1066e1a8c94488470fd6147428d83c916e211cc5b740d196b6275c5a08a9d16b2139c2298841010a0474068464f95320f2454b4493813e151c34986711aa2193c18284928c9f2c9456389dd1795124e4e2864f09262d22327c64f13f22b2c1e48acf186a200459949f996aa3b2a327cbc517a22e145e7820b0c9d27764fc8b6d18461d7e16a81c3023a020c3af449393ba2a945be8b7b16f22ddc0da8453023a11cc1e48d7f09252b2e5658c2b1656200608e82d510012d5678082271d551a4e182809f17b22f945fa8b5517d62e3410589c50c9f0f2476545a990261a5c34985a50c9e1714319862d06d216a25b4c703066e2da4a1a49a98ac61b6232ac2ed0caa0af2372c33d0dc906364d4818c981744cc2e4905a97fb0f8429789ac97f705042978b0c97e3167c2d684da89a7134c2638465022d2fbe09e838087bb17641ee4be987e2045a5f0c10327bd0f8e08583e297bb1284a184bb98572457ca02931f0cbd2ede01a8da4976319f433c834527612eae24584891733134424d81168eab16ec32f44f389e61d52044c4c3011127962e889e497170edc08b4b7f86be0d9c1824b5188ba11ac0624b0f89460e0a4efc52d13bd1ad605d8b0e886310c435a4b3588ce29aa579c0290f5902f623080bc88f312fc23c4ab78e2a4b140a242d989ea0b646408ab695df14446444aed9c1a171c7084aeb800a000c17e92e695cf44b42e3912e8feb0eb43fe87f4943f01cc50f4ae584fa08ea571c0d9263a286a527c2730aa6293a167c31d059d2b762c1845b022d2b6e081871495b316240bc4ad782021d3491493ec95ab14149f04ad3a4024f72090c29726ca0482566c35d06d20972561c07127852afe31b868f0956368a029c0fb03be076c14e81ed02424aec0294ab58e322eac78c46238c7a1224243851f099a045a1f1c4a3250616fc1f1862307052ace29b83f707e20fd42518497022e2acc2c6859119212ace0c1817d06422a0a311c37d091212142df82c286cb14dc1b28623002a2acc1be839d09092ace1f883f50706125c08b84d1084a0e92311c3f10b86188c245819902f12a9e96e841319ee11d205ec0bd25d92a6e127930495270b84164835d057927660ef8a7d04fe2762548c2ef040d2a3e1c0838308b60dda546c21d021d2a2e9908132951305f44fe8180950f0da41b782bc94f714ec9c286eb26d129e6071809894eb)) (q (ReplayFast.packedGroup 6 0x3eac126913893570b3446b85ad037e4a641b7836705d630144868925135623cc0e1904f1e9e0934831424980221bd42cf813f16a227141a78a9b0846092254dc5c30b7a1bfc12f8dad0cf9271600880c308c2032a43bd2810cca0b3443b48cb8502097243bc8bb0b7a004437a8cdd0afe274c264911510ee0e045a8846b08ba3e2442f80a7128521de1f891850922464a37ac8cb10ee12f437a47b39536436c26090e88deb00442de88770756004c2bf813f008e170c2e08117026e1bb42c286f50de2122c1b88a9901961ecc4e28a9b8986132486a49c5953627123d9c047027e04dc00881170dea1bc454c80cb0b8216141b880130b86122c37685bd10ee0eac2bf87b300f62714260918c8f6704fc02381370f6622ec4a18047027e04dc00881170dea1bc454c80cb0b0a004c2e1848b0b7a21dc1d587b30afe24fc48683890166274c7c44877919600443d9857f027e011c2e085bd0a1621dc5318117026e1bb42c286f50de20dc454c80cb1176250c48680b328ca2a7c4e984c91f112a7e03d8f989537130486d481f8c86207a54cc01104be098414080c493db00440df93d0919715fc3d9882890ef004c94a872b02a120a64f688768f6715fc09f804706962a641b782d3031e0b8c17082e5059a199437686eb022e097c27280110c5e2a6c12985b18786019a129ca9f05aa31644f88aa504d62aac86282530b6204ec46588b921960a8c58245b193e221fc44785b1219620a415187b29557093c17f4aa5916e04ec43e4a9f837e2a8409d8a9f116d2a860df887d153f416c7a290a4953722cc09d887895334e7c09f4a9785fe416a54ac24d04aa43b24dac1bf1e8e07cc7ad48c5936a23147aa49b5849a0954867498993124312454c0111369213e454825e8aff04fc2bf82d10dde213a4dac0e701852626a038f64918b093c7c148a981da0044130827f16a201923e0c5c3037e0c9c15d87c1057915fe4c4888b0afe24c417088a88aff2624445818f131a1c1c1b7835f118a15fc4ac8335027e0c244da82cd05c6199437588e304be24641358b04936b2624454888a93130b944a3457f827e0d1435989890d5e263c2a2869b0afe26d44c689471b5a0b1c16782d305ca24c4445831509f2207a4dac18f109f0b1c4a346e5a8be04a4330457f827e1abc4c78947059a36b433782cf131a191449842718ece50d20f0c1e1054a0a9c80641e1a72e3f0a09fc271027e2a5c0f082cd0a262534a0d89ec8a27199c4a842a1831e2ca214fc511242909c60f082d0849326d4062414188da184a09fc13f03c2004454a8a970b7a251c4f6928122d613048aa83ab0a162a6209fca9703c204fc0a082f70026170c243857f0d360b344a88945128e04044f686e5109a1dac6018249098211cc4a48271223e4fbc86d4271802216f42894249a2624fbc8744141820207841388141239206fc2e490928283078409f85c10b861b0c1248271109e004c54b857f008e00440df85bd00ea050454f807b02f62a843bb87870f360a5c14d829d06120cd414f8d0315363f449c682a121762a9432f820b23ea42141d589ad07592a6e34d81911535144e1d5850b0a252a9603a81af26a22a9410b4a9b837e3adc03a857f035e08f4858822b042e242454d824716d21dea14fc57f0b82170c361851100ea2a843cd829b066a0a5c184829d0f0e004c14f82a5054e172481981911556508c28991a9006e2eb2555c1af1b7e3ca4112930526a22a9612392d928892a860199262953f07840df904f0b9243e20a0c533002606fc0bd8a9f15423f440c88eb7002e0502550c1bf003205060a08e12953f007c00d8021153e06440a08dfa953f37540a0c38507060f0c0a0484f8026170c24381bf236e427c0bd884f003e008478881912045213e00985c3090e01d4874807b0a220e141c183e7028248241dc87cd19be465a138c5c10b8614ec361424983c244e209fca970afe07842e185c10d3604fc35d8a9512a2251c372884d109e4b1c3b59139127a27b4095892506120cf438181af1806028454f82d305de30143d9824904e12a7e00987dd025205ea09fc2f7152e15fc0d781e10d360b344a889470e060cf4372884d109e1dac09f89ed025624946018a9f27de44e254fc0a1037e4314827829f05460c0c3d98269049209744864a9d825a08ca43bc8a910ed2a668698047002216f466e83ad022e01ec21291608a27011c00885bd19ba144c1d64a9783c20b3445d4a9583c20b324ccc9ad070507862de8b9d031e170c340822f03c11ac629d82668ba715342a488a283c316f40f08b9d008e17042e18681031e0b1c19f86c30b0626b44cc86b10f1a00442de8b9d008e17042e186c30b0626b41d585d308711ac62de86b11495233e04a823c8d63117c04f41e18b7a2e740c785c30d0217040f085ef0d8507862de8011037e2e744cc851d0b861a0433280130b821a6c3588a9706620d841a3861d0196078445e88c5119e230c45c88b70aee17e454a88b304d62da469a8cb3049a347a54ac18f04f306fc10041e1831e06fc100857f035e17042de861d037e14740f08961130224ec476892304d602cc13c94350ece286a13cc1bf039632520f0c1af037e1c0c372884d258e1dac54c8271016617e454e8f4b1ebe3e0c49388d9054607bc14f81e084e3242c4698a9504f209c448e861111dd) (q (ReplayFast.packedGroup 6 0x20cc503868793f2102478f4551837e08f4419855106361d14271c2730ab215520a1c1bf047a21b442d887110c2214c42c820b0bc6050a0afc4e30b7a004466e804f0dd6170c2e086c10d6202840df846108b6026411e867d139a111434d868703fe010403185b7021a1b240af818990e2214c331885882bf1544020818f0b5a11140df82010d3209a432080db0e7a20dc943818902be1b2c45847459206225c4198ba48d9327dc432468788c2116c0088065138626e2271c5bd0b86013c33e818f02761a1c074cba90b7a004466e81bf01d2039c0718c01047a138a343c13b002216f466e8351009e1bac278c4f10445180606e827b04da24722ccc8f70aea18022a2c1bf112e228450344f184be0984290827f23fa138a276c1bf131e241c466896a89c706fc47188d111be233446d441786a200441b7825f0447031c5d4404f939a04ec1a8859f27a613b41b785bd0b82013c050825d0d0d013e276818f009e0d9c1b781bf044608ec482422389da063c02789950d9204ec2cf93d30be202142a284e2810b021c2f38da6809f4a0427686c9044620443a1804f082e0284278859f02764f4c21183e70c52063c4f8835110ee22a41b3836f0b7a004466e85ad088a02142cc80770136210c10e88688b330f9c0da8047037e08e436d87f70a9e16642ba88fb12f6021c42144f186ce0dbc0df898b108601dc043823911fd021602381bf09d613e4278898b1116260c42184b500ee021404381290472225a20bc04f07ce04ec1a8859f27a613b41b785bd0b8209746d88616809f088c36484ed02760d442cf93d310ee0d9c1b781bf0a8a013c11d88f8809f20443a188070fa217c422285c10b7a116c2318617180a02840278277082e238a13bc011037e2862027c36706de06fc13b80d901b601dc027823911ed1516404883710221d0c364813b06a2167c9e98877115213b41b385bd0022337422285c10d3609cc2a2845b08c6185c60280a101b201dc0418744882f237c20b88da8e8b04ec02385c30b8206fc36d8a0711421b360b581690d81151602389730db625dc2f283190fe21b34451854502d625c2111c6c90276167c9e985f10446138c4c542238d9204ec1a8859f27a621dc276836706de17c40df82230e8a08ec27189028e8b17c413984e3088a00442e081bf0b7a25cc22d84630c2e25ec4b38c05071202843a288e714330bbc4d5c0630405088e36484ed02760d442cf93d310ee22a41b3836f0be21114023869b07ce26ac10e8273010e088c04d883d0db61ca42ac80d91a8a3b4476080a1049a097448e49ab86ce0dbc02381bf10d235142f1823b0db6241a434c36706de06fc11d890284470f9c02381bf043a021c04d86db0ab235147688eb1132e088c2a786cc8e03240c2f189068d9313b409d83510b3e4f4c43b88a906ce0dbc0df869b0d9208ec42c46c9831e21bc43683670be2111402386c90db621c2364c1bf0bca0c643808809106e1b243f886450c86214c42e8a9d10d121de2368876915327344544863837e21ac42c886710c623361c48a0691531904276818f05a60d9c1b7859f02764f4c2f88445037e08ec454886b10da21bc42c84eb04ea22fe59e868891531904276859f02764f4c2f881bf06ce0dbc11d88a9031e0b4c166894d129613ac3448b3909c522a60df88ff115224c44a382e305ca238c4f1888b0386012c70548a985c2251a2bfc8d7055b0ab42bf894a90ef17042de84610dea02e430b45478026516c2a347f7837e265c43889770fee241a42ac89d027e253a427c939125623c4331889a8fef021c2f38a071e4612fc78546f58b8216f423088cb0c2d1a1e93486168cdf1ca43ea862901b210541f68d448aff06fc87890a903e616aa2bcc3f90a8636e229fc423002217042de80c708da185a274c423002213a2276c59f02764f4c1a885bd002233742d68ba908461a5c22880d509d3096407480c688a304ec9408351059206fc1b48307060208044a381ef837e1ecc156913918d210f44a6893d11ae1c1c27582dd05f607bc3438d6701a510f68aa84c122d50ab64e984c9232104fe5fb85530a7d04ee37a85ad0276063c09f869684a709fc12f4249849222dc0548854849302cc053885a827f04fc09d866f0dd61bbc0c785bd00221bd466e857f037e20a41798041109e22a4124805f00b20a3412988b7117e215446484e9055a230c2fb838901523e3a156c70904da06d422280130022170434d845b04ce230466686ad0d66233445e854f0bc60c3c366883d107e1ca431487f701b61144262843c84a711142e081af0af224344a5893f10be1c2427480a514321cec39487d10b32094c4a1845b04ce2504666854f0d5a253a129c5f7082d09260208445002207dc45d890d12960924032893f08c213a44a183b3055a189a124c46b08ba217c4a180a50bee16aa0fbc01108da11a4032413b90ee16f400886f519ba15fc09f85c3049207dc37786eb0cfa098416382e305a60b841728aa513c626ac09d84ed1166094c22f846d08d2230c3bf8855117e0e240548de09357278c43c888f09d6273412941f7849221dc37a857f027e0b3441481f705de06fc100827f21e20a067d59139049a24320fbc2cd11ae26ac45d8041129a13ac0fb890d069e098412e8a330be2181c14089431296217c05385aa83ef0b74020826b03ee) (ReplayFast.packedGroup 6 0x12a41318232823b004c1af813b0356154405c811d009e03dc0c782f50b7a170c33e836f0b8206fc09882330cb6151c168861d0c5b18bc2fa91e88aa304749ab804f008e045c0df836706de08ec04b83ff191a06fc1b3836f0476013c0239357012e341208ec013009e04741bb8130823b03dc0df804f031e0bd42e18233023a098c32d411d837e03dc0c782f5046600441af813b035602ec030836706de08ec04b80c1009e011c08b85bd0b8619f42a3865905a20dbc2e085bd25c618cc30a855123d103de1af813b023a03dc2c8862c81ef06fc1b3836f047604ec027801305d204bc08e80f7013a0b8c0c7835f0b8617042de86630b2633cc40e81a70cbe09741be866793e60aae31782aa8cc706fc09d804f00260ba4097811d01ee0d7c0d580df040503de2de85c3031e0b8c33e82e906de0d7c2e080f701e6017405c80bb0c66185ca3482ab8b7a170430b80110756170c33e82d10bea13c208ec01305d204bc17185bd0b86063c33e81bf06ce0dbc11d835f009e04ec04b82ab0b2206ac331808b023a0b4479185c91d6d198e0c7835f008e170c50083ff1aae1bfc639859984c6197a155c1bf06ce0dbc11d8097009e011c155935707fd0aae2de81bf06ce0dbc11d80970b86063c33e804f0276011c2e0808b07c2047467982d10db63b14782865f00f6098a08ec5c3037e1a6c2a3884f0cba200408e82ab1d4d013e4e6804e81a30b54852404f8276013c67985990b5a03440c78a1d0709166609d804f0b5a03440c7846319e628741c14577837e0d749c34273837e3acc76982271e3d022e139808b11f1138e0df84e31d1d15662e185c102d605a436140d1809e16f42e080d124d2184a068c04f027616f42e1867701a2151416891e924d217d41a6825f06de15641e081648ab304ec02785bd0b8619dc068854505a227548f492690bea094c1a6825f06de00442d6855380ca4a622a8c1bf234243c489c90a91cc23c6c0f982250d2515161a4920a85a30b444a644f1837e45f485b91ad206e0a94a0640d193aa16f4027859f027600442e081bf01a207fc031845d0c26094c27881ab06be144e1b0820085a3144c4a34253869a094a068c5bd0b86013c33b801119ba11142e0869b13c6151422e84630c260f8406882d111da215c47388e311be23742bb827b0cce17cc37191ad2396212c205866e85a3013c4f185bd0b8619dc2a8886d05a222322a8c04f13c6151422e80d10b8216f430983af0b8619dc2ac82d11126154c2a8888685a3012c168455990e621ac4d886670aa317cc8f440d18b8216f4309899d132a21bc44788e912fa012c2f980d08a8b013c4f185450efe15422a9c88b1126199c44745518b7a170c027867705a3398416885bd0022337472184bf2502394a2a2c5bd0b8619dc47688e910ae238c43c88db0cce013473040d1837e383c0688e2089e300440df80c708ba26aa25ccba90275057e474885710f2237447284f9097103a6009815e809f2754074804f0dd604ec1a8854508b613c22a2c6eb06a20e0422e84f1882e0b1a088c89711e2044443d408b84e6022c44b415f8d5a057a276c6450319057e357818081d3004c07486ad0d5e057c0c0427389da020c13944ed90a6021c45144e38ce608941138e98897306d43a04319837e233a0afc5bd0b86013c33e80e9065e011c18c815f03360fec1c2415f8b7a170c027867d01d2004c18c81bf0a3a057c0994319831e16b450e415f8b7a170c027867d031e16b494c812907820e0a074c13b01d2050e2e185c10d9903a62de85c3009e19f44e686eb027606fc34d80e90286057c11e809901c62ea20afc69b0276013c37589cd0b7a170c33e80e9028636c40af4273811621920c4c5590e01059e0df8ec11d6207cc6e8415f8d3604ec02786eb139a16f42e1867d01d2050c04e801119ba17040df83e102be11ac358816710a6225c45288b1140e021c18c89f90816138a0b3c5c107c21ac404e81bf01161b2c2e083e10d621a6c33185c107c21ac404e869b0aa22162045c833011621620afc69b027616f42e1804f0cfa1bac4e680e90702050e0f6818f0b7a004466e85ad088a116c231846700ca1a64320814303f2025c431854502be1c142a98bf7107a20fc41b87290eca06240418b0901ba04340b3877e831323fc2cc88fa82870d440df8521047a226403b818d129d03a60a186b30b7a170c027867d139a1bac09d83510022337434d80e908b6118c23384f082bf06fc11e84ed12fd03a600985c30916063c2de801119ba11140df870d013a03a40af886512e625bc4bb88a312e232bc38485e5106615b45038f0b097228920afc18f013a03a42e08ccd0b7a004466e818902be099c05080c10d0e225c45882730ab2021c18c85548d0f20cc3438903120e09ec2f1831b0aa91a1e1398559062e3c7c7688ec10aaa093c490415f831e027407485c1199a06fc0af88df112a234447283c9106627e20afc18f002206fc100827f044503a6235846101d1050e2de85c3009e19f44e686eb02760d440088cdd008e170434d86c102be11ac22e846317fa0264358855110ae094c0a14551837e08f42a88897114a281c2ac80870d0d15460df823d10661544365c90712fe281c2ac86868aa306fc11e85510142098433188fb015223ba358c1bf013208f4432897312da25dc4518caf0bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153604f804f008e057408b80e10276004c0df869b025e04c428284ab09720af4a108307065215344a644b981c2170c2de8b9d0dde0b1c33e430b809e011c0ae8416813f013c023815d022e19fc09d85590972013c023815d022e027c2818509027615641a880e10a8a0354134816902d607bc2e185bd01760304163867d0dfe18144a689f11102251c479893d121a252c4a4885f128a0c2c199856d0a8211643d841b5836a154204fc13b0ab20d44070854501aa050c0f7804f008e057408b8011037e12e405d82c700c60a44287851d013d0a461a885c3037e16f456a86ff0c0a0a4204fc04f008e057408b80130a1e04cc0cd8c15013e04ec1a880e101aa06fc148c203052115460d98850852302ec060829083df013c023815d022e2c7c0f74545865e050a155c011050e09f406341ef8b7a170c09d82ab034a0384163867d00220eb494085c10a8a0b440f789470512184c29085f50f9646b2144c5c30b82184414489d683df04ec15581a501c20b1c4a3813b0a8a15642de85c30556069407082c70cfa4d5c00883ad2502013c023815d022e15441ff91fd2696053c06a8c01060e07ba2a8c4e5129a250c4a8889d11e62504383857b088e1ea2228c45101a91536086894f10aa190c1bb8944855b16f42e1867d055a22022a2c13b01c20aac0d2815d0b7a170c163867d0dfe146c06a8011075a1142156c2ad128d146e00885c10b7a096440244f593360634457445384ae095486242ab897216f4027804702ba045c1558b1f17390d0e1c5851b10fd0aae1a1813b0ab2013c023815d022e03842e185c1037e50840d589fd06ba0d841a686bb0cfe114c155865905790aae027804702ba045c28185050b8216f430e813b0ab24b0c1554453808e045c2e18013037e04c415d84530a1213c632f82c488a7004c09885c10b7a187400883ad07a613c21a1c13b0ab24a04027815d01c2170c2e08665068605dc35d9421008e045c22985bd002617040df82d1035614742828b5306c20d34492861d071618bc2fa89d3203d114e332850d0a8a0b421a1c01315110576070804f0276170c2e085bd0b3a16442c385930aa20f9435c8343064605a496981a7058e1a040ae82d10d2a194c229415d8b8216f40ae861304c217d416a415d808e0a3c308809702ba0ffc045415d9d8a1fa478240e1809e04ec02385c30b8216f41af836f031e0384172867d02ba142c08b85910b26069c9ab82d104ba27cc16a83d38c5e17d216ad0fb0fd2472a0aec0e105d60b940c7836f06be013c09d80470b8216f41e982d502ba055c08b85910b26069c12e866685ab063c172836f06be011c16a8417897a045a16ac5bd0b8619f42e081bf0b22164c0d382d104ba27cc31785f505aa42da1e9c0e105ca0bbc46b43b38efe215c4e08878862f06fc1c5864f11d2238442b88950c8e020c74e42d9837e40d48bd82a5216901360088067037e21e446a88db10ae01341e942c58b7a170c33e8881129a24944a28647023240e2156c94d124a25143238119201a132481c4153885e4d5a070c36f009e18cc07040f7929a25244a087070e82250a070c0f706ce04ec02380e10db6050a070c0f7027603842ac85c3031e0ba432f8367009e04ec02381bf0b262ea408b8abf0a06066c60a820281c303dc09d80e105c24a042ac88d70b260d7c2de85c3031e19f437f811d928e02e65d480a10ea617c42de85c30cfa02e452282ad10bd02e605087530be216f42e1867d0b82185c05c857f10bd03860c7864101ee06fc1b3836f0476170c008865f023a0c5c033815303f2063c16980e1082e0b64344898b12ce25ec446882500a2112416283b2882f13ac27a896481c316f400883ad131a25a444780e100a2390a16cc41712c624b447d89db03860b6220bc2d30d12209431482c506de0d7c2258627117e17c412f8911123221f402883b282a7063c169887911be234447488e7089609d427c8153117d0c5e027813b008e140c08b85930ab1054e1b7835f0be217dc12f88d2823b170c0c7865f009e04ec2c8826281ef0d9c0c7804f0276011c2e1811d05c2105c2c88599082e047417080f706de013c09d869b0aea054c3028b6282a7011c2c881170c5a140c1b386db09ca004c09781bf06de08ec0c782d302a623c449b889b127224bc18b854c82a70d9c02386db037e0dbc11d801101d6054c1c5864f148a01822f2c88d10f61794448462d86ce011c36d8591022e1394009812f037e0dbc11d801100ce18cc2d8862d09621dfc1ea462d8176348a2d8c18f05a623a446a889511d6054c3fc4575823a0b840c785c301d219722a8c5c30b82161c2c986c28a9b153440f438b8716229c44444b1812e23c444d88d5126a24e442e80830bca059a20bc013023a0b8409780f7037e0d9c1b7823b031e0d7c027813b008e170c2de869b26ae154408b84e50c5a2e743758417175203a412f862f0cba27c425885b1126223c4496889b126a24e42ba844b0bca28922d8c01101d6054c55085b10cc706fc1ea814d0c9d12c62e1865d008e198c1ff80df096224b448588d5126a17dc16a46638b861974258884e8c5b0b3408e459999e6166436d45518b8616f42c985478cee0b3208ec18f06de0d7c027813b0b8617042de867d023a16442c982d1034e09744f9862c823b03dc0c782f5037e013c0238117023a) (ReplayFast.packedGroup 6 0x13f42c680e18b5a05e2026c04d009e163402389d5022d01360ae804f0b1a011c2e180110b7a03dc0268501022e0384096813b09c219e437581430f1a031a0a1c011036e094c1b78552825b0384027804d0a0205742c685c30b7a0a245d4867909b903860df804f009a03dc28080e119e614742db818f0026156450e813481c316341a8818b0cda1382026c04d01c209cc0df812d046619640a1427381ee0e0a0c5c58d008e045c09d81aa8223172472d40e1809a044419780b9009a044419780f702ba011c0708205033503860088063037e064410188d70efe193c07089248223050c026c0f7009e16342e18273013204440c583170cc20784009812f00990c5e027804709f60fec08b418b822209cc04b809901ee0574027858d037e0cb411d828503160fec1ba418b802604bc0088063037e07840afc64f11ad04461398097013203dc0238013037e057c362851d0316365c088860e82bf013c2c6804702be33cc18c84fb022e0c5c5d443198b86004c0df81310cb608ca18bc1bf08b60aac996430b88be11941f04301862e2352026c01100c606fc0ff864f0099057e02784ff031e16340df815f0466147415d865719e60d74970866d031a1b1c26c4273802203dc031815d04e607fc46b42ad837e43146ff82251b9509ce00880f700c61dfc6e7815d037e38ac7058225047a23ca0f7c26f04f6216a0ecc8fb120617cc48441b1837e08f47428ed304e62b7c761415f837e14740c7804f19e6057c50641118cb204c207bc04f0b1a011c27e8117037e03dc1b4836f02220aec15e8a6503b1057e00981bf0cae14740a181308223013c2c6804709fa045c23180f7027a0d840d582ab0136146c00880c704a60dbc1b480130222057c94c818d0ab233cc045929f0db6194c0d881e187160d0c44d41b1837e193c27188d0831b19b437f415f808e013c27e8117002208841de8a7f0b5e299426d4111809e163402384fd022e118c07b813d06c206ac155809b08d2146c00880c704a60dbc1b484450222010411083bd14fe136c08692e1094a516436d808b06161b22088c04f0b1a011c27e811708c603dc09e836103560aac04d836f06d2004c94c811102be050c0cd944d0db5057e02784fd008e045c00981e10301044602784fd01ee0dbc94c8047027a16341b081ab0a3600440638253022e11a44f884630556026c0ae85c3002606fc2de869b02ee05a40af808b253e193c088818d0cf21abc0d884b0831b011c2c684fd022e0edc27040f7809e163402384fd022e118c2348445027a057400885c1037e16f434d81ef09c213741de82030512031c1a681b70a72184c156883b060205a40a78099031e08ec04580f709620634185c1891e2906364ba88a309da25da07bc08b031e27c404c81bf04060bac0da815f01ee059c08685e503121b24025886481ef0bac0c781bf0466190427a818d09f203da0afc15f11bd0636448818d10e90ab6027858d09ba4b8429c81bf040605742e180130b821b040c083370a8a035414882f5025a1964119429182520582144c04f0b1a170c2e08ba913fa145a0f7c04f0b1a011c27e8117027a170c00885c106f206dc0638ba913fa1b0c0f0c53903b30edc5f841b7869a097a0aec04f0b1a011c00889ff069236b4166815d027a13f408b837908d6097c063415d809e0b3433a8349058e16340238cf306ce27fc6c481170276136c97084a1017104ee00885bd08420ea208ec1e122a62c1c83340e9837e08cc445888f10fe221444888870c8a0e240f0915281c306fc4de8e34813f27b40ff4083928624342fc8950809f013c023815d022e04ec00885bd03de020c04f855906320d449c280e108721bfc1d585090971038604f80830632013c023815d022e076409d809f0ab20d4407082c701060cac06a828502861844940811d11ad02e602386da813f020c027804702ba045c070813b0b86004c0df809f01721424281813119a6197c07481b70efa50841628ba905a106de074804f008e057408b80b903de0ee422040e9809e011c0ae81170172140c2e1850901c2020c0df8013013e04c4669865f0276069416384b9055a0b143a986ff05a102e6041804f008e057408b813b002216f41d5830b0a0a12e414881a501721bfc67982631b2d02e609d81ef002216f41d5809f009e011c0ae81170616141414880c10176038425c942101064a042e181bf051203a430280b90cba12ac66940b98022018c0db81bf256a4b0c02680b91116198c49842898b8216f414486148617027c027804702ba045c58f850e813f013c023815d022e142c1854083809e011c0ae8117002216f45c7809f009e011c0ae811701c2170c0df80830a161424281854d055a08cc15d86d30cb50ab6070813b0522069416385c30cbe0ab2041c0e10276027c14881a5058e013c023815d022e170c2de808315aa0e0a041c09f03de04ec14880bb009e011c0ae81171616020a148c1ef02ba013c009843b0a762a22041c13b05220384a1082d10616013c023815d022e143c246854d013e07bc20092810022025c03185a308a201b404185510ad9020e43a887b010621422b6ce591c4a392471d81050066130492a4551802e05348119001266e403a228c8811baa053474f42918616013c023815d022e143c09d80e1284207bc008835117522914031829108a1)) (q (ReplayFast.packedGroup 6 0x13405c8289094a038416743798022018c0ff42cf808e00442e085bd022e050416784d28283108c0a081c4859f0d043b1424b81d606fc12584b0857b30141464221891250ea0d7c5ad008e00442e083570d8e1382075c04d037e03ac0d782bd149e0c9c4d241af81d606bc0df82cf150e02e404a804d009e011c00885c106be063c17584b904420d5c47988d7110224cc0e38e0a86af04f427e832d022e1384062846904ba2a120d7c04725e60cda077c0ef118225e40a7c9e90b6503ae023838b01d503be0a780ef03461da43b587d5109a1b9c4c083f91325053e46188c70a860fe41e494530fa503be0d78357067a26044ce899312a2111c2bc82e509f2224a075c04f01de13f4023813d017217c404a804d002217042de8117065a118c5a8846906f2184c30b86f3159a301436d82c9029e11fc4a085c30312152c075447f917223c442e8935125a24ac0538084829f011c02780ef09fa045c05c8379002216f497c8bb2825f192c10f40ef809e011c097836901de1b6c19b8178828716242c5861281df04bc1b780ef0b3e16b423f412f829e04bc0a1804f0a0202e41a186c701de16bc25c84d9009a14e43fd414f82860d9c0a744e391e6070c49244d38c2a117c30e414381de050c09744b1808e170c2e084b0828702e402785010d8e170c0088143031e12e427084df0b020cdc25286491a4e04a45088cd68973170c2de92ca894b013402780131201050e05c804f0b8216f423f80d50b12162c16e83410c3904be07780b9009e004c2e081bf0b7a050c0978a8b09f611fc2c4858b05ba0d0c4d0861c825f04bc1c1447f8172013c2e185bd0d8e29442704343866e0c8c16e42f5865e0d0a0a1c18f05e904be05c804f008e004c27d84b50d8e0e0423f81b909a60e2c27040ef8172013c2e185c10b7a03bc3798347067e185430e86c308be0b5c1c140ef809e004c0a1812f0fe603bc099412f80222a8c03340ef809e13ec0a180130f1e04bc02780b901de011c2e1854b094a19d41a1832f0db5129602785c10b7a1364598859f0b122bc20a1c04f0172011c009838309f612d41c0847f0372134c16640ef8d8e133c16640b9812a013c02385c3002600442e081bf02860b3c5cb84a506de0b8c17280ef01720cdc1a186b90442045c09782d709ca0784327862f0b6102e6252836701710c0649685f9121503be2528367008e1b6c02684a506de0d7c12f89c5009e050c38582e305ca278c2d68b97059e02540238013037e0d0c097922301de4c6425a81e10b6a193c18044a5809e050c5cb8dad0286011c2e185c1094a035419f84b18db61aea252c04d00261294191832f02f512962e185c10ae10b3e02785c30b8206fc54382e115260b3c15e867506521aea22cc4531cea093c73b4451a0be09348254339916a029442c4143808e013c0a1813d0702013c0a18047027a116c56c4143809a011c2e185c102862a641ae86db1159050e026801101960ce421d890d0b96050a21dc90d031b06fc0c68f4a8287050c7d9438b866e4bd416e4339809a0c5a196c4fd08d6045a16ec04f0b8617042c0941084a7242c49680b311710256026804f008e004c3f78095011e0b7427e846b04a50c5e45d89430166243216ec7ef012a024c1c042539202045a124cb3b025a2452109cddd049e376a04ac04f15d202520c6cf3d049e3cea0a1cf73049e3d82096c8c5131102560a1832d037e0254142823a812b15dc129818d0fde01340278013002209f40ae8065025a0254109817c825b094c29081430c22063413e87ef009a05740088061025a17d403b804f008e026416e81170ad6064440a815d0082217c18b873b0ece092448a88c3014a5112124c011018609247d343178c02113422c897a85bb00441e0806484fb013c023827b827a16243c6811684a7050c308804d008e00442e085bd0aee07146cd812d0c2907160628437148506360a1832d0c221fbc03b81bf10ae2b94473845904f60134459869b11a6029406c873b258e1d9c0c686ad11ca15cca22418da61216cc476418b9eb64f247d341438fde011c0df8337022e050c232932f2409057600880c504c20344129815c8287011c19b8117009a00442bb8143062e116c0628d9b08b616f42e08617037e0e2414282770401050e3f783370aee011c08b844500ee013402781bf0d360264195823b04d20dbc142827d08a20d0c0c687c10876004406185c30cba050c0c582dd0716071449542dd93e223244ca886d126a265c0d7833905ba036418a87128717170c32e81c51272178c7d241c5837e3dfc7a382a71f51062e485891d1242216c1c589128287170c32e80470492050c1298453027a242c48e89211226247c488854f0bc607120a1c047028604f40c54451837e1fbc19b8099065608ec13e8047022e013c2e085bd0c2e292c20fc41f09c110ee459885711a623ac46e88e711aa02941c5c3150bc6155218bc04f09fa0c5a1c4c14300220194061825302ba234c47385f711bd0d0e2e185c11aaa1ae219bc04f0b8617042c0899e862f013c02385c30b82118c109899f022d0a2602689a484e709244618867014a2452129c24908a624520c5c1bf125a187c85240d1837e03420aec9b51bc9050e0088065037e034400880c31166215c4f788d2825b013400989fa81ef2ba402740e189fa0382026c04f009a) (q (ReplayFast.packedGroup 6 0x1a4205bc429016d01f62cf807c85bb040456842cf82064a4a097c48d025d04fe18d813e8593042c1b242bd80e22a9a157c10b1565056e157815a851f04049bd427d8c0607e213dc53707c509d603892dc849701d410b422d8b9e4be2113c5d5241907e62ab8adc838b164c9e941438ba24e2209dc10127d103de08293ea81df04049e240eb8cfa162c33c40e1847a0a149024051a40200ac02892ce81bb1a0433c933517e2163406cc4ff022d029e2e49014812b0a947a54051a3f24b140a380510ef501761f6806f0a32489a027c2df129901360278ae900ba02544e5804c813f25b446080a710c9013602e827d01b20284026804f008e17042de811705ba08c407b8273051e18ba04ac05d04fa013c0238465022e162c189405d84fa036405080dd00ba0254026804f008e004c2e085bd0d36027c08b85810b16050c1b6826111a623bc45b8915123a09cc2fa892303f2112c2d9884b0c5218942f389130aca05f204fc27d0b3e0384263804f09ba16f413e859f01c203bc231809501b202842e086130de61bd404d804d02762b3498c809f008e03aa077c27d0b3e038426385bd013e013c008822c81b3013c023827b01ba0254026804f002203bc06c80e10b160b740e280cb06822a620e2c1bf04c223bc2fa8f4b1f5e089c7b840e181ba017404a804d008e004408b80e108c6119c03280c502ba098446940e1802203845a8838081c317041f080110b7a09844778915122624742f387fd0495036602389cf01de037404f8095009a013c02380110b8206fc2cf856b0b02162c19b836d25de18bc47788b7019624544918269051e0cf442d844d03461da439480d900ee19c40a080e081df01340278047002217042de80ef04ea119408b89dd05ba129407b836d0682159414181c504b909d6077809f009e011c00885c10b7a050c263811708c608b61d48cfd09b103be026804f008e00442e085bd045a07140778143065a0e02077c04d002208b4065825b008e071428d85f1009e1a6c2368607022e15ac2c0834301aa063c077422d809e011c2e085bd045a045c16e814301ee08c61a09278845b02542e083e1037e16f44e584c70c26185c3798c0511960b2404d80e111e605064208225044e3a0a06ec04f008e17042de824504fa037407b89cf0c2d03760268245002209f406580dd031503860df8f3d1ed23dbc1188e7681bb0914026804f008e17042de80dd01ee045c070813b8b8216f430b846d04e503de2c4858b0c39037622980a1012a013c02380110b82037412680f70b1216041b690e1045a43d426b84d105aa110ca0540f781ba09340d88453012a0134023811721ea089c45a83390166118447d40dd88a644d202ec095009a013c25b8047002217042de80f701ba091409d859f0b1216042c580cb06da4f6c2fa814104e60a2c07a805d075208b4892913d2236102c4bd88fb0bce4842116c1b1049a43d487090d9044e102c47d413b809e011c2e0813b0a760db20d8c453037e114209dc047022e013c070813a835f08941168f6e827704ec02680dd048a011c08b89c5012a03dc02781af075e0cb42318273013606340d884590bee23ec4d8808712d906c67d78f97046206c20d7c0f7009a03740238117009e027c04a813b04ea16f400883a9048a011c08b89c5037e0e04102846704e6063410181af00c620544a14275848a271445a88fb016617dc0a0c18d0b923eba09dc04d01ba011c08b809501ee013c09d814104ea288c1c04275848a271402388c912062fbc00881bf0b7a25ec059818d035e0ea41de8202828309144e280110b7a299c232846308ce25ec48183a904e606bc0c6413b808e045c02783f1008e17045f783e081bb025402780470026170409d80dd05260db4297811702820c2c48e4141808e045c2e0836d11de050448a8add08c2244c42d809b0bce021c78a4141808e045c00885c10b7a10041f084630752136a06ec04d027622dc04a88ef01ee013c34d81410b3e15ac2c4858b122a248c19e93db123a17d413a844b0dce212c394862901ba177c2f3891281bb06fc1018041066e167c04f867100ee037442d80910949050604a813b11de03dc0268047002216f408b89c5028211ac233846d08c2244c48e89150752179c125c24b057a46942079188857b104c20591c4851342b4846840920fd092e0df81af1e9105064e288ef002206fc2de814114ce118c48a8273075206bc7a58f4308123d020d7c1af1ece089c7c641af835e089c7b884091ed106be9808fae828306fc1c083c1040504ee07b81bf04fe0e2c12f40f7809a013c02380110b8206fc2de80f70276162408b814108be185413f8c05040104ee07b804d0b8216f457885c10b7a184c30e8047002206fc0a082bc81ef013402780470022162c37986eb022e03dc13f825d16a204ec27040f7808e013c2c581170b8206fc2de80f70c2e11a42368277051903de023804f0b16045c375841e81d729940cd40e1827a1e3205cc8f110f6046447e409f81c2027c17a80eb0172013402380f704960b3c36d8336813f02e4026804f008e00442e0858b0de61bac0d7804f01721bac075858b0512140427e809e825f04bc10f8643126d0a2602385c10b7a045c13c862b04fe107c30b41af86de06bc1ab817881c30134009828901c21acc0be438b86be0802070c0eb009e) (ReplayFast.packedGroup 6 0x271c324805f02c9013e02380bd027a235c15082f905a2254406d894d09d606fc2ce850b0e5609e444088290366013c0d580a10176030442f890d04da0cec0ff8041077e31a421e82a3124a0ba41468a6d12950be6026858f04f21bea13bc2a105a109ae1b4820081b7011c05e813d128d02f61c080db04d602f4177804d008e004c0df845b04ee045c0fc859102fa0c84289830484ef12f405e426b870219cc05e804708b6105a0dac945140622720aac07b0c66243206dc0bd097a036c94c81610c9219cc54740db817a12f402380130022019423081170b061644339817d0c921cbc0b140bd837e02f406d93cf06f202f206dc0db017a055440940db872a063c3248673017a0554171835f0b7a00441d581bf040609dc455866f151e036a0aac46104ed036e3248367008e004c60a8589264502f61ca80130b86055424380db0bde19cc05e804708461ffa0aac0db0bde19cc16680bd0022019c2de839507561004023801302aa06d40c181a5058e063c21181170a1e123472193391ca506d6026827d0701055633985bd009a011c2e180130766118405d8117030614f42178b0b26f1036e05e839501b602ec4e340db876602f4050801100ce0e5402680470b86004c0df85bd10be18b406181a5034e036c33e8681031e28f429f811715aa1a2c545823307aa249206dc3b3036a0044033804d193e235c486893f12a2220471a826b05b613dc22b87030676036c39f87430eae0d6c0aa8307021a0c1449e898705f20bfc325462d817a0e5406089c68c2b2c2c08b45af8bde1a0205ec01100ce02f41d985ae817b16f400883950756013402385c108c202f407a881906c20da46d683050ce6045c22086150c5a1bea339c0130b0616440c1466f809a170c2e085bd088249dc30a45af809a379470e8e351cc602c471541898cc216ba08cc189284902e605c89f5122e046448544238022019c21184610ccf0ecc0268e1d1c6a398c715828f1cb9057e0df815e8c97192c862804d13220bf40a68fe28c9738640a68fd48bdf17bc324c04d16fd191e13f82008be7239c47685f311bd0ca6194832706310c06180893a85471c1c15382a3276918ce894824f239518b602385c30b7a2b544cc867c84f30d841af82788c5700dc92f92468c53170c0098a288bc7178c7cb46279b5a4df2312c04d1f1e3edc7cf8f710c470bf43e7420b8f16250a05cc0b9048a082c4fa861f92ae0464493461192aa260434f897e8c1f011c1c1838509fa2852124c5c10b7a1874124460984aa2e52040c0370986003c90092c523f20e4c20080808c0708943d14601a4564e322fcc67726ea1a022eec49b0ba218f433b83630bb917b67a683808bcf129c41545298c7a188c29484888bcb0d1437e44a5821632145f3441d883a12922f1c5e304ae095486145e39eb2093c7b444398186164421c43138a6e0c4c1ef45df8b36167425a45dd8ba218f43d78677001e298a1bfc49707720dfa2dac23b261608f22abc3830216155c231837d077226a424245b39c9a053480945b182a229c2176c5bb064a1a5c1b382ed167d0c962dd8755064a196a2abc5570aba12122d1c5dd0db20ca40ef432586521b6215fc2bf064a08fa2d0c4a3021212122ccc4a10c72120a2c4c0bb017e018a20cc5d10c7a10649bc457f83be29f49c7457989a2132c2a7857909a2132c2a78b99070915e61db83808aef0a145b04575827a2e9a2b8c25100290c4e21483128adb128c114456b8c721adc2b192b08acb0fec1c043e389360f8a2adc49b2181156640d874f278d155619e81788aa70edc1c145518782045a27fc24f09fd0b0e95882c319f9153e1fa8be88a9b1504a2a441388261eec23a40dd975203722a2c63d0a95150e1dd82048a4b11f492893c6884f109c62e451f803a007c00b8dea86cb14a41b244cf8a862bc21d2c42718ba149428f84270b9e175c2ab8531019e066408b8af1074a133c2a1ca370df6185c1b08be2892716142494525884e2fb228fc42726ad13fe27f86be8a2f1dec27fc6dd0cd506be7148ddf049a38620a0c1411cee06bc79e44f98706484c1c044f58b924742276ca550fca1d82270c07324c502c617e80b089bb042c14944db85fa48c226cc4bf07d1134ea158bdd096e2bba263c04d0b410a4628382908973234c00a405985de016494c40798b5a167c03c8bf0889f15f40d143db812617b2059c07128f502be038824d243e1c52056c40f04aa49c2055c02d0156113c0a4880f0e9a02bc38d40ab81561ef41c980b3015a1c7c8fa40aba4c2337c05591f4872f327c0bd81830ab628aa128c00f07ee20ac5d3825107be29ac1cb8ba3076e10a421293a9022d094600782510b720f6c3fa44b1805600dc6ff44aba572140c252c42d022d11fe00783fd075227940cc8525022d117e219814688b3176430444518772132c1d5444d803237fa225c0191c1d107e1fb8b6a87f300cc1fc43fd87724dda1fcc02d004e376a1f1c3fd06fd0f261fb9384877b1e54972438b8a22355a1b6c0751b1d0a1e143808f25fd0d9628f811686c7140c1b141eb8066051c93981ea86af342c91f92e4868732fc1dd833d15b20ea219ed2690ff90ce60828a34866f18ec53d412181fa0482173c07505cd0c3e1878a08865b12aca11431b82022ffa124c26704910c4e08586d0861707b44d942f58066)))) (q (q (ReplayFast.packedGroup 6 0x8cc131831881d7025407880d70b8606fc08982330cb6098c2e185bd0352164c07580bd0501044e04a80f101ae011c2e180130b7a1974089859d0b261634075848b05a20a0425a826c8227025406b80f1008e045c08985c30b7a2ba433e41138b86197402680470026327c110848b05a20b1494d82f8811f06fc195808f1b19025607880d7009a004c089817d030612ec32483210f820c141a2833f009e16f42e0861d0022032c48680950259044e08982d7037906c686282fd21a1059630f88828267170c0df865b046601344a6894f127a254449286450d3e40ea089c0f101ae044c0b28133138d065e07e82a50c3504ce2e180130b7a17bc166817b0cee04cc540416581ae03c40898011009e16f41d685c3002606fc4e385ef059a36b40bd8677283a065c1a58363046603a406a82e300ce04743278663029a5034721411d837e08cc02780110b7a0eb446a89a30239044e2e180130b7a196c243816504d219f408981b102e20134009882b072d09a62e18013090e013402385bd059a19dc2c2882b0a7905962e180130b7a271c2f782cd02f619dc120813386960d9c16341138b7a170c33e81bf0466004c0bd82c5165a0b42078c0d7008e170c00981bf022605940b580f104d2196c0998a8b05c2271c2c08a2c84d303c4089816502d60b5c1b181b081e3044c0b2816b0322035c0278013002209a403380f1018a0ecc6f28273180a1f0409982d70c4e271a078c04f002203c45c480ca84d3044c0b2816b0322035c02785c3002600440df8379051603cc065826905ae196c09982e9151509a63d289c682cb004c0b2818304d20d442c981ab009a09a400981650306164c0238117193e170c2de827d0cfa13f40bc427d8226064c027804d04d2004c0b281830b260d4437e851b01aa0b841bb813284d3004c0b28183008e170c2de82690cee1634574811684d3004c0b2818304fa044c0c980d7009e011c00885bd059a0a0408b8221075a12641688947054209a41b787c11102253449e8951129224940d9882285430b340df80d5054231a449e85cb0149088602785c3002600442de84fb04410a06166801303061634168830684fb044c06b804700260d7c0d487c1022e12a40994165822606440c9804f009a00442e081bf0b7a05a40b8830509760d841a2833f0196187411c80f304e609e421d4113809a011c9618113022e04c405e89a7068a06a42c081b08263004c5ab4113802612a409840d7822609f406b8281008e045c02685c302ca0d9c1638ae924ed0a862e1801305660cb2140c5930b0a0a0206bc2a105a6035c2c6860e81af170c08985bd054619e4150827d01ae0b4418382a302260b4416985c3008e045c33f83090cbe011c02683290db10c2602680470026518409982c485a70a8c08982a105a60b442de804d162a170c33c827d01ae011c183811704c6140c28386d7065e4b0c17c4307809a170c00981370b0e069c2458301153e01ec8b091290162473a180c04f002216f41d6804d218a1ecc869910105fa256217cc04f002216f41d681bf124a082c8079155054a4212151c2a104fa044c2e185bd058e0a8c2a382d38b1a0dd2151c04d008e170c1b382e10cbe1b5a150c04d002609f406b8b1d02f5035e02680d685030134009817d03060cbc182427d809a011c1ae86d884f3013c04188f31d0a08947b84277802616141a28182812b004402780cb037e249404183170129087e09b804f037e0b54180815521a6413c1528fe0836b0d1c4e341b18b8616f433b82cd138d044e0898165808e013436c415f809e094c0af82a512363fb41268fdc82bf01340df908f0362420485c909b0b52417a04ac0951e6d04de02785c127e104d60278011025f069c06241138226194c0df851d031e011c009832f064604d40bd81810b0e045c284850d0d160784a1089ed03fe057a089c04d008e004c36b832f064605ec0c080db8b0e034e58f8116817304bc05c892e81870d841b48304817b013418e8304817304bc10f864513090296026918123e60bf48a2404f809a011c2e185bd017a04f422e804f059a17bc3328673135a045c33b93790a16140c9ca834b0c0a0b1c4f882d305c60b8405288d911d22384473887911a6235413781b306660c240698684814b011c02785bd059a170c05e813d0bde19cc4d6867706960b1c1b3804d08ba045c28182e10a164e546d681bf014a0f0c060823b017103060df8a9721890296023804f0b7a0b342e180bd027a17bc33989ad0cee0d2c163845d022e140c17080130a1604cc0df83c30c9d013e02380bd027a170c2de804f0d0219f42c789ac809f02f4023813d009a013c052850b0a120b4464f89c6814b011c05e845d026e04f413b804f817a0a8406d80bd08ba013402380130022030402781170b061644314867302ca25240be84bb1176192402d8185121a030c42f81b5014a11cc7d0404f809e07b405e80110b3a142c39583bf00c2036c3d98047017a04f441480bb25ee0a02060c94d01b602f422e8047027a0134060888102ca045c281872b128a20a464f895104da24f413c894904fa05ac2e9889d02260c3427642798d4611cc8ee426d809a170c009817702d2269c09884f082cb011c05e813d0b22271a060c0bd08ba011c2858165022e1924339404f817a1174023813d11ae013c08b85910ce6) (ReplayFast.packedGroup 6 0x43404885bd0b8205dc2c980dd13e6020c5078641014a02f4061869d027e2272061c091129102f604880d7129d02960488950810704dc048804f00b60164168808305a9025e023808f00c2056408b815701ae170c09381930252198404b81690b2603742c38a0f0501025e02785c10b7a027430e8096813b013400982770b0a1e7a04bc0d70b86198402d8013090e04dc0488061009e16f43408595141e05c416881550601024602d806101ae170c00985bd05ca025c16685ef058e19dc1a4850d0b6e05ec09381290121025e04b8060811f016c03085c30b7a023c179809c812319842fc408f80c2011c0478507022e141c14892990c9204c2047c061148e170c06b806105e6196c166805b037e0d7c32482eb05de023c05c82d11cde42ec052878921f9016e02d80610026011c28081170b1a16040c1864902fa170ca2c9299091208a426f405b8026011c0308501022e16342c081830c9205f41908569009e16f42e0858b009a12ec30e806706b2035c2e18bb128b2062202cc061009e013402380130022016428081170b1a16043f680ca80b301840278047002201642858117034e04d402d807d00264a640b0864927f1016603080d7008e170c009809100b2063c28681170262069c0c18585017a283c37285b6817b004402780cb0b8616f4117868080b301842e185bd00b2027633e8677012f0b949cf4059809e004404b8059034a032a02cc097068e0d3c02c40978122023c166805985a20162047c04d0026327c2b386fa80b3035c4a7809100c2170c02c8959131a023c095865b1306190c052408f931a170c32e81bc80b3024402780110b7a0eb40308047002606fc25e81170262069c09a808f28be060c02c852d11ae138c6344091812e024404a409780c2013c02380110196069c20b409580ce013c1a081b71531024602785bd0b82170c04885ef0cfa2bc4027804d0022327c59684bb01950246030804f008e00442868117017a069c06583411532181c2f780610b7a170c4f34061837e02540c7809100c20804033c04d0185018604a804700c2185404a818f0b3a1a5c0488095031e013c02680470b8600442de80dd00ce032c05e834109762a6430380d90b5d019e04a818f01ba004403080670122013c04b823110320ecc1398de4812f02540c780dd026e004403080670122013c0268817013a0c141b48321063e03d404b8b0d07010276008806100ce02440278361067e03d40ae88d680c30254030809c817b013c02680110b8216f40d380c501960d0425d8a990b0a1c3a04ec0470a12045c0c7804f00221a5c4f283c480c3011c04a8509022e04dc048818f01ae013c2e18013002217040df85bd00c21a5c34c89e501d60374069809d06ba0d841a2833f06822c0c124861d0d0218bc2c085f502fa505c04782bb02be3ebc2e4843a813b01342e18305017a0da4190831f0cc22c0c1be809c81a702540c780470a12045c34b80dd0122013c02680110b8216f406580e5068212ec12f858515e1024604a818f008e004c048818301a6036c08b80dd0d2d036e0c7850913d9034e0df8203002602440c1804f012a063c06b804d008e00442de80d3022e06a40d385930b1a037416383ad01b62ca440c83b312a2252449e820b0d46392a06dc04f0b8216f43098261128622044a78951127a235c4a5890d03660b6c137830e81a72c7c04a4091812a011c06d8047012a03640c78091058e271a048c011008e025406c804f0b7a063c2e1809101960d1c1a7868101a6167434b40d3808e034c04a4091808e0254048858501a502460088047012a036402785bd075a06d404840d98b020362048c36106ba004c0bd80e9012a063c06b804f008e170c2e081bf0b7a1874078827319da03cc0c8809105760f8412982490c5e17d416c86610a0a045c29682f102bd03c602785bd0b8218741b080f107a63e0a078c04f0b7a170430e83610a2203c41f085370c4a20d42fa40f186a6013c2de85c10c3a0d8419880d7009a004c00880f11ee23edc7c78f9705fa184420388bd12c2113c3b5884d2512199416640f1809e16f42e0861d07a503a604a818f0c82365407440dd81d6013c00889e50b8616f406e40eb8026277a06ec1a9034e0b1c06e40e9812a063c32092c90705025606b804f008e170c00881bf0b7a03c404a80eb069217bc16682c70cca0d9c17182e10cba08840d3811709ca059405c84fb0a062e8c033811d01d2193c0a686630225059627285c30cba199402780110b7a066c0b284fb0a062e8c033811d01d20534331940d1c8d066e02681bf1ffe3fbc7ef903b1f9e0bf44ae888311b207cc3ac4165808e170c00981e102ca05ac0cd848904d22ba40d8426980224d320d8c2690362013413e8a2f04da39c213ec04f002216f41d6915322d238e4260814d111509b613481b1145e0bf47184269809a06fc83990bd05fa4182110c2cd0b8616f44ff8ba90ced06c602681b121fd04ce156899111e9044e027940d125a24dc49482df08921152075c09501e2035c02680470b8616f4075851102d6161c08b81130cba04cc33e8ad5099a12dc05c81e11fde40ec7ff8a13204104ce0898047012a03ac2c3811702d605dc07880d7009a327c11082d703c204ca110c5c30cba0b44162850305f106f649886450149044e04a80eb0b0e05ac07880d7037e)) (q (ReplayFast.packedGroup 6 0x4aec58b4067a4b6498c14e87770f7e0772032c36b0b324ac422881f90759018e26a84d1099612842b58553022d018601793ca80b703ec9e340158022005202cc3c30aa1013e1c183e7075e1de2026cdbd00c5012e283850300c5011e31f83ff0942125c2ec837118e5004e1728a028023019c02380110096016402d846308ce01942328013011e167c02785c10b7a01341b0827f0356247430b885b00c209cc6d3404d80b2016c008804b08c6119c031862100c9011e008804b00b2016c231846700ca1194047804d008e01e436c807b04fe0a14a04407b808e013403380790db20044025805900b6118c233806300ca0bbc232808f009e17040df85bd01aa08ec041940880f30044025805900b6118c233806300ca0bbc0df826a80cf0044025805900b6118c233806300ca0bbc02781bf0c8e031a02dc09100b50186047891d03de216c0278915002601642cf8445009a17d405e85e5116e09cc487857d15c5016e02c804b00c2013c04b40138096023c02c859f009e013400885c1037e16f4052801308c6119c031806505de08041b0806704fe243c063861703561bf413985f51f063edc17e8f70802701e4025808f00b2013c2e085bd0026244c03d80ed01ce016a041c52b04c101ee03b8caf037e08f4027804d0022022c58e897700f603140b4816b12a625c4350865080f732bc047891300b2167c02781bf25ee027c0a0407987ce013c0258059012e0f9c048405b84c214ac12e401380ee012c02c859f009a011c00981bf047a046436c8b1d06460d740458a0502f5012e02c89cd03fe01644ea804d00b2167c2de804f010e170430b8613146e16b42e18011037e012c0a5929902c20bcc1b783670c920bac1728c050cfa031425b819d11ae030402d807b010608e404a8463010a01e204ac04d008e1b6408c8166810b012c02c85ad02c2170c2a5408380b2167c026804707e64ca498b8a3a80f7040402681bf00ee01b411c807b010600cc0994083820201ec02681450e9a4b1438d8795003e261c14d407b804e005c55b405b837e26bc71a404b809e17042de80870c2e012c313805b0106235a02dc0130b7a013c2e0861700b2167c97b8613069e013456683050306011c2e183b308c60f8402d807a8107013c2e085bd010e184c30b834f0096366c5668059009a011c04a846301361b6408c8de71c6e38b473480b11c3d012e02c804f0b82020c02583e108c60ecc04a404b810602140df80c1135e040401381bf135e0164026830b0bde02e402582fd21e5012e430804b110502e60df89af011e01340f984db21550216041804d00b2167c2de804f010e170430b8613146e004472680c11c6a02141d684d5096e394c3f18e62810b023c0268084812b013c2de808f009a00441d48085818238d40808e631c86387417e8d528107016404384e9014217c447388570b56215c47380590766118c46e8085010606fc2da408780b227340df8203011e013c00980110172021c06884b904c203140db8dad11ad021e0df8203011e01642cf804f009a004c008808709724b6c2f94087817206fc10180590b5a013c0ae80c1017a06dc1b79299010e118c3334087809e02f413081b7055601642cf804d25b607641b48095008e00442e081bf0b7a0f8404d86d90ffa04644af8167010e08941448866817b013c00882230be902e64ea8058811f01640278011048a023c4ea80c6813b0bf4919408f848a013c2e085bd011e029430b809c814b016400881bf08d211b40fb806305de0a3204ec08f048a01642d6859f009e013400881bf013a118c233806300ca0bbc100816306c236b414281ab0dfa1b54139827903190276027808f00b2024404bc3c108dd02464e88058811f091402c804f0b8206fc1018097013a0184052846b08c60f84047827302ba06342f188dd11ce237c00d83cb0bee3d7c392812c811f0164052846308d60914030809d037e080c2d6859f009e06ac5d4835f0bea4a64068808f10ae026c468809102810296122809700c202740df820300b216b42cf804f0702119c1d9929906be06ac1c4409d80b2013c2e085bd0149025e1228059009e17042de81af012e0274052c9cd0c2d02760268de91c4238bc0588e6c812f114c1094091809e02a444388df009638841268e2e811f09840278013002206fc0478063040603441d9885711be12e40548de8811f09840278013002206fc047820301a2215c46f84b90152062a047c05908c606fc07089e2810721ec42c804b11a101ee027804d002617042de86130c2e2b341a783051b36060c0bd809b048101864e6805880b7152c29e405980b20184023807b00b62ea4041808f022d020e2ce938b0139016e041805b0b7a170c048806100f616dc33e8059009e011c2e0861d05a2023c08b816305d6087a047c67f00c1020e030807b00b2301433f816280f7023c02c8061009e011c2e085bd02ae056408b808304c22b3403d8593069a184c14180d480f701640418acd04c2011c047806102b2045c09b809100b6035c02785c30b8216f404e86810b2a184c29682310262049c0948661141e0b4405c830100f64732041c09100b616f4023808f00c2056408b80970026020c0be8585009e170430e852d026e00441d680590492144409880670c5e17d418b86248107011c047806102b2045c04b813102ae) (q (ReplayFast.packedGroup 6 0x48c970810b091a3fa4152812104dd048e0068081225500360068097010246cc53480c3012e003480982a5010246cc05992e1021612340908272801b030c006803700ea040405e400d801a041c05980c30102048c532811302e1048e03a82410415003601980c3020201d40df8075048200340a081fe801b1c6c3a6800d0e8e4b842469281096e0a940c28122837f030c04081bf203506e606e8df08187030c04082228187030c00a836b0371066e06e8df482af020427a414f94d23fe2061c1570103078c06181e10402070c059869b020e02040cd82a501164b94246879515a60e0a040c201014202040a7879503964b92100c4c1006610248fb862b0f72072c11741e1816602840e181e30186041c34d812b03c2066c13f802104610786095803301f2053c0f081f300ea07fc01080bc825700cc095828d00ea093c1008140851b4dc488b91390f5a021417f412b806603e40f08075049e080409541e180664dc488b82a50f5a0ce420182fe818707840f180c30385076693484388187130401980f927aa442401080c2829f130c28b814f03b1078601981e3038603e49ea8021221201d456d871b23f24924341828d03c2123ca24428d832645ca141c7bb0503492ca2341c3816603740e1801b0221070e14181e30342041414081f303850a0614080b285070a0c059428980520442141c015007a058a140c0dd022109fe89a84c7227109f62638f1a84f301d413bc06f1d9d09ce06e8e4c84df0374715426da6b24d0a095c12b0e2906160c286692631099600d81f3020a0992135c10500f109a639281cb28f5070e26081c30e4909969318777248d097608184c100f10966014807524c61ddc0f981e884a710241278bd482fb14cc0d3817c849303fc7fa424183e61c9204fc1ed013d08ee12c80d48473008479a423180ea06fa117d22925c9088e0858156816705ec60581bd01650886202841109de153210fcf9b14d23cd20e1d2470c561ddc1e68bd2816705ec0d08c0b02020934038802f24c61ddc9a881c30165084e25092e083c7025c3cc41c38386078a105ce5301d64642100c1d10d51066e0cd902883ff401c6fa81ef205107e68a6801122dd07de7d384c71f5507be2e780c083c345348b791710b9e4f320ecd34f0ef5071e2078a208023173c00840bd8e2a47e405e81e8837f0a94a3d41bd83a207343d141b98b9645c20d7c5c71ee506ae2e485cb238d025e04b810b0526025a023c63f0a6a17643ae804707c9025e0d58097212d06ae04b853b26ae4e140d584f4827b04049fa4047808e0fd41c1813d090506ae08581b8812f0f2404b416f897e0e4204bc5d902de06bc04b8c0b26ae054c29d8401020606f40d581bf006e007426083e917aa203c3ce824f033a0a6c9d093fa83573a9c838824f035506f620081bd037f066475941bd880200dc0e3409782de3abc0b78f4726ae100404b81af02de09340d58d3b037a07642ec90b1037e42b20dec24d270a4d5c22d83870be211042c781bd03b308ac08741bd8a761764858863b0d860bdc16e41aba0de05b49b98780812f05bc752816f035e00dc9ab84011e7a414c0358105037a00740d593a309824cfc04b9338837b4d5c2008a4c835f05bc0ec81af28063aa40a9806d2102419c12781e1063506be0b781031d5e076429d816f1e8e09340d7842720fe1e0c0b641af83b205bc9ab824d037a06bc32a81e1940e51ba0dec24d00da4d5c200853b26ba1e1c0b6907f02ba09340178b9527e606f20ecd05b02df4d5c0b78c0b034a040c01b8401003e071e0368a4c82df05bca0181628333093c0cc416f820605bc0d241bf81ce0cda0ccc4c117a905be00f8c0b02de05ea0aed38526ae10940cc83f508b614ec2ec87eb010e0e0c2dd826302ba31ca0dec071005e093439b41b780e218220dad3ff20f906ce28f8dc900323a2a0d8cea5002e38020d7c01d1f9106ae752801d1f7d06a601b92590f6906962e48f14834317248b6419b898e40b20c9c4c722dd063e3dd924b00f506362e5913680f701ec23c418b8b923e02023c3f10aba14d402341898ba203920bdc5c91f4905de00f816e82e3172c2e491a682df08949a8416980b20e020b2c79d25c902be0179351038e02ba09cc1650271059e01780ae82732e9c1fb813904c905965d3882b04ca364c25541638b92466a0afc2c30b31057637f835d068a4d020acc6f118e5055e2e4916482ab12841144135a85604d45ee414ba3f2510a0a2c0750283093c18d413f8a120f1209bc4b3040a0e141d783e7241d04d625b829e8267102492a848d0e2d04c61e285090cb5028e0518c8b059d04b62618a6e82574cf48fc81c7288504a603a8631033d049e66f88268023004467c411d802215c208cc01108b1044e0088dc281ef00446dd40f5802217ea078c01127b103b6008816e81d7004452c40e980224862073c0111ab9039600892b681c300446e040dd8022481a06dc01103410366008880a81af00441cc40d380221712068c1032891030e03a8078818300ec1a1406380c6019205ec1cb24b502e636f84fe814b17fc3b9409f875e4ff204bc48d15ae1ee204ac5591a81017e15c820500be282a048c63509662ee2047c4c1041102162e883bb00760212045c4c106ad021e2e8800f010b0eac19e84d702f1020e92980f700f74aec9274079881a) (ReplayFast.packedGroup 6 0x70c18d40638402018c008908a80c706dc032831307ea0a34006806280cb06dc00680650022003408581bf035506de10081b70022410a0dbc1b7024a43c4146c57906260fdc02383f5019e0a3413989bb06fa14a20dbc12506260fdc1fa80470cca018e1598063094233f41dc82ec824b004486e40db85fa06da052c2a7003200746e94043876e1592008c0430022029406d812514d20aa61548019003a3732154cdef002e3a42091c1231bde006c7e041238042048a052c011008618fc06d812514d206cc002800102164b8429c9281092e2eac26883b707020294544943f06562a0a153ce9b002e37da0a8ce8d002e37b2092c03b0ada0eec1148497009a2cd424b863f02a203cc5d5836f051604943b641b38366147c00d80211b8d036e021863f02164b8429c928101b6125c5d5839d0ac908e6154904c845b3ef41538fde83f309341aa41c3800a00040d7810e8087010c032c5d109aa019431e810b1ab2121c291852d092e070c2fc83b7137610c437e937906be1a620f1c7df035f0874a1f417385fa0d52021c1730086004400280030002078c1558f7f287e08740d781f90fbd078e0218f5a82e7010c00881730ada08e47a34173808600440b982c5032b06546ec80211bad065600d80191e5505ce0b9801b003e37120b9cdd9002e39ca021c17300860aac15d4173808606540b9803b0022001400083bb045215b45358497009a066e1ed943e82e706540218011000a00040b982ab287e087408791410b8e451a0b9c195008600440588173055638ac00c82c5254905ce00881e302e501a631c84a1021601a20b9c19b02e5078e00880170032066c74b4195832a00ec1dd80c1045229ac2dd84a3092e013423381e2832b00440528195003238720cac2c51fb105ce6fa801d1b9d02960088ebf002e3872021c011045a05cc3b8800300020a4c05290b9081e095c91d87770e72486c05a81c700860f9c5358e14814b036c01d8195014a0b14163ce1300323f42052c195058a3f2400c80a51c1d0b162518a49265209bc98d8556832b042c0d984a3149200542ab83a303290a4e00281cd03a620843bd4173a08e004400d80db00760dac0b9422d80220a4c11642319d72005c70a422d845a0b1411885cf032a3f2400c8aec858b042c2e78015007606540d94293845a0aca118c5cf00760eec22883a907c610c20b9c5cb1c45053e91b8fa48023053c162801100ea3d92016c7770f0e4e92008c2c5005a00440a781730ba200cc14980f901f608c479742c5805a00440a781730ba2018c162429380c60a4a0b9c14f1efe0b1c0a78011005a05cc16242c7805a053c00882ab1efe0b160c58075035d0aae31c92b10942018c12092e30d6e120c66082ec83f30bf47d641af835e3dba0b9d2b10942018c1c192e308c60e6c2d8415583ba2be40ef414f805a05540088173020203ec0a7417380e600bc1c384e100c21ddc0b981f885470a8489e419b854606520b9d25b0e3a07a20aac173058a00b40aa801103360aac07c80fb1ab2144416382311ff90aae039802f052505561628173055605540164173805a01cca3d829d02e60042169d3511b56059a168c1dd2896077a162c22d055700b400882ab057749048b642ab80e6062ea00947a802300b40c5800d05563cfc008802d031600341558f4b028a3cf2155c011005a062c0068073055641c415d8a691f810aae039800d02020c6c03082c4802300440c541bf8942018ca1581bf05550aee07d806083170aec0c5819b8ba21354032418b85a2066c0c58f3e83370b4415d802d05a60556039863922de45cc8ba840f04ae05542a58bf91c6a066c7fc42d3857608b631c85cf06d6114411642d185760b447a38639005a05542a58de526622bcc79a42d1805a0e1c16982d525160b440da42d580e609a2169c06305750b4685580a5881e095c052923a859342ac852828f20b50b1e5de8a1e858b093482f42bb857600b2161c2b321510aee0198c0b056601d4836810106364efc1268f50856717242e591e0855b01bc03980751ced08b611681e28557132c17642a38b76152a0cac0c1032900b601682a30b76152c0c242a3805a03040c28195894629240ca92e30aa6182c2ab42a18b8e44da14fc5c723dd00b60168f5a852718f426a85d1052614443d78483001e2e8c24d8a630bf10a4e39087cd09aa30bc1e8840107ce26ec1c2837f243a0edc2ee402d805a0a4a148c79b0f0e0a42149c0730e421f3414990ef00c64ac42e783e7038e43b2149c5c721d50a4617e8bda812b03ec04a428d874a10620cac5a5032905c6081817082af040c0ab415d874a057213fc10326fd09ce2e8847e8123017c048426f820e294a136c3f1070909062b185a2846318f453a405f80be5012117c5370949088e1fa8384841717441fe420185920c4a006c1c10019078e08581e283c307848234185820206120c6c18d20b507fe416904683c726dc2918baa83c3172c87741bf821606fa0cac10b032a0faa0e1c1170216148c2428561151106fe291849c83373fcc401418581f63f520b8c4c302af000451c83571a160454960414188421ff2091c0191c05048638b848d267102ce007826c81031ee4900874d08bd0036006801b0042020405984f5024229a40cd4121821613d2061c2b3142d00360068a6902ad003600680c30166))))) (q (q (q (ReplayFast.packedGroup 6 0x7e67df80191c01052e1e3813301123f0c833908720f6415428c82fd05ce12342479083070a0f9c60f920905ca4212079c061026607e48298e03018340fc03a80290e2a26bc0a540618026018416480c101e6048c0ca830f06020c760588c0a81e7012c83e40c181e60c7405bc3bb018208a406780b6863b0c7484340f382460c3c18080f3051e00f482a42c9a0f23f1404380191c0d03ce0d9811d01b73f0c00c8e0480c304cc009832101b60ca4030804b8076033c1dd811d07060e04025804d01e613e414585070ed90186099806120a6380c81f8f3f135e059a030c061059240f2030c3231ea2414403880608653419c843905520824edc7a040dba0f2415c8348f43212a021c06d80251c0d0c8e7a38e0b004a036a190c32120ae41a484a828f20850c860098323001e42ac18e811d019e0c841dd80c1045202de2dc80b68647004c06e90ab063a00f408e83218642009c0198dfe864304cc836832118160a3c7518dff061a4122190c2fd18150c768339055051e410218bc2fd20fe0c34754430f861e3852180c44d1f790bbe00b8eaa84d701ac18e4267891a0dea129c4bf04d508ce12692d683f30b248234135820604048354133860a41ac07f8fc08027004c85240a38982040c28c80a28027004c836411b8f7a1f342934093a3fe1f1c0494115897e04ca027c1030631004e82d832100ea102418b8301070e042c17780f704ce00d40278135046609840fc824f17020a3c5c38253081203f4191811b023e04545548ba10026296a0fcc2331e7607e419542ef821601d401a804f05de3ef414782538652094a177c075006a04d407e8323003237fc708860105dd0cae12a8b80865312dc9408fd286471024189404f8946013c1c24321862e11c41809043051e0bbc84a936f0eea29a429c92291f8a2f749c69090863f02c484a431d802e2b8218bc301062e422482290590812093c1778c310eee0ebc90d8c651ac10c5e180831720ae40f401b8409020a130418c933f262601bc40780810a223a940ce8fbf2746505218dc06f1d490c5e082831700ea00d418c4317862e04141809043049e13040f582ef1b5e47e47a18433007203647e24317820a0c5c03a84b10633130409943178602422a189c075144e322c3da412180ea10242608120861f00647e9430d80da0c2400b92648617129c2568263083a14bc9d3430980da4daa183c01700f312fc03c4301a14a0c040ff430581fa04147e342a780da00741534301812e42ac836828f18150be607e8037173e130404042f1821614dc5ee42ef849e47d216fc5c720c10b6621686f6854f49940b64293880231d20ebcba710560ebc0eb427f81fe007403c41ef833e14640f2c48d03c907a62e491e283cb4a841c241b5898602520cdc06f00ea3a3a0bcd09d213104ae01284e0817b0a4c05e40b384c64302049c075143e103c12a93f71585021e044808722b502260438093016604ac06085cf07760e0c246808502f245cc044916e82f301d406085cf07760e041f3801122ce0b640bc8f7c8257021c88440b38126004404380850182173c8b1906d22e645bc006827f22e9024e8658087807602cc04383bb07060e042ae809302560414075810700960bbc17c819a8113093c044419b8066066a095c0112365034617e8062810f02cc8458093077602cc008812b01d603e41c18087091a0b7c3d38b650f36492c06891c0825702cc89140cb849e04140f240b3825603042e783bb07060e042ae83e7091a00440428093007606d406580b305d206bc1268fa683cb32b40f240cb8182173c1dd8383070215741f3848d0022021401d81ef03d202ce57e80d91a2e0bbc05980cb09f22ba428383a70eda10040f6877b0eee486c92583cf01a20a9a0f7d3af228507a608283bb07020f9c1c1848d010a00cca1f83db14ba07b40f487772436492c0e380d11ee906d609580c10b9e00440498101036a07bc0bcc0c10b9e0eec1c183810aba0f9c008808500762bf406c8d1705de02cc06585df09f205e428383a70eda10040f68d61245e1f120f7c033287e0874354810f049e3e7a0dac011225504ae1798093181607bc1dd803b05e20eec01d838701820e0c2468015036a0b242e4812b23bd06d61c3800d036a3d1c54a808885ff093c7d342f181b200541c083830166157417842f981660ffa179c0110581012e02580e0858313d484b409385e607fc01d83bb07060e042ae809305e1032e25382630582069c1d380cb0cf6097c1ae8341150205fa049c3bb0706123404283810076080497480e10126077c14e833921e101361dd803b0a86129c026846701e60dbc14587dd0ed90bce00890e285e30ffc177c5ad08ce0382175c2fd03c50ba612781ae838700bc96a81c30e3d0b969cd87c885c73a9473992fd1d650b8600883ad018a069ca1d42df801a470a16ec02f27661c7492d41e38066078a16cc1c7005e486c01642d7801a425a16ac79d24c24eb40f442c580ea06fa155c2b31f910a9e03a806f1dad0a36037818a84730acc116d0a30b8e429a100ca5721d507e611682a5047106be0808033035d014e10e8052835f06bc354411385664a9a008c1130021050601e8140837f0a84899401184020042031c02f03f1004603180111f2506de00b818a824b46fc2e391ba80c7018c00881252246456c032c24d00e2) (ReplayFast.packedGroup 6 0x1f3a0bcc091053e05e410287a1075e0f9c09a804521324174846906f0a3201d468e828f059e12dc856875320fd05e614f827302f206341be82a120f2188c83642a180ea028c83e429fa166024604882a102da0ae418f829f05e700e406c429f82da08c414f92410202325c17981bf05fa32a49f385c723cd0bce0df8d570a220bf42e387cf05e50c7e0b69236861f130493642f3a23a391c17e8033051e0c348d5841f1ded0bbe00b832e85db077c0ee82d10aee0602170ce851cee0b7e17e93e682db017c0b642d580de1ba215ccc9705720a7c65482c5824a0b1405142c982020baa163c10505d50ae61189236854309cc15082390f420fd410284b3008a41f400980f1085e0dec19282ed0d1e2ca2150c2730472080c160908b040a0ebc28c82cf20f909ce0228231807a0362048c0a1008a024411882a100be09ca132c5c704c90a860b682738b8e4904132cc971952020c8f642318142011411882650a8606fa132c0a1008a08c40df816da2be50140b682851521096688482d52255095e12b8381070a12bc02c425787ea0fc402c87d68443088409dc7770f3604ea048c0a1008a024411882a080bb005c02e4231805e01c4126927f053e490417e824d005e08c41aa4233849a00bc08d92610e46079c6d58d2a8463041464b422d83be077410e81ed0f45012e05b804a844700f41704203864642aa0e3c35b15d906c619f82c6833f033c139419580e20d12030c01300c105b615c8a0a81130f1c04441678936088a0afc01f04b104de0158264826715541d5408182020202091c1050e2101167a3815f008a04dc179907a808b01140ff40f38f56067a022c13720fa048c02280b581e64292022c133024608b404b8087046600bc3d083e7214a095c845840f038e059c3e2873523f202d49868045032a38020b3c0970f420f9c119802f038e1f3406187230e4204140b640b98172021a099c123045a04cc0b380f30666417c058907082cf1e842a1810320b6059c84583f706fd059e85593b705be059a099c3c7024608b4043813304060d0c06183c7010e06c2101c3c7063d04ce1e3822d0246021c130815f020a04cc83b8e03280e41c43d082050a3226bc207846304062c0421f8afe83f31c843e687e103dd048e2e7822d01ea08b409b8123074a415c84a9069010e04149db82ef01860b22091c23102be04cc1d2808706d2048c18780b103f10da61d2831f846600bc39087e10f9a0c7c28c90aa863f29041e84231845a0da41d28087018606c618f81b1016208c21b4c3a5045a08cc01787a107ce040c39087cd06fa0f42061c0c301b10d9691692e4863f0de470142df935e380a0b6cea720de414ca03816c84db0fdc12883811056035c2468d4918e904de0af909703fe08b40af826d05be0c7c039840b006204dc099431f84ce42a216fc15f045a09b416f80130baa039c11642df80e6102c018813702660b7a18ec07306e90b7e0398375215509b61368097211509b6836831d2155088626081050f76492c99f8b9f1a16088423e423380e201cc82b415f802241f400982330bae09b404b85352092057c966426d802608cc2eb822d01a718e4250815f01a609b41118365064a142467e4233802641b411984c705be0c7c82142df85be41241b492cc8467422c1c883951816102c1194395a07a413c004904887230e4418f82df872a41741b482de872b0da405892a6872340f4821904f20a2102c17e8ab4863f0c7c82b438987ce26fa1bfce0b002e3aba1bed0ab0a32422a1bdc5d718ba0f8424983f1099d04b6081812c86f3005c753437588160dd2133c40b0062099a1bac4c11461099e25f826724a90dc619490b086df1724813436b83a60744575832281274a4404942b782060ada1afc7bd0fc20d7a124c24922b10da608584d286c701ac76543618e2a0e7c90087c70a4d0d6e2e5835a86bf4d2495d8478827316e409c435b8b92399a061c4b3040a4ca4061826e86b3172c034919e86a71e1c3cd835286af008400d8df086a70a640e7821886a3498c96f879b288107960f2819e869f1284415434b87ee14dc117855b0aea31d21a4c50b07890d1603a8e7c868703cc225834285df0bbc703434381e63f321a0c0fd020a401218dc07506350cfe010801b1bf50cf600891168677004c84043398042006c6f9433780ea1e62199c0f321710cc63ca879b24020a02197c06d04b90cb603a80a284bb00d412e432b8b9646ba194c2fd06190c8e2e491e4864303ec013814d09010b8e02d82a5258a0ef215bc10101f63fda13ac14d14ed051607f84c10a490186030908082570adc33040f38be20182060d25100b502e601d811c815b130c05c407d80fa50ea030c01300c2004483e406180c2030405680f3010d030660580c1028a04cc0958dd9032b4bf4706412b825600640ca92fd1f9509ae94d8384825701d47a3840f02560954012878704d61c5451382750e6a0f9c10e932b019a0c8404d82e28643009412a826b113d0516030908b01e7025c82340c1815a04cc030940301e6380c0919053018241a2079ce0b20b602b40309403211603cc0a2904685cf050c0a5c26305c901860308011015903ce00c8fc8815b004c83e4061802601840a580f302460c3c0d980db05e614640fc82fd05ce307c24682c705ca02b40ca42e587064b8c86081431715)) (q (ReplayFast.packedGroup 6 0x6940cd41c58c32096c11d41a58232364c0d2806b1d9d069601f911722563fa47b6830b07060ebc17c419b826200fc09f8145828a062a0cac03f027e0514023818b007e06940cd806f1d920654766413f808e00fc09f81998032005c74b404789424ac41c1804708c60ffc2d283c4827f04fc2ec818b00e201b40c385d90c6e00a401f93570a760664332943f1a364d7c0e282f706aa0a6c12787951dea132402841c58d8607140bf4199a6ae100413e8f171e120664778413f8052087c0c54131807e04c409f81458032005c747413f828a09cc31c84a125620e0c1f8813f039109ce0988247a256445c10cc2830275072612089ea828b01a4098803f031606940cd806f1db23b2476685190289056e0ef815b03b904c60e4863909424ac41c1824108c604c20e4c03f0432091c0018019002e0722123c2d3031601b4113824704c909be1708e8884cb04ec3dd924b288e3c4c1478f0c848f03c4118823f9d0e020c73f42318bae061c1f883f51aae10bc298854f04c62c7c192837a844f01b477842198c8200a401f8219043e062c00c80171d423a54749829102ee146490d9274843f00fc03a806d1dda3a4c77e808189820204140813a843300fc15c818b0032005c74c420b807e03e41c682b6841300640c54205807e062c00c81c985d63a820dbc2fd0323064430d41af80da062a0bec0f9071a05f20d2c03f2242444c7f28195898204ec3a7805a83232c4c96f417d820a03f47f34179806648ca0bbc51900ea0bf4082821925ce27843c38785249620c402f8a6f0d4e152427385e9062a1c9c367415f8a3201d408282fd05324b9c3cd8797243647fc417829f27720db43538447048e0fba0adc285047e0d9c103410da21e131c8864065832a0ab202fc10508f5015601180291c7e39142218e40807f01545348055001a017c022823100be00fc02a800d20f9017e02a806500be0aea032c10d0462043402a80650caa4d5a032c05500be0434043815b00860dcc0df810107f250fc092936300ca06bc11382fe82b704040ad810d065e021c0e18de51d0200a400b806682b7015402f810d010e0ab40ad810515cd056e7b68e2b05423b3a086c05500be00fc0484109992e4742048cca9233500fe048803f00aa0034836409180aa017c15d803f807e024402a8387020e03740c8817d01ca0ddc1378349070503961fd8a78812301540068091096608143d0805f08c6025c00986710baa039ca16409180aa024416b803f00aa00340488013012e041c06e84c721160c6c01b82c306fe094a05fc06d036d024602a8037007e024406c81070a7617649c29357199a0fd4200842d017e1074547837703060ebc0ad810105ee0c0c0bb4091807e041c06e809123660404084813a8123043401f80d9020e00dc02a863b098e057c29d938526ae03940488d9307ea100405f841d06ee2a3c0808c730306056c1d786ef05ee05de165838f053a4db20afc15f15ce05dc03a806d1df905de8d982c723a5057e01f810701ba05dc1c3815f00ea01bc76a85c71da1057e0af85c7224e01b47814177820a00fc08380dd006e05dc0bc82c7034a171c79382ef1cd5069678f82ef1cc905e618c82a282ef00fc08380dd070e057c89185c71e060bbc728410d870e020c13291e2821304242e38f0f05aa395a084cf0b05aa395201fc055001a011402f803f0575017e31b805e807f015408681a50212041c02a800d008a0e1c0df81790a7617649c2801507e24d5c1fa81c902ee00fa0e4c24d00aa00340228037070e1104116858f053a0ad435e82f70529069602a84c7070e06940bc8f6d024a3e9c12781c91f4906969c283f1012211049ab4179837e049408d926125a9017e259805f177105de12b852f0b3e166c02f842b0de216fc6394109801a011410f80831f55024631d859b0a5e1bb46394055812229240bc84a30706118c2518109002a09bc02a817681db00fc07641798122128c1c18a4908c615141048011034a05e2104c27b012105e65878a4908c605e20d2cb0d286e0ffa0bcca49199216820bbc01106922c3a0afd15d238e393c8c4810509820c7a0a0c2090f72072c4064137828600f42e8820b0282045a048c13703820244139413798160ccc0d2817923a204dc19184b310560bcc8b68fa502ee3c5209bc179066647440d2815f056612cc415916d2336396c78a806d026d0696605815f02f2080c0d0816305821e641b5810505fa00dc03a835082f73eb417e8f7e82bf302c0af823102f20cfc19187a10a860f9c27a85c9034206940bd8e5b020a2f7a0bbc10502ed0cfe1fb87a10565057e605817902be13d2197c2310329057e197808702f20ccc0d08799034a396c082815e866717240bc432f81860c8e1598178863f01443ca87d9052e19345af430f97c2443216ec075058f00dc01684090f76486c588404f80ea00dc051804f22fd0b168e180d11f25079628c82912436492c0f2427382da06fc1628273233605b48f282bb23a2040401b82c71e2a01b417542c787ee0c3a162c16d04e606fc8f282c5236a459403a82c8858b0b148c4914f00ea0b1a15cc06d00ea3c020f1c10103c509ce0b691e5046209ca156c2ad06c63da2150c01705b90a7e28c920884e747440df82bb020a0bf40318fa482f301140488179046241b4859909920ba41fc17e80130716) (q (ReplayFast.packedGroup 6 0x4be06f8039086e04ba098c68d1b6d04a604091b2824f0014032c12500ca4422092c069012102ee0858537055e1212048c1bf0262049409482bb000a024407e803f07ee20ac3ed8187026e177c09f85a70ac231d43e1813b08524e0405d8127005205fc17b8355049e467209dc441035a127a094c125057600140488037007e04a43dd813a82530fdc5d38187075e04fc149838e824b0aec002834b012100b6209802c812302440df40a59c6a02948b141099cc2131c72e40a5814a45d204fd1f9240200dc1c7809f246902460928193010e0244119814f007e02240b382bb032600e406f884709f20ebc09482f90211064e15d803f024e04a40bec075041105ce03a818a82cf059c0088091046603dc0a741678262059c0938075253a49aa0b3c2bb007e059c03a82c9205d059e03a820901fa01d40b385c705d639c20b3c07505d639a2044c089000a4422044c089000a456a044c1670112011a0b3c065008e00148a6823301ee3dfa0a2c0fd04910156014803700aa392209fc3d9198204de1358380826700dc51f4131807e04a2052c029014904a681385c72055049e72f85c71cb5014e3a4873100a5047e051913a814b03fc03a801923aa029208dc1df0aee077208cc2d1064e514208bc16b0191043612d84370df2186206ac0d50486513a032c00500ca3b8401f801d1ff101960028ee1007e001403282b700da453401b9263005a458c03c9173057603c48b740a582521f3424692eb053d01960328005033609748b14065a29a0016023803f014a0014767800500ca00fc00e8fe880df0e141c183c30a9d019601f800500ca04641234065800a00fc037806501fa05f4952406580ca445c66f8f6d0236448a037c047000a03dc086818b02761eec92594471d9a01bc890410d9d920a348894005808e00fc00280a5802201ee0258086800b011c03d810d014a00140018001007e4e149ab853b07e20fd4a1f821d1a361f7c17b817f0302164400781170d6a211a087c005000250fc10e946e821b02940028003000201ec023803f021a078c09d943f05ee0bec3dd874f2436492c10e944728de043c127811f09921c645db8149075e11240ce844f0afa0e043b483e71a361f540bf8da90829047e01f811f01ee07da08fc11f003a408c263901e823f3c442638f0c821b0014000810d01ee50fc5468f8a821b0014000803f287e0874a37810f049e047c263810d024e400c8028f31201200e42214127803a05c4777411f9dea0074805410d9df2007480740a5824e01ec01f935702321004052818b00da04ec3dd933f1e110296113818a80f7043403d8047007e04641e3803f02620294099811f204a338c67282211e71043603d8047007e04c40528133026e007408641379e0e08cc744413381ee037408f82192731047e00e812b1e25017e00e815f0a32047c02f4131807e0294808801d1df50296002800305d501ee080804705a6049c0c5806d00f6029413780f704c9029677d828f1de901ee036813100f608c417880a4826303c403d4127808e062c0038127043d04ae2608156824f03dc0324047808e38d40238e2b008e373c0d7801d007e37d208cc2f102160462040c037010101f68cc91db05ba46e2023c04700fa0aea052c23f1cf501f602381bf014a01f2069c40901a6049a08cc1670a6e0bb415f93150afe0602086cf3904664062069c3e703510296036807b8d563c52023c03f008e004415b80a52212029403d804701a601c403a806d1cf2500c76e40d3814a011c03d8d5b005200fc15480bfa4c600b48b740a5808e01ec06980a5017e04640ae935707420052069c07d00e201d40368eff28063a0203ec03f0332062a03dc047002200fc15b804700f601f488440ada22207bc882407d808e01ec008807d00e201d40368eeb1dba3b7c73c83a5021a3b940568ee880fb011c03d803f055200a4931802d00fa0e948b7407d8052011c03d803f0552498c01682d30256034c03e8011026101f6008803f007a04cc2e7843500fa1d4a099c0111ffa0c448b3412b802204ac098cf871efa07e47bd412b8ba2297c31a803d026e050c2568133070a176c7a68241086a1d4c32d812b18fa19b40e240d38022460c8b081f922d501ee03d80d31d9d0436214819f01d1034e06983a5014a033c0088029007e01ac086943f1a1e04c47bb8f2d1ed606d47b84131874a00f42148c33018e0d34290410d80d63db421480e9033e44e2069c0a5017f09dc89140a5807e051203dc02900f60e9405f80a505a6043474480d31d090436067803d085204341aa82fd1e39043612280c71a1e50fa052c029007e00640528ea101a7093c0b9407b817e081403a8efe808f082c023405d807e0ada023c131221204c40d28131007e0aa402e804701a600a48b1803f0552453439087e10f7a01ec01f82a924c600b402382d3032607240a9917c81a700a40698ec72206442c883910500de0fb403c81270219034e0cd802924c600b40c98195027e453202ec131221204c402e80d3034b01b477040d3807e0aa4169802924c600b40d285d701e2034c11881c99ef23df403c8f84834b3b948a882f105de459a0cdc0752705065676d8edf00f23ba202ec069026201747758edb1dbe0cb476e405d805204c402e813f85de458a02ed1572296453c02e9148826304c4023813f032a) (ReplayFast.packedGroup 6 0x18349b4406b815e01f42e6810300d6054c7a9406b806201ac86383071c2d02ce03a810503c900e605b807d219604142e685cf21e2435c1338f5b007203647ec803502e2080403c80b304f102de03e90cb0b9a02bc08290f11c3a12fc015835f0ea208040b6805b1fb102be2e790d6815b00947ab40a582da080203ec07d21c5028e3f18062813f001483e800d2345026e00290a7001a47ba04cd21b24960292048c0711ad502260738238810700146054081874a02dc72e407d800a0b02017c02f24f901de0dc8f3080cb06f40574063834200b202ace0900323f1a027cfd1003a3ada016d06d000b0244027800500aa4424016834f013e01cc88b4055800a013c0488073009e00141e4812500aa018c032822d049a0a7405891d7005e0d92032c05500ca05ec0808f8b27ce3e9a032c04f000a01f4027800507920014027809100ee0154048804f000a00fc092810100c60194014882b174e179c25683c5083a03940718c7502d60324122835505fa40bc8d1808123ad01f601e811c80c7013c3ed800480ab00b40278005012200fc4158ba7069e12341d7917322c63fe407f816f00e64532016c055010a00fc0168fe9007e013c002809101e200b40928ff92052401c80d824f006e04141aa82fd079240ba016c02d222e04948958081221100b602780050792018c07e804f012203c40028055174e01dc1d7807d005a468c0688f8a805b00dc9f3817b00e200b203ed1eb01a23e9a031d14d009e0244078916f049e00148b6805507ee20ac5d38063095a01dc2f683af06ba09847bf82bd0db217ac2f08bb480ef0fdc41584ad05b205a202ac04f0122001402a807390562e9c12880cf01ae1bdc13140659c8638ac72e82df1cc50156027809100aa00141fb8ba70bce0f14934846b07be03b404c4055809e001402a8a7d03b6081c14583f701350156027800507920014027809100ba0ac4121863502720fdc4158ba70bce12b432b83c5083a015407280e3022e0f7a023c2630649001600280650122013c023804d94d608a405b804c80cf098c037404f809e00fc809804f007e3fa403e8091009e019c04480771ab600fc0398075019640a203bc03f1fd201cc03b803f010640ba039c01100e5020e04886410382057c589817680fb019c092807d009e00fc803804f007e020c0b98fe88107020c027803f00063fa481682dd2052131c051902e80fb013c039c03f2035019e027805f807e3fe2027c05f224601cc03e804f00ce010c01f801100be05140438091015a356c8de91b3049e16cc26181ea815b01cc3328067007e013c008805f028a021c7268029287e08dc9b182c5015a46f414791c2815b00f400885cf086a1d4c111943b050e04340d38581278101f602f915a80e70244027805f00ce010c03982e7238101ce02f912300be013c01f8011028a01cc1698f9280e7017c02780870032393202fc07d00be013c04380ad00e601d400380fd0022024401f8e2b22563db40a6804325d2058417382cd2272096426187e108fa29dc1e681bb14e502b602f804f010e08240088e5301fa062c7158171021e0bac12781091cc501f6002805f809e0044033808700be02b471a9163062245ca02fc09100be01d4039807c80bf00fc00882b700be38d4014801122c602440fc91752212356c05f407d9eca050c021814a80cf013c043804680ab0d1c5dd404f809e01548c3405d8c6a077c098815480ab017402a406383fa090c9ce80d480bb0244034804f025101568ad804f80c6445c027805d00c60ba48ce404f80c6445c048812700ba018c07e8075009e02cc0e18f8a809f01d4027805d00c6024407085d501ce03f402a807d00cd018e031805d009e0384069409fa272020c895406381e60174093804f01c203dc031823305ba02047cf4063812207f406f803900c6091404f8401018a0d34121944f04bd03de04885d50166039c1198fab01063e6a079c04f00ba038403a803701fa03cc00c806681e70b7408480831ca50386109809080bb01748a6409f80ea027c3c087c50496165c1e7405d81f6017488482331efd0176093809100ba02cc88482dd22dd018e01c80df03b2488202ec127009e442401b82dd00be0c4c200916f00ea00dc02f805d00c6076a02ec09100ea00dc93187870e421f3410e824b25be091417b805d0bfa018e0f6871080bf006471a405d846a0f5c12185110de6482430c83e70bd9013e02e805f009e03f40929117234601d417e82912436492c03180a581e60a7a031c0631f11017e093805d009e024403480a50166445c01980750316468c03a80fd03820bf414883552496093c02f9194814b017402791170066468c03a80fd036e01f600c8e4280bb0174027812501fa01f4895913b063a3db203ec0750466062c03e80811f4501f603a80fd03820a44925805f1f35017605280f7009e034c0488127014a03dc02780b300ba020403e40a5809e0494052804f01a7020489540a582fa38ac731805d80ea03f4175404fa29a049402e8127009e049405280ad006e024439080d30f7a1f342938f7f016645ba052c0a5015b01d488440a5806e1c843e687e122c60294056404f824e00640928e3501c2047c027830f2221047e88382dd22cd038609280030122458c08f80b38072037c423812f01c20f040598058823f047c119832d1f0d)))) (q (q (ReplayFast.packedGroup 6 0x14c072833a80bf006c069806b000a017c034803f00ee01140098027083e06cc077818d05fa044a03bc0d3007e01a402f800505560086010826880bf034c00d80050202000c034803f0a6e02ec01984b70b9602ac7d48027055628bc0e34033808a355c009401b8106004486b809b010600cc054801b001a004402f80690655017e0028101277e037200dc00d0022006c010803f00ee017c80840a9800a020c0088045004e02b4054808e815b00440028083013641e403a80330202498c9df879b015a4e340548fc2815b001400880ad001a01a484140ad802201a48d7409b867a020e04d90c50106026e05680d300d200d40028101013601140138e0a813706ac2e5809b00ea0bf406a93be815b01a407380cf03c200d4041807501d202b406b803f1f9103a603a80d7008633fc67d80c7007e3f3a063c0350032031c5f940d7806a006c0f985cb04d21eb403a80d681cf00d402390dd00d2422c0f985cb0f5a00fc80b40e58bae10bc5d740a988e200fc05440d7807e035a071c0c31df5037600890790b9601a48c540db80220d62066cec301863f72065c0a51fb503060528fd8816f012c10040b580460052004c009019501de00480768127002404940b1801203aa00ac009002902be0048180814309fc7ec409782021d2a033c06b00cd025609e806280ab0ce402a408f86ae036a046d3b700c501ee014809680bf02c40314053851e018a025c069016d011e00290dc80870284022402780120372007c0e90013017c0258009008e0334070800f01f243c40428e1d004e01ec86e90c5016601d48798107098e3f6487590ed00323fcc029839f0f0e3d6c02187330f8e3afc41c83ed0456023203dc0470012012c87880851c3a017c07080f9031209448798ebf015e431202fc04703fd012e0258047019a11c400790f300be437487584912189017e0ae8008809703342618009008e041c7ec804b010e437470e80c10259012e02380cd0986041c7ec800908e20e9402590ed012a3872004c0470012435a023c047000a00240b1907c808f011c03d80e300be044203dc05f008e00fc019800501f2011405a8e0b074a1d4c0a6801920b6422c25b807524b9011e00280471561017e0668471007e01ea004c00901c2001406684c1006a03e401f805f091a0e0c1d782f9011e4b3c167864f0f721504020874d2452051c14b82db0c9a13ca004c0cd001243740ff820102da00d407084c124da0fdc7ec8ebf04fe01b48624009819a11c4072800901ce4f3410040e7819a43cc19690c481cb43b4066803501f20c6403a90c481c728bc070405f81c200cc066800f01f213045af93390fb21f8420092c523f21e740a491f5264e017a070c77101bf001486540d9898e421a06bc0691fdd033608580cc81ab07443ef40cd819a438a068c00521c50336002810b0581031e00c926b064203bc39284c514360cd40fa8270812307445754053804e00646788adb00a60242021c04301b201d400890f31fb2124400c814d19e243c43a482e705ca43bc2469344818b031403140a9a08a0044820408d8802023410b80cd015209140638f5a80fb054403e80d081a701a410040d1803a372a027c069057500b6016804f0f5a38f2061c0c3007e0802067c0050401032e17b8183033a0c8205dc0bb045d00f6008849125fa00f47ad40c9952a4312062c10500c902fe0b2835e816f002407a40af80da005c01381b6815b00644e440a7805601e204bc02b015901f6020801902a101be010819680d7001404b406789ba439202fc005008a4b940e5924680b30014101404f83e6398a01cc021001a006c016c03f1bf9002603e8039005a016402f8009009e17340f4404f854a03fc972818f0f35002602f802d0072001403e80450012013c25f908b012e355c855806b20b5013e0048039000a01f402f805901fe00b401b803f0b9a424c04b8139217e3adc027906300da4ef2004c067005a00e4002807d0b9a42a425f80a32156002485140678072001482d405f80c600e202cc03900be019c09c8039000a025c01f807d00de3fa4082902f00b23a5a037c039000a019c04b802d007e01f42e680451fa23f4c6ab84bf1f7e01ae2888a1280cf00b401c803f000a01f40318fc91fd2029c082803700ea02f2023c03f06dd00b601c803f0b9e401c01c807d0b9e173401680472342173c0068063054a4b948d191870f36492c096402d80fa03fc01c80050b9e025c09c8067005a421c7549055140e4c0a033c5cf02c50166112930300c5011e2e78039000a41f201cc1ff0072437402c85b900ce364c0c3854f07ea2c7c023820080cf10ac2988c5c80b301ac0578067198214bc037805907020fc4131820080cf019c037842b26ad019e2dd85b9016e1f6c03384a707ba153c37886b90d86196408d40b7816e18349d340b78b761f6c05b85b9017e095c0628215198204dc25a929b07e2141c0fd943901921aec42289d903b503266cb92f303bd03162dd85b90d72157c63940bf8b3614bc63940b787060e1403783c317f60fd40ac4067883610ac03340af80724372035c03921ba01ac3ed8ebe80d716ec2e6807d015e01ac08187db0b7214ec9ab8153016e364c200842b0c1a056c13186c3053a0e0c17b83af017e11d40ba8f62817f1edc3dc91ff24520c2414c90cc816f16ec29d9357270a) (q (ReplayFast.packedGroup 6 0x6c0628f39025609a200ac0e10046000408281d306a1004e0708001000a007c08281cb0e2100360708001003e041492d4009800a00340004005905a000600980050402008c009800502da061400b801b001e3d6c00080850012011c03a801525fa387c7ed80250032024c1cf401580260004002801521e6131c87640158046004c00280150012011c05990ca802f008c00980150012011c0028001002e013c8654017802600148768023002a004c0048121008d005600880d1002500260118013000a0004004818921e6003c7ad8071010a0e94010816d01be01740c282fd053a43b412a805e8013005c00880230026001400480271eb6006c00a8ba710561f6c1d78057091a076c9b3821d057a439a00bc0170022004c002801d219243940808028803b008c00980050012009c7ad8071003600ac12e801d019500ae08180298046006c00980050012009c7ad8031000208040b680f101920a9c7ec40178026001475f400980360024009882b174e12341d7936700fd00260118011002600d4002802102da014c03e80170052432475e8e1b1fae01b4194830d001243ca014c0230026001412e806d1d7d00860678012802f00440118013000a387c76082ef21c9004e0228017004e004a00bc1ff007e00a403080010bae0222009c011212e008c0ff8017007e00a4030801b0002097403a84c70025005e00881ff007e00a400d8063008a009c02a812b1f91004e011801700c6381c84a84c100a21e545b240018002006c01480010042033c01180050036004c0b6800f00e601f40c28f5b00e201a406f40218002006c02380cf0022008c00290e321e2432c059808321e643b401e90ea8027021c01d8005023a013410040018046004c0028021000201fc0138f5b00e200c40158047005e12fc8658d6907ee080475f816d014100ae010800504ce43c2010c10300fd004e00881350025005e0088063007e0c12009c045004e000600880230026000400b802b004200fc0218e091c2637ac25f8d791c22012c70a80a31426381c28880328087008c0088021007e00ac024908b00ea010c7e38849213d010e011802b096200040098017004201248458075007e010c2f8805b1fa2340468180c680b7008c03a926310361e6c091925b053612fc9df866b03ea33645eb857b16d101260088023004200ac25880450026000400b838700d6107c019823d0a220b3426f805b0092426485083291d59016e01190bf06e23ada024c023097e1d6c5a7820f0f21008601584b10026000400b904f1bfe012401090dc80930044011904500ea094a010c023008a107c01090491d460ca4828402b8022008c0098001002e00140158e1b26aa01247ad807106c20e7c0db80470e6643cc3ed85d7030e019c1c48ebc8093008c02490dd277e027a024c0110046107c0a990e51d7a0ca4879402b806a00ac017c00521e100ae03c809700b5005e0088023070e018c83690c91c32434c015807906be01d4036802f00ee011a000c001014e41b2000c0110002004c0528017007e01540d884bf06be055c3a892610ef60bd40248dea802f0c046ff801701863a8a052c00500fe02ac052807c8157008c00287db21ba02cc04fc0b721e501fe00880d080270044009800500fe029c8718003000200140558e251c4235a408a804707ee387c04f807c8157000c0008005002e006405580a51fc102ae0028d69019a045402383f71d82027c74640a7800a386400c80c0813f05b452b407f8022008c002807f2192386486980a700ea01b402381d71d7501fe03f8097800a029203fc011000a0e1c04b829d03ba01fc7eb8e1b0f660b3426f875f04e901fe04b829d03be01fc12e805b804612fc002800700ea01b41af8d69008e1d441fb8dcb00b63a3203fc011004600141c38e2500561ecc936825d05de01fc68d80751d8a1f0c0234097812e00d4002809f017e389204fc011004600141c380bf0f6649b412e82ef00ea3b141fb8046812f004400283871fae386c9aa87b3029a025a004c53b001102660a092ce811f001401f81b28053003c02240238046416c00290c48047070460540218026054c022401ba22e004486b8023007e00a403180750682008417e801b00f63e248028027026601ba03dc2fd00ea02641a94021a1ae008c006803f00c600a403a80212021008e00890d7007e00a403d9055008a41ec7e1806100c601d40138015020a38140478023062242149df80d88053435c00880ab00f600a483c8e3f230a444c8ad800d03e604148c7808d85fa05e203dc00521ad01a600a8023000a02340c890f305ee0f24034402f9eb601ec4ad4029802202ac002806b222e018c017809f20f6421c7028105005200fc030841f062d027e03180af015a0bf404f40af802200fc1a040ad80c6390c0f98178805f00440028045005e39040628de0805f0014022806b03e617247c6801100c60194017860306820bf407140aba1ae445c008800500c6464483e809f020a006c0138f8a815312fc01b87bb2496493c1c9847908fa13bc224856f0a820ed204dcf37074a3cca046c0b5036d020e1d28d5b21ba02cc87940698a7601a203bc41f1d7501a608c80ae80bf1b8410d40538022040408190c8809f02cc26390f280230044027401b837a0232008c01b01a6017c06d806b000a004482a8045210e) (ReplayFast.packedGroup 4 0x8c0708005001600540f9808c802b004400a80031ca500560118001000a000c00981bd0129004e00880271f35000e001800d800a00dc00d8085000a0a240004003800a008c00080170006003401380b9003603142e48001000a038408284c101320ebc5d38f94801b038400a81050026008c00080e1000a00240628015020a003400780271d11005600080e1000a008c06281cb039a51ec03680271d01000e000800501c2008c0828003011e00540f981cb28f601b46e7401581c200143928013801e0052006c01300190056011800900da3c72001c0170006006c00a80010046038400280390b96041403284c104d2026400c81f305c601441d881790fb2084417d8b5f14c211dc2a084950ae6068c39687e680330024731401581c2008c00b8003003604141988b64801f0384011809d0009000e00c800101c2001401182fd020a019400182a50396073c007824f165e510a007c005007e003c04d400381c200140008023020a0bf400a800305321e543cd879323f2492c3b7801d03ce08340ea401d804603840008005020a01940f9826d001e378a00ac00100460384082801905fa0d4400a8090803300140048058802f00040708023020a01d403d801701c20004002803904d1005e011800900020384002810500f600fc03a8085004e))) (q (ReplayFast.packedGroup 3 0x4002800905fa000c621824f0016001c00781f30026020400d829b0f2e20bc352879d0f36172426c80a90bae36ca009c001066e008a001c001000607a2006c0010046038400482fd001a306c3cd924b0f2a480403880b10026511c00d400d8046000407080050082002c00482fd0b9601c400380b1003605e414d801303e2072c3ca84c10f9e022c96281470a2a13ca004c0050012003401f902e801b0054013800c802b008c00080090b9201c47d8400d81c200040028009000e28bc0164003800203840028023002200fc00680030b92005400b82fd00de407200bc0090022000c8eb40158022002400191d70002) (q (ReplayFast.packedGroup 1 0x3840088005056e02f2001c00b0012001c007802300020014001800d0b9201c40f98de6800700040028011001a002c0048007001e07cc72980e10046) (ReplayFast.packedGroup 0 0xa00fc00080b50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35605 : (runProg 6 (evenMask 217) (s35605,get4 s35605 0) p35605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h27 h50 h52 h66 h69 h75 h77 h83 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s35605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7246 u89 89),(R u1 Z3 1)⟩,⟨(R (R Z1037 u83 83) u116 116),Z4904,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2815,(R Z6794 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z260,(R Z4074 u27 27),Z7535,Z260⟩,⟨(R u96 Z1235 96),Z5018,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,(R Z6081 u118 118),Z2113,Z2113⟩,⟨Z3051,(R (R Z6895 u52 52) u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4350,(R Z7632 u83 83),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u77 Z1502 77),Z5335,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2275 112),Z6393,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,(R Z7011 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4646,(R Z7730 u89 89),(R u77 (R Z669 u69 69) 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5513,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2428 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3519,(R (R Z7123 u89 89) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7275,(R u1 Z43 1)⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨Z2010,Z5797,Z2010,Z2010⟩,⟨Z2843,(R Z6814 u83 83),Z2843,Z2843⟩⟩,⟨⟨Z300,Z4150,Z7551,Z300⟩,⟨Z1310,Z5097,Z1310,Z1310⟩,⟨(R u98 Z2170 98),(R Z6126 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3115,Z6916,Z3115,Z3115⟩⟩,⟨⟨Z483,Z4414,(R Z7660 u85 85),Z483⟩,⟨(R u96 Z1548 96),Z5382,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R Z6434 u83 83),Z2327,Z2327⟩,⟨Z3327,(R Z7028 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u11 Z742 11),Z4735,(R (R Z7785 u52 52) u116 116),(R u11 Z742 11)⟩,⟨Z1810,Z5559,Z1810,Z1810⟩,⟨(R u112 Z2475 112),(R (R (R Z6653 u52 52) u116 116) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7492 u83 83),Z141⟩,⟨(R (R Z1146 u85 85) u118 118),Z4947,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2028,(R Z5903 u83 83),Z2028,Z2028⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩,⟨⟨Z346,Z4218,(R (R Z7569 u83 83) u85 85),Z346⟩,⟨(R Z1357 u89 89),Z5157,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u11 Z2204 11),Z6180,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3156,(R (R Z6966 u83 83) u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u11 Z530 11),(R Z4478 u27 27),(R (R Z7681 u85 85) u118 118),(R u11 Z530 11)⟩,⟨(R u96 Z1600 96),Z5432,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6484 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,Z7086,Z3395,Z3395⟩⟩,⟨⟨Z883,Z4760,(R (R Z7806 u52 52) u116 116),Z883⟩,⟨(R u98 Z1857 98),Z5600,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,(R Z7204 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4006,(R Z7509 u85 85),(R Z188 u66 66)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4974,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),Z6030,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),(R (R Z6872 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z382,Z4286,(R Z7608 u83 83),Z382⟩,⟨(R u96 Z1440 96),Z5231,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u75 75),Z6228,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3229,(R (R (R Z6986 u52 52) u89 89) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R Z613 u75 75),Z4550,(R Z7710 u89 89),(R Z613 u75 75)⟩,⟨(R u96 Z1645 96),Z5466,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z6572,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7104 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z942,Z4817,(R (R (R Z7834 u52 52) u116 116) u118 118),Z942⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5671 u27 27),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u50 Z2747 50),Z6739,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3706,(R Z7225 u83 83),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R Z7260 u118 118),(R u1 Z9 1)⟩,⟨(R Z1041 u116 116),(R Z4909 u27 27),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1989,Z5718,Z1989,Z1989⟩,⟨Z2823,Z6799,Z2823,Z2823⟩⟩,⟨⟨Z265,Z4094,Z7539,Z265⟩,⟨(R u96 Z1242 96),Z5059,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u97 97),Z6088,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3078 u52 52),Z6900,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R (R (R (R Z7637 u52 52) u85 85) u89 89) u116 116),(R u65 Z441 65)⟩,⟨(R u32 Z1520 32),Z5346,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R (R Z6402 u83 83) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7016 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z693 u13 13),Z4674,(R Z7771 u118 118),(R Z693 u13 13)⟩,⟨Z1770,(R Z5526 u27 27),Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z6616,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3525,Z7138,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R (R Z7279 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1104,Z4935,Z1104,Z1104⟩,⟨Z2016,Z5818,Z2016,Z2016⟩,⟨(R Z2866 u52 52),(R (R Z6818 u85 85) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z310,Z4166,(R (R Z7555 u52 52) u116 116),Z310⟩,⟨Z1317,Z5107,Z1317,Z1317⟩,⟨(R u98 Z2177 98),(R (R Z6145 u52 52) u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6950,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z498,Z4430,(R Z7665 u85 85),Z498⟩,⟨(R u96 Z1558 96),Z5394,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,(R Z6458 u85 85),Z2332,Z2332⟩,⟨Z3335,Z7034,Z3335,Z3335⟩⟩,⟨⟨(R u77 Z766 77),Z4742,(R Z7789 u118 118),(R u77 Z766 77)⟩,⟨(R Z1814 u97 97),Z5564,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6661 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R (R Z7160 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z155,Z3883,(R (R Z7496 u83 83) u118 118),Z155⟩,⟨Z1151,Z4951,Z1151,Z1151⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2964 50),Z6854,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z350 u69 69),Z4238,(R (R Z7581 u83 83) u89 89),(R Z350 u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5167,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u11 Z2209 11),(R Z6188 u85 85),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3180,(R Z6973 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R u11 Z538 11) u27 27),(R Z4494 u27 27),(R Z7697 u89 89),(R (R u11 Z538 11) u27 27)⟩,⟨(R u96 Z1604 96),Z5442,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R Z6500 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7090 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z897,Z4770,(R Z7810 u118 118),Z897⟩,⟨Z1873,Z5620,Z1873,Z1873⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6717,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3666,(R (R Z7209 u52 52) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4022,(R Z7514 u89 89),(R Z193 u66 66)⟩,⟨Z1201,(R Z4979 u27 27),Z1201,Z1201⟩,⟨(R u112 Z2073 112),Z6046,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),(R Z6877 u118 118),(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z389,Z4302,(R Z7616 u83 83),Z389⟩,⟨(R u96 Z1450 96),(R Z5254 u27 27),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6356 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,(R Z6990 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z647 77),Z4578,(R Z7715 u89 89),(R u77 Z647 77)⟩,⟨(R u96 Z1649 96),Z5475,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2399,(R (R Z6578 u52 52) u116 116),Z2399,Z2399⟩,⟨Z3464,(R Z7110 u85 85),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z960 u17 17) u27 27) u51 51),(R Z4843 u27 27),(R (R Z7838 u52 52) u116 116),(R (R (R Z960 u17 17) u27 27) u51 51)⟩,⟨Z1927,(R Z5684 u27 27),Z1927,Z1927⟩,⟨(R u50 Z2751 50),Z6744,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3733,(R (R (R Z7232 u52 52) u85 85) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,Z7264,(R u65 Z26 65)⟩,⟨Z1056,Z4920,Z1056,Z1056⟩,⟨Z1995,Z5728,Z1995,Z1995⟩,⟨Z2833,Z6803,Z2833,Z2833⟩⟩,⟨⟨Z288,Z4114,Z7543,Z288⟩,⟨Z1250,Z5074,Z1250,Z1250⟩,⟨(R Z2158 u34 34),Z6096,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3099 u116 116),(R Z6906 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z471,Z4382,(R (R Z7642 u85 85) u89 89),Z471⟩,⟨(R u32 Z1530 32),(R Z5357 u27 27),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R Z6414 u83 83),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7020,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z702 77),Z4690,(R (R Z7776 u52 52) u116 116),(R u77 Z702 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5537,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6632 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3533,Z7143,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3870,(R Z7284 u118 118),(R u1 Z101 1)⟩,⟨Z1119,Z4939,Z1119,Z1119⟩,⟨Z2020,Z5832,Z2020,Z2020⟩,⟨(R Z2891 u116 116),(R Z6826 u85 85),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z317,Z4182,(R Z7559 u118 118),Z317⟩,⟨Z1348,(R Z5128 u27 27),Z1348,Z1348⟩,⟨Z2181,(R Z6150 u118 118),Z2181,Z2181⟩,⟨Z3141,(R Z6954 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z507 u66 66),Z4446,(R Z7671 u85 85),(R Z507 u66 66)⟩,⟨Z1572,Z5405,Z1572,Z1572⟩,⟨(R u77 Z2336 77),(R Z6466 u85 85),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3352,Z7044,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4749,Z7796,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1827,Z5579,Z1827,Z1827⟩,⟨(R u112 Z2483 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,(R Z7166 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z161,Z3974,(R Z7500 u83 83),Z161⟩,⟨Z1162,Z4966,Z1162,Z1162⟩,⟨(R u48 Z2044 48),(R Z5986 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2982,Z6860,Z2982,Z2982⟩⟩,⟨⟨Z359,Z4254,(R (R Z7585 u83 83) u89 89),Z359⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z5196 u27 27),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨Z3190,(R (R Z6977 u85 85) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z569 11),(R Z4510 u27 27),(R Z7701 u89 89),(R u11 Z569 11)⟩,⟨(R u96 Z1608 96),(R Z5450 u27 27),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6509 u52 52) u89 89) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,Z7094,Z3430,Z3430⟩⟩,⟨⟨(R u50 Z902 50),Z4779,(R (R (R Z7818 u52 52) u116 116) u118 118),(R u50 Z902 50)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5646,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z6726 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,Z7213,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R Z7518 u89 89),(R u1 Z206 1)⟩,⟨(R u32 Z1212 32),(R Z4993 u27 27),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R Z6056 u85 85),Z2083,Z2083⟩,⟨Z3035,Z6882,Z3035,Z3035⟩⟩,⟨⟨Z401,Z4318,(R (R (R Z7621 u52 52) u83 83) u116 116),Z401⟩,⟨(R u96 Z1457 96),Z5307,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R (R Z6379 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3251,(R (R Z7003 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u77 Z654 77),Z4602,(R (R (R Z7720 u52 52) u89 89) u116 116),(R u77 Z654 77)⟩,⟨(R u96 Z1653 96),Z5482,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6586,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,(R Z7114 u85 85),Z3500,Z3500⟩⟩,⟨⟨Z991,Z4854,(R Z7847 u118 118),Z991⟩,⟨(R u98 Z1951 98),(R Z5694 u27 27),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2787,Z6755,Z2787,Z2787⟩,⟨Z3759,(R Z7236 u85 85),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3855,Z7271,(R u1 Z37 1)⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z4925 u27 27),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2004,Z5741,Z2004,Z2004⟩,⟨Z2837,(R (R Z6807 u83 83) u89 89),Z2837,Z2837⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4134,(R Z7547 u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5083,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2166,(R Z6118 u83 83),Z2166,Z2166⟩,⟨(R Z3104 u116 116),(R Z6912 u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z475,Z4398,(R (R Z7655 u85 85) u118 118),Z475⟩,⟨(R u32 Z1534 32),Z5364,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R (R (R Z6426 u52 52) u83 83) u116 116),Z2312,Z2312⟩,⟨Z3321,(R (R Z7024 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z706 77),Z4718,Z7781,(R u77 Z706 77)⟩,⟨Z1798,Z5541,Z1798,Z1798⟩,⟨(R u48 Z2471 48),Z6646,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3559,Z7150,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,Z7290,(R u65 Z115 65)⟩,⟨(R Z1142 u85 85),Z4943,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2024,Z5857,Z2024,Z2024⟩,⟨(R u113 Z2927 113),(R Z6836 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,Z4202,Z7563,Z334⟩,⟨Z1353,Z5139,Z1353,Z1353⟩,⟨Z2191,Z6158,Z2191,Z2191⟩,⟨Z3152,Z6958,Z3152,Z3152⟩⟩,⟨⟨(R u11 Z516 11),Z4462,(R (R (R Z7676 u52 52) u85 85) u116 116),(R u11 Z516 11)⟩,⟨(R u32 Z1580 32),Z5423,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2340 77),(R (R (R Z6472 u52 52) u85 85) u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3388,Z7052,Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4754,Z7802,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),Z5585,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2511 113),(R Z6680 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,Z7170,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z184,Z3990,(R Z7505 u85 85),Z184⟩,⟨Z1184,Z4970,Z1184,Z1184⟩,⟨(R u48 Z2050 48),(R (R Z6005 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z6867,Z2991,Z2991⟩⟩,⟨⟨Z377,Z4270,(R Z7601 u83 83),Z377⟩,⟨(R u32 Z1426 32),Z5217,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,(R (R Z6209 u52 52) u116 116),Z2236,Z2236⟩,⟨(R Z3208 u118 118),(R Z6981 u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z606,Z4530,(R Z7705 u89 89),Z606⟩,⟨(R u32 Z1632 32),Z5457,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R Z6520 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,(R Z7099 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R Z931 u114 114),Z4805,Z7828,(R Z931 u114 114)⟩,⟨Z1905,(R Z5662 u27 27),Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z6734,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3699,(R (R (R Z7221 u52 52) u83 83) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z249,Z4058,Z7531,Z249⟩,⟨(R u32 Z1219 32),(R Z4997 u27 27),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6070,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3047,(R Z6890 u89 89),Z3047,Z3047⟩⟩,⟨⟨Z406,Z4334,(R (R Z7625 u83 83) u118 118),Z406⟩,⟨Z1471,Z5327,Z1471,Z1471⟩,⟨(R u48 Z2261 48),Z6388,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3257,Z7007,Z3257,Z3257⟩⟩,⟨⟨(R u77 Z663 77),Z4618,(R (R Z7726 u89 89) u118 118),(R u77 Z663 77)⟩,⟨(R u96 Z1657 96),Z5493,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6596,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3506,(R Z7119 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R Z1015 u52 52),Z4875,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1959,(R Z5704 u27 27),Z1959,Z1959⟩,⟨Z2807,Z6761,Z2807,Z2807⟩,⟨Z3763,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7257,(R u1 Z4 1)⟩,⟨(R (R Z1038 u83 83) u116 116),Z4905,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1980,Z5711,Z1980,Z1980⟩,⟨Z2816,(R Z6795 u89 89),Z2816,Z2816⟩⟩,⟨⟨Z261,Z4078,Z7536,Z261⟩,⟨(R u96 Z1236 96),Z5051,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),(R Z6082 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3052,(R Z6896 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4354,(R (R Z7634 u85 85) u89 89),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u77 Z1508 77),(R Z5340 u27 27),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2279 112),Z6395,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7013,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4650,(R Z7732 u89 89),(R u77 (R Z670 u69 69) 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5516,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3521,(R Z7124 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7276,Z88⟩,⟨Z1100,Z4932,Z1100,Z1100⟩,⟨Z2013,Z5801,Z2013,Z2013⟩,⟨(R Z2862 u52 52),(R Z6815 u83 83),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z306,Z4154,(R (R (R Z7552 u52 52) u116 116) u118 118),Z306⟩,⟨Z1312,Z5100,Z1312,Z1312⟩,⟨(R u98 Z2171 98),Z6134,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3121,(R Z6946 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z484,Z4418,(R (R (R Z7661 u52 52) u85 85) u116 116),Z484⟩,⟨(R u96 Z1549 96),Z5385,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2328 77),(R Z6436 u83 83),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3328,(R Z7029 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u13 13),Z4736,(R (R Z7786 u52 52) u116 116),(R Z748 u13 13)⟩,⟨Z1811,Z5560,Z1811,Z1811⟩,⟨(R u112 Z2476 112),(R (R (R Z6655 u52 52) u116 116) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3591,Z7157,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3880,(R Z7493 u83 83),Z152⟩,⟨(R Z1147 u118 118),Z4948,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2029,Z5946,Z2029,Z2029⟩,⟨Z2958,(R (R Z6850 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R Z347 u69 69),Z4222,(R (R Z7570 u83 83) u85 85),(R Z347 u69 69)⟩,⟨(R Z1358 u89 89),Z5158,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u11 Z2205 11),(R Z6182 u83 83),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3157,(R Z6967 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R (R u11 Z533 11) u27 27),(R Z4482 u27 27),(R Z7683 u85 85),(R (R u11 Z533 11) u27 27)⟩,⟨(R u96 Z1601 96),Z5434,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6488 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,Z7087,Z3397,Z3397⟩⟩,⟨⟨Z894,Z4762,(R (R Z7807 u52 52) u116 116),Z894⟩,⟨(R u98 Z1859 98),Z5603,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2519 113),Z6708,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3660,Z7206,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4010,(R Z7510 u85 85),(R Z189 u66 66)⟩,⟨(R Z1198 u85 85),Z4976,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2067 112),Z6034,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2998 u114 114),(R (R Z6873 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z383,Z4290,(R (R (R Z7612 u52 52) u83 83) u116 116),Z383⟩,⟨(R u96 Z1444 96),(R Z5235 u27 27),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u75 75),Z6229,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3232,(R (R Z6987 u89 89) u118 118),Z3232,Z3232⟩⟩,⟨⟨(R Z614 u75 75),Z4558,(R (R (R Z7712 u52 52) u89 89) u116 116),(R Z614 u75 75)⟩,⟨(R u96 Z1646 96),Z5467,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6574,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7105 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z4818,(R (R (R Z7835 u52 52) u116 116) u118 118),(R (R Z957 u17 17) u27 27)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5674 u27 27),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2748,Z6740,Z2748,Z2748⟩,⟨Z3708,(R Z7226 u83 83),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7261,(R u1 Z12 1)⟩,⟨Z1044,Z4911,Z1044,Z1044⟩,⟨Z1990,Z5721,Z1990,Z1990⟩,⟨Z2829,(R (R Z6800 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z267,Z4098,(R (R Z7540 u52 52) u116 116),Z267⟩,⟨(R u96 Z1244 96),(R Z5061 u27 27),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u97 97),Z6090,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3081,Z6903,Z3081,Z3081⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4370,(R (R (R Z7638 u85 85) u89 89) u118 118),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1521 32),(R Z5353 u27 27),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R (R Z6404 u83 83) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7017 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z694 u13 13),Z4678,Z7773,(R Z694 u13 13)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5529 u27 27),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6618,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3528,(R (R Z7139 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R Z7280 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1105,Z4936,Z1105,Z1105⟩,⟨Z2017,Z5822,Z2017,Z2017⟩,⟨Z2876,(R (R (R Z6823 u52 52) u85 85) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z314,Z4170,(R (R Z7556 u52 52) u116 116),Z314⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨Z2178,(R (R Z6146 u52 52) u116 116),Z2178,Z2178⟩,⟨Z3132,Z6951,Z3132,Z3132⟩⟩,⟨⟨Z501,Z4434,(R (R (R Z7667 u52 52) u85 85) u116 116),Z501⟩,⟨(R u96 Z1559 96),Z5396,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,(R Z6460 u85 85),Z2333,Z2333⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩,⟨⟨(R Z775 u75 75),Z4743,Z7791,(R Z775 u75 75)⟩,⟨(R Z1815 u97 97),Z5565,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6663 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,(R (R Z7161 u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3884,(R Z7497 u83 83),Z158⟩,⟨Z1159,Z4952,Z1159,Z1159⟩,⟨(R u48 Z2038 48),Z5962,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R Z352 u69 69),Z4242,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),(R Z352 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5171,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2217,(R Z6190 u89 89),Z2217,Z2217⟩,⟨Z3181,(R Z6974 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z565,(R Z4498 u27 27),(R Z7698 u89 89),Z565⟩,⟨(R u96 Z1605 96),(R Z5443 u27 27),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R Z6502 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,Z7091,Z3424,Z3424⟩⟩,⟨⟨(R u50 Z898 50),(R Z4772 u27 27),Z7813,(R u50 Z898 50)⟩,⟨Z1875,Z5624,Z1875,Z1875⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6718 u83 83),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3668,(R Z7210 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4026,(R Z7515 u89 89),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z4981,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),Z6048,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),Z6878,(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4306,(R (R (R (R Z7618 u52 52) u83 83) u116 116) u118 118),Z391⟩,⟨(R u96 Z1451 96),(R Z5256 u27 27),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6366,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,(R Z6991 u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u77 Z648 77),Z4582,(R Z7716 u89 89),(R u77 Z648 77)⟩,⟨(R u96 Z1650 96),Z5479,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R (R Z6579 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3465,(R Z7111 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R Z4848 u27 27),(R (R Z7839 u52 52) u116 116),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨Z1932,(R Z5686 u27 27),Z1932,Z1932⟩,⟨(R u50 Z2752 50),Z6750,(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3735,(R (R Z7233 u85 85) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R (R Z7266 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R Z1063 u17 17),Z4921,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1996,Z5730,Z1996,Z1996⟩,⟨Z2834,Z6804,Z2834,Z2834⟩⟩,⟨⟨Z289,Z4118,Z7544,Z289⟩,⟨(R (R Z1275 u17 17) u27 27),Z5078,(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨(R Z3100 u116 116),Z6909,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z472,Z4386,(R Z7652 u85 85),Z472⟩,⟨(R u32 Z1531 32),(R Z5358 u27 27),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,(R Z6418 u83 83),Z2300,Z2300⟩,⟨Z3317,Z7021,Z3317,Z3317⟩⟩,⟨⟨(R u77 Z703 77),Z4706,(R Z7777 u118 118),(R u77 Z703 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5538,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6636 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3553,(R (R Z7146 u52 52) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3872,(R Z7285 u118 118),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1121,(R Z4940 u27 27),Z1121,Z1121⟩,⟨Z2021,Z5836,Z2021,Z2021⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6827 u85 85),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z320,Z4190,(R Z7560 u118 118),Z320⟩,⟨Z1349,(R Z5132 u27 27),Z1349,Z1349⟩,⟨(R u98 Z2182 98),Z6153,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3147,Z6955,Z3147,Z3147⟩⟩,⟨⟨(R Z509 u66 66),Z4450,(R (R (R (R Z7673 u52 52) u85 85) u116 116) u118 118),(R Z509 u66 66)⟩,⟨(R u32 Z1574 32),Z5411,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2337 77),(R Z6468 u85 85),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3375,Z7045,Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4750,(R (R Z7797 u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u52 52),Z5581,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),(R Z6673 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,Z7167,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z165,Z3978,(R (R Z7501 u85 85) u89 89),Z165⟩,⟨Z1163,(R Z4967 u27 27),Z1163,Z1163⟩,⟨(R u48 Z2045 48),Z5994,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R (R Z6863 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z360,Z4258,(R (R Z7586 u83 83) u89 89),Z360⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2227,Z6204,Z2227,Z2227⟩,⟨Z3191,(R Z6978 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R u11 Z574 11),Z4518,(R Z7702 u89 89),(R u11 Z574 11)⟩,⟨Z1624,(R Z5451 u27 27),Z1624,Z1624⟩,⟨(R u48 Z2364 48),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R (R Z7095 u83 83) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u50 Z903 50),Z4794,(R (R Z7819 u52 52) u116 116),(R u50 Z903 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z5657 u27 27),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2626 u83 83) u116 116),Z6727,(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3682,Z7214,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R Z7519 u89 89),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),(R Z4994 u27 27),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z6058 u89 89),Z2084,Z2084⟩,⟨Z3041,Z6887,Z3041,Z3041⟩⟩,⟨⟨Z403,(R Z4322 u27 27),(R (R (R Z7622 u52 52) u83 83) u116 116),Z403⟩,⟨(R u96 Z1458 96),Z5310,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R (R Z6380 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3252,(R Z7004 u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u77 Z656 77),Z4606,(R (R (R Z7721 u52 52) u89 89) u116 116),(R u77 Z656 77)⟩,⟨(R u96 Z1654 96),Z5483,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6588,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3501,(R Z7115 u85 85),Z3501,Z3501⟩⟩,⟨⟨Z992,Z4868,Z7852,Z992⟩,⟨Z1954,(R Z5696 u27 27),Z1954,Z1954⟩,⟨Z2795,Z6757,Z2795,Z2795⟩,⟨Z3760,(R Z7239 u89 89),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3856,(R (R Z7272 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4927,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2006,Z5743,Z2006,Z2006⟩,⟨Z2838,(R Z6811 u83 83),Z2838,Z2838⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4138,Z7548,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u17 17) u27 27) u57 57),(R Z5090 u27 27),(R (R (R Z1280 u17 17) u27 27) u57 57),(R (R (R Z1280 u17 17) u27 27) u57 57)⟩,⟨(R u98 Z2167 98),(R Z6120 u83 83),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3105,Z6913,Z3105,Z3105⟩⟩,⟨⟨Z476,Z4402,(R Z7656 u85 85),Z476⟩,⟨(R u32 Z1535 32),Z5365,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u13 13),(R (R (R Z6428 u52 52) u83 83) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3323,(R (R Z7025 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z723,Z4722,(R (R (R Z7782 u52 52) u116 116) u118 118),Z723⟩,⟨Z1799,Z5544,Z1799,Z1799⟩,⟨(R u112 Z2472 112),Z6648,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3560,(R (R Z7152 u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,Z7291,(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4944,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2025,Z5860,Z2025,Z2025⟩,⟨(R u113 Z2930 113),(R Z6837 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,(R Z4206 u27 27),Z7564,Z335⟩,⟨(R Z1354 u89 89),Z5140,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u11 Z2193 11),Z6162,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3153,(R (R Z6960 u83 83) u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u11 Z519 11),Z4466,(R (R (R Z7677 u52 52) u85 85) u116 116),(R u11 Z519 11)⟩,⟨(R u32 Z1581 32),Z5427,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2341 77),(R (R Z6476 u85 85) u118 118),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3392,(R Z7082 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4755,(R (R (R Z7803 u52 52) u116 116) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1848 98),(R Z5592 u27 27),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2512 113),(R Z6688 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,Z7172,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z185,Z3994,(R (R (R Z7506 u52 52) u85 85) u116 116),Z185⟩,⟨Z1194,Z4971,Z1194,Z1194⟩,⟨(R u112 Z2058 112),(R (R Z6006 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),(R (R (R Z6869 u52 52) u116 116) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z378,Z4274,(R Z7603 u83 83),Z378⟩,⟨(R u32 Z1430 32),(R Z5223 u27 27),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u75 75),(R (R Z6210 u52 52) u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3210 u118 118),(R Z6983 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z607,Z4538,(R (R (R Z7706 u52 52) u89 89) u116 116),Z607⟩,⟨(R u32 Z1642 32),Z5458,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R Z6524 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,(R (R (R Z7101 u52 52) u83 83) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4807,Z7829,(R (R Z932 u66 66) u114 114)⟩,⟨Z1911,(R Z5665 u27 27),Z1911,Z1911⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6735 u83 83),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3701,(R (R Z7222 u83 83) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z250,Z4062,Z7532,Z250⟩,⟨(R u32 Z1221 32),(R Z4999 u27 27),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6074,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3048,Z6892,Z3048,Z3048⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4338,(R Z7628 u83 83),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1477,(R Z5328 u27 27),Z1477,Z1477⟩,⟨(R u112 Z2269 112),Z6389,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7008,Z3260,Z3260⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4634,(R Z7727 u89 89),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1658 96),Z5498,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6598,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,(R Z7120 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1027,Z4878,Z1027,Z1027⟩,⟨(R u98 Z1963 98),(R Z5705 u27 27),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6762,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3764,(R (R Z7243 u89 89) u118 118),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,Z7258,(R u1 Z5 1)⟩,⟨(R (R Z1039 u83 83) u116 116),Z4906,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1984,Z5714,Z1984,Z1984⟩,⟨Z2821,Z6797,Z2821,Z2821⟩⟩,⟨⟨Z262,Z4082,Z7537,Z262⟩,⟨(R u96 Z1238 96),Z5054,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),(R Z6084 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3075,Z6897,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),Z4358,(R (R Z7635 u85 85) u89 89),(R u1 Z426 1)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5342,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6398,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7014,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4662,Z7769,Z671⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5520,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2430 112),(R Z6610 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3522,(R Z7126 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,Z7277,(R u1 Z89 1)⟩,⟨Z1101,Z4933,Z1101,Z1101⟩,⟨Z2014,Z5811,Z2014,Z2014⟩,⟨Z2864,(R Z6816 u83 83),Z2864,Z2864⟩⟩,⟨⟨Z308,Z4158,(R (R Z7553 u52 52) u116 116),Z308⟩,⟨Z1315,Z5101,Z1315,Z1315⟩,⟨Z2172,Z6138,Z2172,Z2172⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6947 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z489,(R Z4422 u27 27),(R Z7663 u85 85),Z489⟩,⟨(R u96 Z1556 96),Z5389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2330 77),(R (R Z6450 u85 85) u89 89),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3331,(R Z7030 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u77 Z764 77),Z4737,(R Z7787 u118 118),(R u77 Z764 77)⟩,⟨(R Z1812 u97 97),Z5562,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2477 112),(R (R (R Z6656 u52 52) u116 116) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,(R (R (R Z7158 u52 52) u116 116) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z153,Z3881,(R Z7494 u83 83),Z153⟩,⟨Z1148,Z4949,Z1148,Z1148⟩,⟨Z2030,Z5950,Z2030,Z2030⟩,⟨Z2959,(R Z6851 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z348 u69 69),Z4230,(R (R (R (R Z7572 u52 52) u83 83) u85 85) u116 116),(R Z348 u69 69)⟩,⟨Z1359,Z5160,Z1359,Z1359⟩,⟨(R u11 Z2207 11),(R Z6184 u83 83),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3158,(R Z6969 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R u11 Z534 11),(R Z4486 u27 27),(R Z7685 u85 85),(R u11 Z534 11)⟩,⟨(R u96 Z1602 96),Z5436,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R Z6492 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,Z7088,Z3399,Z3399⟩⟩,⟨⟨Z895,Z4767,(R Z7808 u118 118),Z895⟩,⟨(R Z1869 u116 116),Z5607,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6713,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3663,Z7207,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4014,(R Z7511 u85 85),(R Z190 u66 66)⟩,⟨(R Z1199 u83 83),Z4977,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2070 112),Z6036,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R Z6874 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z385,Z4294,(R (R Z7613 u83 83) u118 118),Z385⟩,⟨(R u96 Z1445 96),Z5239,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6231,Z2242,Z2242⟩,⟨Z3234,(R Z6988 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z616 u75 75),Z4566,(R (R Z7713 u89 89) u118 118),(R Z616 u75 75)⟩,⟨(R u96 Z1647 96),Z5470,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z6576,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R (R Z7107 u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z958 u17 17) u27 27) u51 51),Z4822,(R (R (R Z7836 u52 52) u116 116) u118 118),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5679 u27 27),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2749,(R (R Z6742 u52 52) u116 116),Z2749,Z2749⟩,⟨Z3710,(R Z7230 u85 85),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3829,Z7262,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1045,Z4912,Z1045,Z1045⟩,⟨Z1991,Z5723,Z1991,Z1991⟩,⟨Z2830,(R Z6801 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z270,Z4106,(R Z7541 u118 118),Z270⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨Z3082,(R Z6904 u83 83),Z3082,Z3082⟩⟩,⟨⟨Z459,(R Z4374 u27 27),(R (R Z7639 u85 85) u89 89),Z459⟩,⟨(R u32 Z1522 32),(R Z5355 u27 27),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R (R Z6406 u83 83) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7018,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z695 u13 13),Z4682,Z7774,(R Z695 u13 13)⟩,⟨(R Z1787 u33 33),(R Z5531 u27 27),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2434 112),(R (R Z6629 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3530,(R Z7140 u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3868,(R (R Z7281 u52 52) u116 116),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨Z2018,Z5824,Z2018,Z2018⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z6824 u85 85) u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z315,Z4174,(R Z7557 u118 118),Z315⟩,⟨Z1333,Z5119,Z1333,Z1333⟩,⟨(R u98 Z2179 98),(R (R Z6147 u52 52) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3134,Z6952,Z3134,Z3134⟩⟩,⟨⟨Z504,Z4438,(R (R Z7668 u85 85) u118 118),Z504⟩,⟨(R u96 Z1560 96),Z5397,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2334 77),(R Z6462 u85 85),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3339,(R Z7041 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z777,Z4746,Z7792,Z777⟩,⟨(R Z1817 u97 97),Z5573,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R (R Z7162 u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z3885,(R Z7498 u83 83),Z159⟩,⟨Z1160,Z4957,Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R Z5978 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2966 50),(R (R Z6857 u52 52) u116 116),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z353,Z4246,(R (R (R Z7583 u83 83) u89 89) u118 118),Z353⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5173,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2218,(R Z6192 u89 89),Z2218,Z2218⟩,⟨Z3182,(R Z6975 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u11 Z567 11),(R Z4502 u27 27),(R (R (R Z7699 u52 52) u89 89) u116 116),(R u11 Z567 11)⟩,⟨(R u96 Z1606 96),(R Z5446 u27 27),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R Z6506 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,Z7092,Z3427,Z3427⟩⟩,⟨⟨(R u50 Z899 50),Z4775,Z7815,(R u50 Z899 50)⟩,⟨Z1886,Z5627,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6720 u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3670,Z7211,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4034,(R (R (R Z7516 u52 52) u89 89) u116 116),(R u1 Z200 1)⟩,⟨(R u32 Z1209 32),(R Z4991 u27 27),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z6050 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,Z6880,Z3031,Z3031⟩⟩,⟨⟨Z398,Z4310,(R (R (R Z7619 u52 52) u83 83) u116 116),Z398⟩,⟨(R u96 Z1452 96),Z5277,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R (R Z6377 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3249,Z7001,Z3249,Z3249⟩⟩,⟨⟨(R u77 Z650 77),Z4590,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),(R u77 Z650 77)⟩,⟨(R u96 Z1651 96),Z5480,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R (R Z6580 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3467,(R (R (R Z7112 u52 52) u85 85) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z989,Z4850,(R (R Z7840 u52 52) u116 116),Z989⟩,⟨Z1934,(R Z5692 u27 27),Z1934,Z1934⟩,⟨(R u50 Z2753 50),(R Z6751 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3756,(R Z7234 u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3852,(R Z7267 u118 118),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4922,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2001,Z5731,Z2001,Z2001⟩,⟨Z2835,Z6805,Z2835,Z2835⟩⟩,⟨⟨Z293,Z4126,Z7545,Z293⟩,⟨(R (R (R Z1276 u17 17) u27 27) u57 57),Z5079,(R (R (R Z1276 u17 17) u27 27) u57 57),(R (R (R Z1276 u17 17) u27 27) u57 57)⟩,⟨(R Z2162 u34 34),Z6115,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3101,Z6910,Z3101,Z3101⟩⟩,⟨⟨Z473,Z4390,(R Z7653 u85 85),Z473⟩,⟨(R u32 Z1532 32),(R Z5360 u27 27),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2301,(R Z6422 u83 83),Z2301,Z2301⟩,⟨Z3319,(R (R (R Z7022 u52 52) u116 116) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z704 77),Z4710,Z7778,(R u77 Z704 77)⟩,⟨Z1796,Z5539,Z1796,Z1796⟩,⟨Z2453,Z6640,Z2453,Z2453⟩,⟨Z3555,(R Z7147 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3873,Z7287,(R u11 (R u1 Z103 1) 11)⟩,⟨Z1133,Z4941,Z1133,Z1133⟩,⟨Z2022,Z5846,Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z323,Z4194,Z7561,Z323⟩,⟨Z1350,(R Z5133 u27 27),Z1350,Z1350⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨Z3150,Z6956,Z3150,Z3150⟩⟩,⟨⟨(R Z510 u66 66),Z4454,(R (R (R Z7674 u52 52) u85 85) u116 116),(R Z510 u66 66)⟩,⟨(R u32 Z1575 32),Z5416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,(R (R (R Z6469 u52 52) u85 85) u116 116),Z2338,Z2338⟩,⟨Z3384,(R (R Z7047 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R Z7798 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5582,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2485 112),(R Z6674 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3644,Z7168,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z176,Z3982,(R Z7503 u85 85),Z176⟩,⟨Z1164,Z4968,Z1164,Z1164⟩,⟨(R u48 Z2047 48),Z5998,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R Z6864 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z366,Z4262,(R Z7598 u83 83),Z366⟩,⟨(R u32 Z1424 32),Z5213,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z6206,Z2229,Z2229⟩,⟨(R Z3206 u118 118),(R Z6979 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z591,Z4522,(R Z7703 u89 89),Z591⟩,⟨(R u32 Z1629 32),(R Z5453 u27 27),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z6512 u52 52) u89 89) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R Z7096 u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z904 u17 17),Z4799,(R (R Z7820 u52 52) u116 116),(R Z904 u17 17)⟩,⟨Z1899,(R Z5658 u27 27),Z1899,Z1899⟩,⟨(R u113 Z2718 113),Z6729,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3684,(R (R Z7216 u83 83) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4050,(R Z7520 u89 89),(R u1 Z213 1)⟩,⟨(R u32 Z1216 32),(R Z4995 u27 27),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6060 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3044,(R Z6888 u83 83),Z3044,Z3044⟩⟩,⟨⟨Z404,Z4326,(R (R Z7623 u83 83) u118 118),Z404⟩,⟨Z1463,Z5318,Z1463,Z1463⟩,⟨(R u48 Z2259 48),(R Z6381 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3253,Z7005,Z3253,Z3253⟩⟩,⟨⟨(R u77 Z657 77),Z4610,(R (R (R Z7722 u52 52) u89 89) u116 116),(R u77 Z657 77)⟩,⟨(R u96 Z1655 96),Z5484,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6590,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3503,(R Z7116 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z995,Z4870,Z995,Z995⟩,⟨(R u98 Z1955 98),(R Z5701 u27 27),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,(R (R Z6758 u52 52) u116 116),Z2796,Z2796⟩,⟨Z3761,(R Z7240 u89 89),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3857,(R Z7273 u118 118),(R u1 Z40 1)⟩,⟨Z1095,Z4929,Z1095,Z1095⟩,⟨Z2007,Z5748,Z2007,Z2007⟩,⟨Z2839,(R (R (R Z6812 u52 52) u83 83) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z4142 u27 27),Z7549,(R (R Z298 u66 66) u69 69)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2168,(R Z6122 u85 85),Z2168,Z2168⟩,⟨Z3108,Z6914,Z3108,Z3108⟩⟩,⟨⟨Z478,Z4406,(R Z7657 u85 85),Z478⟩,⟨(R u96 Z1546 96),Z5375,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u13 13),(R (R Z6432 u83 83) u118 118),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3325,(R (R Z7026 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z724,Z4726,(R (R Z7783 u52 52) u116 116),Z724⟩,⟨Z1800,Z5548,Z1800,Z1800⟩,⟨(R u112 Z2473 112),Z6650,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3561,(R Z7153 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R (R Z7489 u83 83) u85 85),(R u65 Z127 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4945,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2026,Z5864,Z2026,Z2026⟩,⟨(R u113 Z2933 113),(R Z6838 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4210,Z7565,Z336⟩,⟨(R Z1355 u89 89),Z5143,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u11 Z2202 11),Z6166,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3154,(R Z6964 u83 83),Z3154,Z3154⟩⟩,⟨⟨(R u11 Z521 11),(R Z4470 u27 27),(R (R Z7678 u85 85) u118 118),(R u11 Z521 11)⟩,⟨(R u32 Z1582 32),Z5429,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z6478 u85 85),Z2342,Z2342⟩,⟨Z3393,(R Z7083 u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4756 u27 27),(R (R Z7804 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1851,(R Z5597 u27 27),Z1851,Z1851⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,(R Z7202 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z186,Z3998,(R (R Z7507 u85 85) u118 118),Z186⟩,⟨(R (R Z1195 u83 83) u85 85),Z4972,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z6008 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),(R (R Z6870 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z379,Z4278,(R (R (R Z7606 u52 52) u83 83) u116 116),Z379⟩,⟨(R u32 Z1431 32),Z5225,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u75 75),(R (R Z6212 u52 52) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3211,(R Z6984 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z611,Z4542,(R (R Z7707 u89 89) u118 118),Z611⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R Z6528 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R (R Z7102 u83 83) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4812,Z7832,(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1918 u97 97),(R Z5666 u27 27),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2745 50),(R Z6736 u85 85),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3703,(R Z7223 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z255,Z4066,(R (R Z7533 u52 52) u116 116),Z255⟩,⟨(R u96 Z1229 96),(R Z5000 u27 27),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6076,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3049,Z6893,Z3049,Z3049⟩⟩,⟨⟨(R u1 Z414 1),Z4342,(R Z7630 u83 83),(R u1 Z414 1)⟩,⟨Z1484,Z5330,Z1484,Z1484⟩,⟨(R u112 Z2273 112),Z6390,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,Z7009,Z3261,Z3261⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4638,(R Z7728 u89 89),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u98 Z1749 98),Z5502,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2410 48),Z6602,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,(R Z7121 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z1029,Z4898,Z1029,Z1029⟩,⟨(R u98 Z1968 98),(R Z5706 u27 27),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6763,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3820,(R Z7244 u89 89),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R (R Z7259 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4907,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1988,Z5717,Z1988,Z1988⟩,⟨Z2822,Z6798,Z2822,Z2822⟩⟩,⟨⟨Z263,Z4090,Z7538,Z263⟩,⟨(R u96 Z1241 96),Z5058,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),Z6086,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3077 u52 52),Z6899,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4362,(R (R Z7636 u85 85) u89 89),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1519,Z5344,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6400,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7015,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z692 u13 13),Z4666,(R (R Z7770 u52 52) u116 116),(R Z692 u13 13)⟩,⟨Z1765,(R Z5524 u27 27),Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6614,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3524,(R Z7127 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3863,(R (R (R Z7278 u52 52) u116 116) u118 118),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1102,Z4934,Z1102,Z1102⟩,⟨Z2015,Z5814,Z2015,Z2015⟩,⟨(R Z2865 u52 52),(R Z6817 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z309,Z4162,(R (R Z7554 u52 52) u116 116),Z309⟩,⟨Z1316,Z5106,Z1316,Z1316⟩,⟨(R u98 Z2176 98),Z6142,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6948 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z497,Z4426,(R Z7664 u85 85),Z497⟩,⟨(R u96 Z1557 96),Z5392,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2331 77),(R (R Z6452 u85 85) u89 89),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3333,Z7031,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z765 77),(R Z4739 u27 27),(R Z7788 u118 118),(R u77 Z765 77)⟩,⟨(R Z1813 u97 97),Z5563,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z6660 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,(R (R Z7159 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z154,Z3882,(R (R (R Z7495 u52 52) u83 83) u116 116),Z154⟩,⟨Z1149,Z4950,Z1149,Z1149⟩,⟨(R u48 Z2032 48),Z5954,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,Z6853,Z2962,Z2962⟩⟩,⟨⟨(R Z349 u69 69),Z4234,(R (R Z7576 u83 83) u85 85),(R Z349 u69 69)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5164,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u11 Z2208 11),(R Z6186 u85 85),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3163,(R (R Z6971 u85 85) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R (R u11 Z536 11) u27 27),(R Z4490 u27 27),(R Z7686 u85 85),(R (R u11 Z536 11) u27 27)⟩,⟨(R u96 Z1603 96),Z5438,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R Z6498 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R (R Z7089 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u50 Z896 50),Z4769,(R Z7809 u118 118),(R u50 Z896 50)⟩,⟨Z1871,Z5617,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6714,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3665,Z7208,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z7513 u89 89),(R Z191 u66 66)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4978,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z6045,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z6875 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z386,Z4298,(R Z7614 u83 83),Z386⟩,⟨(R u96 Z1446 96),(R Z5253 u27 27),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6353 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,(R Z6989 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z617,Z4574,(R Z7714 u89 89),Z617⟩,⟨(R u96 Z1648 96),Z5473,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z6577 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,(R Z7109 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4833,(R (R Z7837 u52 52) u116 116),(R (R Z959 u17 17) u51 51)⟩,⟨Z1924,(R Z5683 u27 27),Z1924,Z1924⟩,⟨Z2750,(R Z6743 u118 118),Z2750,Z2750⟩,⟨Z3715,(R Z7231 u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7263,(R u65 Z25 65)⟩,⟨Z1050,Z4916,Z1050,Z1050⟩,⟨Z1993,Z5725,Z1993,Z1993⟩,⟨Z2832,Z6802,Z2832,Z2832⟩⟩,⟨⟨Z287,Z4110,Z7542,Z287⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,Z6094,Z2146,Z2146⟩,⟨Z3094,(R Z6905 u85 85),Z3094,Z3094⟩⟩,⟨⟨Z470,Z4378,(R (R Z7641 u85 85) u89 89),Z470⟩,⟨(R u32 Z1523 32),(R Z5356 u27 27),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,(R (R Z6408 u83 83) u89 89),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7019,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z697,Z4686,Z7775,Z697⟩,⟨(R (R Z1788 u33 33) u51 51),Z5534,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R (R Z6630 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,Z7141,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3869,(R (R Z7282 u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1116,Z4938,Z1116,Z1116⟩,⟨Z2019,Z5827,Z2019,Z2019⟩,⟨(R Z2890 u118 118),(R Z6825 u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z316,Z4178,(R Z7558 u118 118),Z316⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨(R u98 Z2180 98),(R (R Z6148 u52 52) u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3135,(R (R Z6953 u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R Z506 u66 66),Z4442,(R Z7670 u85 85),(R Z506 u66 66)⟩,⟨(R u96 Z1561 96),Z5403,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R Z6464 u85 85),Z2335,Z2335⟩,⟨Z3341,(R Z7042 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4747,Z7795,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,(R Z7163 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z160,Z3886,(R Z7499 u83 83),Z160⟩,⟨Z1161,Z4961,Z1161,Z1161⟩,⟨(R u48 Z2041 48),(R Z5982 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2973,(R Z6858 u118 118),Z2973,Z2973⟩⟩,⟨⟨Z354,Z4250,(R (R Z7584 u83 83) u89 89),Z354⟩,⟨(R (R Z1411 u75 75) u83 83),Z5186,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨Z3184,(R (R (R Z6976 u52 52) u85 85) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u11 Z568 11),(R Z4506 u27 27),(R (R Z7700 u89 89) u118 118),(R u11 Z568 11)⟩,⟨(R u96 Z1607 96),(R Z5448 u27 27),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R Z6508 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩,⟨⟨(R u50 Z901 50),Z4776,Z7817,(R u50 Z901 50)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5631,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R (R Z6725 u52 52) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3677,Z7212,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4038,(R (R Z7517 u89 89) u118 118),(R u1 Z201 1)⟩,⟨(R u32 Z1210 32),(R Z4992 u27 27),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2079,(R Z6054 u85 85),Z2079,Z2079⟩,⟨Z3032,Z6881,Z3032,Z3032⟩⟩,⟨⟨Z400,Z4314,(R (R (R Z7620 u52 52) u83 83) u116 116),Z400⟩,⟨(R u96 Z1456 96),Z5286,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R (R Z6378 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3250,Z7002,Z3250,Z3250⟩⟩,⟨⟨(R u77 Z651 77),Z4598,(R (R (R Z7719 u52 52) u89 89) u116 116),(R u77 Z651 77)⟩,⟨(R u96 Z1652 96),Z5481,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),(R Z6582 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3488,(R (R Z7113 u85 85) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z990,Z4851,(R (R Z7841 u52 52) u116 116),Z990⟩,⟨(R Z1950 u34 34),(R Z5693 u27 27),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2754,(R Z6753 u89 89),Z2754,Z2754⟩,⟨Z3758,(R Z7235 u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,Z7269,(R u1 Z36 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4923,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2002,Z5733,Z2002,Z2002⟩,⟨Z2836,(R (R Z6806 u83 83) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4130,(R (R Z7546 u52 52) u116 116),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1278 u17 17) u27 27) u57 57),Z5080,(R (R (R Z1278 u17 17) u27 27) u57 57),(R (R (R Z1278 u17 17) u27 27) u57 57)⟩,⟨(R u98 Z2164 98),Z6116,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3103 u116 116),(R (R Z6911 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z474,Z4394,(R (R (R Z7654 u52 52) u85 85) u116 116),Z474⟩,⟨(R u32 Z1533 32),(R Z5362 u27 27),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R (R (R Z6425 u52 52) u83 83) u116 116),Z2306,Z2306⟩,⟨Z3320,(R (R Z7023 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u77 Z705 77),Z4714,Z7780,(R u77 Z705 77)⟩,⟨Z1797,Z5540,Z1797,Z1797⟩,⟨(R u48 Z2457 48),Z6644,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3557,Z7148,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,Z7288,(R u1 Z104 1)⟩,⟨Z1138,Z4942,Z1138,Z1138⟩,⟨Z2023,Z5850,Z2023,Z2023⟩,⟨(R u113 Z2924 113),(R (R Z6834 u89 89) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z326,Z4198,Z7562,Z326⟩,⟨Z1351,(R Z5137 u27 27),Z1351,Z1351⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3151,Z6957,Z3151,Z3151⟩⟩,⟨⟨(R u11 Z513 11),Z4458,(R (R (R Z7675 u52 52) u85 85) u116 116),(R u11 Z513 11)⟩,⟨(R u32 Z1576 32),Z5422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2339 77),(R (R (R Z6470 u52 52) u85 85) u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4752,Z7801,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z5584,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2487 112),(R Z6676 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3645,Z7169,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z177,Z3986,(R Z7504 u85 85),Z177⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨(R u48 Z2048 48),Z6002,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,Z6866,Z2988,Z2988⟩⟩,⟨⟨Z374,(R Z4266 u27 27),(R (R (R Z7599 u52 52) u83 83) u116 116),Z374⟩,⟨(R u32 Z1425 32),Z5214,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z6208,Z2232,Z2232⟩,⟨Z3207,(R Z6980 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z605,Z4526,(R Z7704 u89 89),Z605⟩,⟨(R u32 Z1631 32),Z5454,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2376 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7098 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z920,Z4802,(R (R Z7822 u52 52) u116 116),Z920⟩,⟨Z1900,(R Z5661 u27 27),Z1900,Z1900⟩,⟨(R u113 Z2719 113),Z6731,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,(R Z7220 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z247,Z4054,(R Z7521 u89 89),Z247⟩,⟨(R u32 Z1218 32),(R Z4996 u27 27),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2105 u33 33),Z6066,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3046,(R Z6889 u85 85),Z3046,Z3046⟩⟩,⟨⟨Z405,Z4330,(R (R Z7624 u83 83) u118 118),Z405⟩,⟨Z1466,Z5322,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6384 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3254,Z7006,Z3254,Z3254⟩⟩,⟨⟨(R u77 Z660 77),Z4614,(R (R Z7724 u89 89) u118 118),(R u77 Z660 77)⟩,⟨(R u96 Z1656 96),Z5487,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6594,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3505,(R Z7117 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R Z1014 u52 52),Z4871,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1957 98),(R Z5702 u27 27),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2797,Z6760,Z2797,Z2797⟩,⟨Z3762,(R Z7241 u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3859,Z7274,(R u1 Z41 1)⟩,⟨Z1096,Z4930,Z1096,Z1096⟩,⟨Z2009,Z5787,Z2009,Z2009⟩,⟨Z2840,(R (R Z6813 u83 83) u118 118),Z2840,Z2840⟩⟩,⟨⟨(R Z299 u66 66),Z4146,Z7550,(R Z299 u66 66)⟩,⟨Z1309,Z5093,Z1309,Z1309⟩,⟨Z2169,(R Z6124 u85 85),Z2169,Z2169⟩,⟨Z3109,Z6915,Z3109,Z3109⟩⟩,⟨⟨Z479,Z4410,(R Z7658 u85 85),Z479⟩,⟨(R u96 Z1547 96),Z5379,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z6433 u83 83),Z2326,Z2326⟩,⟨Z3326,(R Z7027 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u11 Z741 11),Z4733,(R (R Z7784 u52 52) u116 116),(R u11 Z741 11)⟩,⟨Z1808,Z5549,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3564,Z7154,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3878,(R (R Z7490 u83 83) u89 89),(R (R Z139 u75 75) u83 83)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4946,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2027,Z5879,Z2027,Z2027⟩,⟨(R u113 Z2936 113),Z6848,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z344,Z4214,Z7566,Z344⟩,⟨(R Z1356 u89 89),Z5146,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2203,Z6178,Z2203,Z2203⟩,⟨Z3155,(R (R (R Z6965 u52 52) u83 83) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u11 Z525 11),(R Z4474 u27 27),(R (R Z7679 u85 85) u118 118),(R u11 Z525 11)⟩,⟨(R u96 Z1599 96),Z5430,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6480 u85 85),Z2348,Z2348⟩,⟨Z3394,(R Z7084 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4757,(R (R Z7805 u52 52) u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z5599,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6703,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3654,(R Z7203 u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z187,(R Z4002 u27 27),(R Z7508 u85 85),Z187⟩,⟨(R (R Z1196 u83 83) u85 85),Z4973,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z6016,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),(R (R Z6871 u52 52) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z380,Z4282,(R (R Z7607 u83 83) u118 118),Z380⟩,⟨(R u32 Z1432 32),Z5227,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u75 75),Z6220,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3222,(R Z6985 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R Z612 u75 75),Z4546,(R Z7708 u89 89),(R Z612 u75 75)⟩,⟨(R u96 Z1644 96),Z5460,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R Z7103 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z4814 u27 27),(R (R (R Z7833 u52 52) u116 116) u118 118),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5667 u27 27),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u50 Z2746 50),(R Z6737 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3704,(R Z7224 u83 83),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z258,Z4070,(R Z7534 u118 118),Z258⟩,⟨(R u96 Z1232 96),(R Z5001 u27 27),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R (R Z6078 u52 52) u116 116),Z2110,Z2110⟩,⟨Z3050,Z6894,Z3050,Z3050⟩⟩,⟨⟨(R u1 Z415 1),Z4346,(R Z7631 u83 83),(R u1 Z415 1)⟩,⟨(R Z1490 u13 13),Z5332,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2274 112),Z6391,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3262,(R (R Z7010 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4642,(R Z7729 u89 89),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5503,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),Z6603,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z1036 u83 83),Z4901,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1974 u118 118),(R Z5707 u27 27),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6793 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3821,(R Z7245 u89 89),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35605 ok35605)
