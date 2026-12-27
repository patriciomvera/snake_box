import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s12292 : Store4 := (node (node (node (node (node (lf 319503) (lf 64327135158341) (lf 8043492070646436053020) (lf 84670582964250)) (node (lf 10551960982613844549646) (lf 1777825) (lf 9298140893534214635566) (lf 115456103563300)) (node (lf 33538661834789) (lf 69827377979451) (lf 801725399422943244) (lf 115454224449606)) (node (lf 12819325103) (lf 3506497) (lf 84664811470868) (lf 12819325103))) (node (node (lf 43433863553039) (lf 5973401625) (lf 7527109337371195686940) (lf 84667361968154)) (node (lf 3154452519) (lf 1974445) (lf 9371927886321861476428) (lf 801732000519438374)) (node (lf 16577388711) (lf 69827243729007) (lf 91266847391756) (lf 16577388711)) (node (lf 2105533) (lf 3482023) (lf 4966400020) (lf 2105533))) (node (node (lf 14362787998) (lf 6241869901) (lf 8043537107742221467678) (lf 91264163037220)) (node (lf 3892674603) (lf 16175145169) (lf 8657616916) (lf 8187854890)) (node (lf 67624059232299) (lf 3449251) (lf 7382581260) (lf 67624059232299)) (node (lf 127557846040777) (lf 3539327) (lf 115456103563284) (lf 127557846040777))) (node (node (lf 981886983952629915) (lf 8523603999) (lf 8043681222930297585694) (lf 97864722563108)) (node (lf 3288719377) (lf 140204444672215) (lf 91268122705958) (lf 97863917453362)) (node (lf 4094074925) (lf 3490077) (lf 78073513148430) (lf 4094074925)) (node (lf 122059751022734) (lf 5829873772398985314328) (lf 747682205102555162) (lf 122059751022734)))) (node (node (node (lf 1384601) (lf 134704738771155) (lf 9371657643955939688476) (lf 7748434236359582302234)) (node (lf 270367) (lf 1908841) (lf 9371783757939645825076) (lf 127551536955428)) (node (lf 134702591025331) (lf 69277555056698) (lf 1107970178647539724) (lf 115456908869702)) (node (lf 12819226783) (lf 3391821) (lf 84666958954516) (lf 12819226783))) (node (node (lf 113261375897743) (lf 8120901657) (lf 8855274910680699322396) (lf 1098962979258941466)) (node (lf 100067236446375) (lf 16980517069) (lf 10805583884) (lf 945847186716409894)) (node (lf 3825639449) (lf 115457138711704186634616894) (lf 97861232902156) (lf 3825639449)) (node (lf 9445588753034933305504) (lf 3424633) (lf 97861232902164) (lf 9445588753034933305504))) (node (node (lf 1515673) (lf 6241755165) (lf 6862999530218191224862) (lf 1107976775717404708)) (node (lf 11068316686594672508940) (lf 65978550091828) (lf 88521021145114) (lf 115456103563306)) (node (lf 67623924949035) (lf 3375377) (lf 135247849963532) (lf 67623924949035)) (node (lf 6040436811) (lf 6862891436130552741904) (lf 747682203089272858) (lf 6040436811))) (node (node (lf 51129237069845) (lf 17114587351) (lf 8043744273325080887326) (lf 7382532132)) (node (lf 7583703057) (lf 139654621749430) (lf 747675606019325964) (lf 945853786470629426)) (node (lf 8389107757) (lf 3440927) (lf 747675611656667150) (lf 8389107757)) (node (lf 5436416017) (lf 8043492068447412797464) (lf 8560036932408750424090) (lf 5436416017)))) (node (node (node (lf 42333143965709) (lf 65426781003847) (lf 8043555121041219354652) (lf 84667093516314)) (node (lf 1319071) (lf 136905372803273) (lf 8043699252721969889338) (lf 91264163069990)) (node (lf 1499191) (lf 68727732084797) (lf 4697915404) (lf 1108019656671526986)) (node (lf 466993) (lf 3375457) (lf 84670582833172) (lf 466993))) (node (node (lf 10035389090458612408332) (lf 67626206978123) (lf 8043699236229295472668) (lf 945840591525789722)) (node (lf 1384489) (lf 138554572898476) (lf 88521021014028) (lf 97861501337642)) (node (lf 8120639513) (lf 1056895) (lf 97864722563084) (lf 8120639513)) (node (lf 5637767237) (lf 3391869) (lf 4966629396) (lf 5637767237))) (node (node (lf 50029859676187) (lf 16980353237) (lf 7379535385880762466334) (lf 4966400036)) (node (lf 61026049810447) (lf 139104664330421) (lf 945844442769276954) (lf 97861233049650)) (node (lf 104466222637234) (lf 3490065) (lf 78072707710990) (lf 104466222637234)) (node (lf 12249052440094493458444) (lf 8043492064049366286352) (lf 84667093254170) (lf 12249052440094493458444))) (node (node (lf 85837127663781805736280076) (lf 761937) (lf 9371927861033094037534) (lf 115454224416804)) (node (lf 3624304691) (lf 66528440393833) (lf 78070291742732) (lf 1107983373056262194)) (node (lf 4228341807) (lf 3391789) (lf 78070291972110) (lf 4228341807)) (node (lf 50033618231379) (lf 9372080980121890029592) (lf 747682208726433818) (lf 50033618231379)))) (node (node (node (lf 41784394874893) (lf 16577650899) (lf 8043591149838238384156) (lf 84669777870874)) (node (lf 2953117733) (lf 136355549880520) (lf 9150566947541339553850) (lf 1107976775717437478)) (node (lf 12282388647) (lf 14020102025499227422780) (lf 91264028819468) (lf 12282388647)) (node (lf 1564857) (lf 3490145) (lf 91264163037204) (lf 1564857))) (node (node (lf 46732801155093) (lf 67626072629275) (lf 9150566931048665137180) (lf 1044919784133427226)) (node (lf 128105521160359) (lf 69276682272814) (lf 747686058359308302) (lf 4966613034)) (node (lf 16711622837) (lf 2105599) (lf 115454224416780) (lf 16711622837)) (node (lf 47284235075655) (lf 3506557) (lf 8187854868) (lf 47284235075655))) (node (node (lf 49481915809819) (lf 8523604059) (lf 8855274911780210950174) (lf 97861232902180)) (node (lf 96768768655502) (lf 2023543) (lf 1098966830100152346) (lf 97861501501490)) (node (lf 4094124085) (lf 3490073) (lf 78069889269774) (lf 4094124085)) (node (lf 43435743043599) (lf 9371783738148436525072) (lf 1098962979258662938) (lf 43435743043599))) (node (node (lf 52228882915343) (lf 1810649) (lf 9371927868729675431980) (lf 115454224449572)) (node (lf 12215287987) (lf 9445854497302812229816) (lf 2818736140) (lf 115454224449604)) (node (lf 8523341879) (lf 3375425) (lf 78072708104206) (lf 8523341879)) (node (lf 14363033811) (lf 6862900449926877265948) (lf 945840589646413850) (lf 14363033811))))) (node (node (node (node (lf 581647) (lf 46734814781461) (lf 8855148809891132719132) (lf 801725400631099418)) (node (lf 10671579279) (lf 2105553) (lf 9371927869829187059758) (lf 1108000964973576228)) (node (lf 29140480991253) (lf 68727731871803) (lf 84667093172236) (lf 8187887686)) (node (lf 17114325179) (lf 3522881) (lf 747682203089190932) (lf 17114325179))) (node (node (lf 95668115996815) (lf 5973385289) (lf 7600896313666168111132) (lf 945840589646643226)) (node (lf 3691372583) (lf 2072781) (lf 9372063002007264231514) (lf 91264163282982)) (node (lf 9076653869361651925158) (lf 69827243663455) (lf 91267652698124) (lf 9076653869361651925158)) (node (lf 1515681) (lf 3506545) (lf 115454224187412) (lf 1515681))) (node (node (lf 10330573028833030774804) (lf 8389369947) (lf 6862963501421172195358) (lf 91264431472676)) (node (lf 3892690987) (lf 1153054011328954544) (lf 10805526548) (lf 115454224449578)) (node (lf 67624059232283) (lf 3482023) (lf 135247849668620) (lf 67624059232283)) (node (lf 50033081294923) (lf 6862873421732043227152) (lf 115456908869652) (lf 50033081294923))) (node (node (lf 119859250970779) (lf 14967070935) (lf 8043699237328807100446) (lf 4698177572)) (node (lf 3288702993) (lf 140204444672183) (lf 91270270205990) (lf 1107983372787466290)) (node (lf 4094074909) (lf 3522845) (lf 747675608032788494) (lf 4094074909)) (node (lf 5436465229) (lf 6862891440528599253016) (lf 747682205236772890) (lf 5436465229)))) (node (node (node (lf 11342651537) (lf 134705007206611) (lf 6862945485923151052828) (lf 8560090975604278968346)) (node (lf 270365) (lf 66528037642313) (lf 8043618185729653817398) (lf 135247849963556)) (node (lf 134702859460787) (lf 69277487677498) (lf 84670582833164) (lf 127551536955462)) (node (lf 516153) (lf 3539285) (lf 84667093172244) (lf 516153))) (node (node (lf 1187857) (lf 16711885015) (lf 9150422815860589019164) (lf 1107970178647900186)) (node (lf 11678318759) (lf 16980517037) (lf 88521021857818) (lf 91267652960294)) (node (lf 8120639541) (lf 140754603131102) (lf 97861501337612) (lf 8120639541)) (node (lf 46734412161093) (lf 3449251) (lf 97861501337620) (lf 46734412161093))) (node (node (lf 1777817) (lf 8389369885) (lf 8043591150937750011934) (lf 91267652698148)) (node (lf 12617908397) (lf 139104933028053) (lf 801729254693158938) (lf 115456908869674)) (node (lf 67623924949019) (lf 3408145) (lf 747675606019375118) (lf 67623924949019)) (node (lf 44535388921925) (lf 8043483056850111528976) (lf 84665214205978) (lf 44535388921925))) (node (node (lf 33537051025421) (lf 778333) (lf 8855419026968287068190) (lf 135247849619492)) (node (lf 11879702697) (lf 136356019486902) (lf 78068144259084) (lf 1044932977467654194)) (node (lf 8389107741) (lf 3490079) (lf 801718802353307662) (lf 8389107741)) (node (lf 7583965201) (lf 8043618169236979400728) (lf 747682207921127450) (lf 7583965201)))) (node (node (node (lf 42334217707533) (lf 12618104422856315822162) (lf 9297933718055750565916) (lf 84667361951770)) (node (lf 1319069) (lf 136905372803241) (lf 9371873833230728282170) (lf 91264431505446)) (node (lf 65424633258023) (lf 14020102025499227619420) (lf 8187576332) (lf 135248118464586)) (node (lf 1056825) (lf 3408225) (lf 4697915412) (lf 1056825))) (node (node (lf 11879456911) (lf 67626072694859) (lf 8043708243428550230044) (lf 9076743924857162055706)) (node (lf 57727112241189) (lf 69826572574799) (lf 4697890828) (lf 945853783786012714)) (node (lf 12416639157) (lf 1056893) (lf 4698177548) (lf 12416639157)) (node (lf 5302198343) (lf 3416479) (lf 115454224416788) (lf 5302198343))) (node (node (lf 50031738724379) (lf 14832803997) (lf 7527109338470707314718) (lf 115454224187428)) (node (lf 91277957943850287122137102) (lf 138555110105300) (lf 945840592800858138) (lf 97861501485106)) (node (lf 104466222637210) (lf 3522833) (lf 747675606019506190) (lf 104466222637210)) (node (lf 14765654221) (lf 9371720687753653223440) (lf 84667361689626) (lf 14765654221))) (node (node (lf 85837127663781805736230924) (lf 106390194915959185433296928) (lf 8043618178033072422952) (lf 7382548516)) (node (lf 3892740147) (lf 113643749955258445145505848) (lf 945833992576417804) (lf 134148203790404)) (node (lf 4228341791) (lf 3359023) (lf 78072707891214) (lf 4228341791)) (node (lf 5772050515) (lf 6198817663272125448220) (lf 801725399423074330) (lf 5772050515)))) (node (node (node (lf 1171471) (lf 1108007568621101266) (lf 6863008536317934354460) (lf 1098962979258925082)) (node (lf 3489988645) (lf 136355079848104) (lf 9298140900131284402234) (lf 801731997700866086)) (node (lf 135801968418983) (lf 14020102025498824769596) (lf 91264163037196) (lf 135801968418983)) (node (lf 1564849) (lf 3514795) (lf 91264431472660) (lf 1564849))) (node (node (lf 12215107736) (lf 122060556427474) (lf 9298140883638609985564) (lf 1098962979259269146)) (node (lf 15637749927) (lf 13577380161132323012656) (lf 88520216068110) (lf 8187838506)) (node (lf 12416524441) (lf 2105597) (lf 7382548492) (lf 12416524441)) (node (lf 1646665) (lf 3539325) (lf 115454224449556) (lf 1646665))) (node (node (lf 120409073901723) (lf 6376087583) (lf 9150422816960100646942) (lf 97861501337636)) (node (lf 104465417232526) (lf 69277286588502) (lf 1107974029354909722) (lf 945853783786176562)) (node (lf 4094124077) (lf 3522841) (lf 78070023487502) (lf 4094124077)) (node (lf 61028197556239) (lf 8043735258429244735504) (lf 1107970178647621658) (lf 61028197556239))) (node (node (lf 52231030431771) (lf 1810641) (lf 8043618181331607306286) (lf 7382581284)) (node (lf 12483723443) (lf 9445854497302006923448) (lf 4697784332) (lf 8187887684)) (node (lf 8523341871) (lf 3408193) (lf 78073513410574) (lf 8523341871)) (node (lf 14631469267) (lf 7379409283991684235292) (lf 1044919782924959770) (lf 14631469267))))) (node (node (node (node (lf 581671) (lf 64327135158293) (lf 9150296715071022415900) (lf 801725400765317146)) (node (lf 12819095695) (lf 1712289) (lf 9372080992216517935150) (lf 115456908869668)) (node (lf 64324987412517) (lf 69827243499579) (lf 1044919782924828684) (lf 115456103563334)) (node (lf 12819292335) (lf 3547567) (lf 84665214124052) (lf 12819292335))) (node (node (lf 113260302041231) (lf 5973385241) (lf 7822257242551085383708) (lf 1044919782925189146)) (node (lf 29689901285415) (lf 2072749) (lf 9372081016405773746266) (lf 945847186716393510)) (node (lf 3825655833) (lf 69827243663423) (lf 4697964556) (lf 3825655833)) (node (lf 1450145) (lf 3539313) (lf 7382319124) (lf 1450145))) (node (node (lf 1261056277933719577) (lf 6241869853) (lf 8043555122140730982430) (lf 945847186716147748)) (node (lf 33538124898341) (lf 2007157) (lf 88521021095962) (lf 135247849668650)) (node (lf 67624193450027) (lf 3514795) (lf 8187887628) (lf 67624193450027)) (node (lf 5235114059) (lf 8043465042451602014224) (lf 135247849963540) (lf 5235114059))) (node (node (lf 15944730714125) (lf 17114587355) (lf 8043708244528061857822) (lf 4966613028)) (node (lf 3288670225) (lf 136905775308983) (lf 135250735743094) (lf 97864722759730)) (node (lf 8389107765) (lf 3359007) (lf 747675608435441678) (lf 8389107765)) (node (lf 5436465169) (lf 8043483061248158040088) (lf 747682205505208346) (lf 5436465169)))) (node (node (node (lf 109962438312080) (lf 134155184308437) (lf 8043537106642709839900) (lf 801725403449671706)) (node (lf 270361) (lf 66528037642281) (lf 9298140897932261146678) (lf 8188182564)) (node (lf 103366442524850) (lf 2072701) (lf 91262015537164) (lf 135248118464582)) (node (lf 499769) (lf 3359063) (lf 84667361607700) (lf 499769))) (node (node (lf 82209907429036952849072140) (lf 14564384921) (lf 9297996768450533867548) (lf 84670583193626)) (node (lf 12215189671) (lf 16174915757) (lf 134151224172660) (lf 97861098684458)) (node (lf 3825541145) (lf 1153061708849987774) (lf 945853783786012684) (lf 3825541145)) (node (lf 5100863557) (lf 3539321) (lf 97863917256724) (lf 5100863557))) (node (node (lf 1269787) (lf 14832853205) (lf 6863008537417445982238) (lf 4563746852)) (node (lf 1433647) (lf 139104933028021) (lf 88521021407258) (lf 135247849963562)) (node (lf 67623924883483) (lf 3440913) (lf 78068144308238) (lf 67623924883483)) (node (lf 51132458688581) (lf 9371648630159615164432) (lf 801725399423025178) (lf 51132458688581))) (node (node (lf 51129237069837) (lf 778329) (lf 9150566932148176764958) (lf 8187838500)) (node (lf 11879702673) (lf 139654554370230) (lf 801718802353078284) (lf 1044932978272960562)) (node (lf 12685107381) (lf 3424553) (lf 78069889318926) (lf 12685107381)) (node (lf 14027448521) (lf 9298140881439586730008) (lf 9002758790178584969242) (lf 14027448521)))) (node (node (node (lf 42334217805837) (lf 12618104422856315822150) (lf 9371720694350722990108) (lf 945840589646626842)) (node (lf 1319065) (lf 132506789159081) (lf 8043735281518988918842) (lf 945847186716180518)) (node (lf 93696104730989123407855654) (lf 14020102025499227619388) (lf 91262283989004) (lf 115456909099090)) (node (lf 96718788214909369626001440) (lf 3440993) (lf 4966350868) (lf 96718788214909369626001440))) (node (node (lf 29139004497941) (lf 50033349713947) (lf 8043735265026314502172) (lf 945840592331096090)) (node (lf 10920940896786848227366) (lf 69826572574767) (lf 10805526540) (lf 97863917256746)) (node (lf 16711622839) (lf 1056889) (lf 7382532108) (lf 16711622839)) (node (lf 5839069255) (lf 3441021) (lf 7382548500) (lf 5839069255))) (node (node (lf 50031738740763) (lf 14832738461) (lf 7822257243650597011486) (lf 7382319140)) (node (lf 97318524477583) (lf 136355885252788) (lf 1157540563290570778) (lf 97863917404210)) (node (lf 103366643826842) (lf 3408153) (lf 78068144439310) (lf 103366643826842)) (node (lf 1695823) (lf 6862999522521609830416) (lf 945840589646364698) (lf 1695823))) (node (node (lf 120958896832669) (lf 1827037) (lf 9372080988917983051816) (lf 135247849635876)) (node (lf 3892756531) (lf 113643749955257345633878072) (lf 78073512968204) (lf 135247849635908)) (node (lf 8523341883) (lf 3391797) (lf 78070292185102) (lf 8523341883)) (node (lf 6040485971) (lf 6346391615862070296604) (lf 84666959085594) (lf 6040485971)))) (node (node (node (lf 2080514063) (lf 5973401685) (lf 8043600157037493141532) (lf 1107970178647883802)) (node (lf 3490021413) (lf 2072817) (lf 9371927876426256826426) (lf 801731997835083814)) (node (lf 16577388723) (lf 1153060609204125884) (lf 91264431472652) (lf 16577388723)) (node (lf 1564833) (lf 3539297) (lf 4563746836) (lf 1564833))) (node (node (lf 14362591384) (lf 122060556427418) (lf 9371927859933582409756) (lf 1107970178916728858)) (node (lf 32438747504683) (lf 111225898279995991730552880) (lf 88521021014036) (lf 4966629418)) (node (lf 16711622825) (lf 2105593) (lf 135247849635852) (lf 16711622825)) (node (lf 57729259987013) (lf 3359103) (lf 135247849668628) (lf 57729259987013))) (node (node (lf 102265185861787) (lf 8523604055) (lf 9297996769550045495326) (lf 945853783786012708)) (node (lf 104465350049934) (lf 69277286588470) (lf 88521021800474) (lf 97864722726962)) (node (lf 4094124061) (lf 3375389) (lf 945833992576598030) (lf 4094124061)) (node (lf 61029271330831) (lf 9298140877041540218896) (lf 84670582915098) (lf 61029271330831))) (node (node (lf 10551960982613844549658) (lf 2105565) (lf 9297996778346138517550) (lf 8187887652)) (node (lf 12483739827) (lf 9445854496202495295672) (lf 8187445260) (lf 115456908869700)) (node (lf 8523341855) (lf 3440961) (lf 945833992576909326) (lf 8523341855)) (node (lf 14631485651) (lf 7526983236581629083676) (lf 84669777657882) (lf 14631485651))))) (node (node (node (node (lf 1253521) (lf 102762974726248130400632852) (lf 9297870667660967264284) (lf 801725401033752602)) (node (lf 1318945) (lf 9445732885817342951584) (lf 8043618184630142189620) (lf 127550731649060)) (node (lf 93091568025198314593337364) (lf 69277555056730) (lf 84669777526796) (lf 1108000964973576262)) (node (lf 17114325175) (lf 3490121) (lf 801725399422943252) (lf 17114325175))) (node (node (lf 113261375783055) (lf 5973286937) (lf 8043618171436002656284) (lf 84669777887258)) (node (lf 100617059377319) (lf 1679533) (lf 9372081032898448162936) (lf 91267652943910)) (node (lf 3825639465) (lf 69826975227999) (lf 135247849406476) (lf 3825639465)) (node (lf 2105521) (lf 3408249) (lf 8187625492) (lf 2105521))) (node (node (lf 10330573028833030774804) (lf 8389369933) (lf 6862972508620426952734) (lf 91266847391780)) (node (lf 24741897609229) (lf 68727597867061) (lf 747686059164614682) (lf 8187887658)) (node (lf 32439015923739) (lf 3547567) (lf 115456103563276) (lf 32439015923739)) (node (lf 6040420427) (lf 5829873768000938803216) (lf 8188182548) (lf 6040420427))) (node (node (lf 33537051025429) (lf 14967038159) (lf 8043735266125826129950) (lf 115454224400420)) (node (lf 7583703081) (lf 139654621749462) (lf 78067741605900) (lf 945853785665323058)) (node (lf 4094009373) (lf 3408159) (lf 7748380186566983991310) (lf 4094009373)) (node (lf 5436448785) (lf 6862900447727854010392) (lf 7748380193164053757978) (lf 5436448785)))) (node (node (node (lf 24740957921293) (lf 1761367) (lf 6862963500321660567580) (lf 9076599809669085937690)) (node (lf 270353) (lf 65977744687144) (lf 8043681238323460374586) (lf 91264028852262)) (node (lf 134153036562613) (lf 68727732084829) (lf 2818867212) (lf 115456908869706)) (node (lf 499761) (lf 3424599) (lf 1044919782924828692) (lf 499761))) (node (node (lf 10035389090458612408334) (lf 1794139) (lf 9371783744745506291740) (lf 8560235090792355086362)) (node (lf 12215238823) (lf 16980222125) (lf 10805583994) (lf 97861232902186)) (node (lf 8120639529) (lf 140754602934462) (lf 97863917256716) (lf 8120639529)) (node (lf 5637734469) (lf 3375485) (lf 8187838484) (lf 5637734469))) (node (node (lf 32437673631771) (lf 16980353243) (lf 8043600158137004769310) (lf 4697964580)) (node (lf 61026049810471) (lf 136905641074869) (lf 945840589646340122) (lf 135248118464554)) (node (lf 105015911276699) (lf 3457297) (lf 78070291791886) (lf 105015911276699)) (node (lf 42336231399437) (lf 6862900443329807499280) (lf 84666959036442) (lf 42336231399437))) (node (node (lf 85837127663781805736280084) (lf 761945) (lf 9298140884738121613342) (lf 4966629412)) (node (lf 1466419) (lf 2039929) (lf 78069889089548) (lf 97864723054642)) (node (lf 12685107357) (lf 3522857) (lf 78070023536654) (lf 12685107357)) (node (lf 1728595) (lf 9371927857734559154200) (lf 9076545766473557393434) (lf 1728595)))) (node (node (node (lf 41784394776589) (lf 14967038163) (lf 6862999529118679597084) (lf 1044919782925172762)) (node (lf 1319057) (lf 136904835670185) (lf 8855419042361449857082) (lf 91266847424550)) (node (lf 12416639143) (lf 114852675792889672658288700) (lf 801731996492808204) (lf 135248118464622)) (node (lf 1564861) (lf 3473761) (lf 91262283989012) (lf 1564861))) (node (node (lf 46731190542357) (lf 67626072694811) (lf 8855419025868775440412) (lf 9076843004048964386842)) (node (lf 11879653543) (lf 69276749652014) (lf 725164211931660302) (lf 4698177578)) (node (lf 12416622761) (lf 1056881) (lf 4966629388) (lf 12416622761)) (node (lf 5839118407) (lf 3473789) (lf 135247849635860) (lf 5839118407))) (node (node (lf 49481915793435) (lf 6376087639) (lf 8043618172535514284062) (lf 97861098684452)) (node (lf 104465417232550) (lf 138554908508340) (lf 88521021702170) (lf 97864722710578)) (node (lf 104466155454618) (lf 3424537) (lf 801718802353258510) (lf 104466155454618)) (node (lf 61028197556295) (lf 8043618164838932889616) (lf 84669777608730) (lf 61028197556295))) (node (node (lf 34636696870927) (lf 1826977) (lf 8043618180232095678508) (lf 8187854884)) (node (lf 102266796671155) (lf 136905775554793) (lf 91262015406092) (lf 8187854916)) (node (lf 4228309023) (lf 3424567) (lf 945833992576860174) (lf 4228309023)) (node (lf 6040502355) (lf 6641539521041959993372) (lf 84667093303322) (lf 6040502355)))) (node (node (node (lf 43432789811215) (lf 8120901719) (lf 7379535384781250838556) (lf 84670583177242)) (node (lf 1368103) (lf 1974477) (lf 9371873843126332932172) (lf 801731998103519270)) (node (lf 12819292327) (lf 2089087) (lf 945847186716147724) (lf 12819292327)) (node (lf 1548449) (lf 3457393) (lf 4697964564) (lf 1548449))) (node (node (lf 14362787992) (lf 6241869909) (lf 6862945487022662680606) (lf 91264028819492)) (node (lf 3087368235) (lf 13577380161131920359472) (lf 4697890836) (lf 115454224416810)) (node (lf 1531963) (lf 2105585) (lf 8187854860) (lf 1531963)) (node (lf 12101532535098593321030) (lf 3383707) (lf 8187887636) (lf 12101532535098593321030))) (node (node (lf 119857371906203) (lf 6375989279) (lf 9371783745845017919518) (lf 97863917256740)) (node (lf 3288719401) (lf 69277219209270) (lf 91264028819489) (lf 945853783786209330)) (node (lf 8389107771) (lf 3391773) (lf 1044913185855143950) (lf 8389107771)) (node (lf 14899871951) (lf 9371927853336512643088) (lf 6567788572444494970906) (lf 14899871951))) (node (node (lf 86441664369572614550798350) (lf 1810593) (lf 9371783754641110941742) (lf 1044950569250865188)) (node (lf 1482805) (lf 69827377979483) (lf 747682203089190924) (lf 8188182596)) (node (lf 12819325111) (lf 3473729) (lf 945833994456023054) (lf 12819325111)) (node (lf 1744981) (lf 7822131141761518780444) (lf 1107970178647670810) (lf 1744981))))))
set_option maxRecDepth 524288 in
private def p12292 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x117e22f8303060211c222fc45f08ad11b601b84bc87a7033401143c18976001425c4339834e0d1c3ba407b84e60d1c017407780ee0ec2032c06503d603a41c1819500d20d641ad406581d20192021c0e9045204c40b5804300cb01ec03c819506a20d64236404382d6092c0f580e9045204c41c1827300ee0d1c19c8065008505de0488457012605f40bb828d05c6122a1c0c35906a2089c3bb432d8502024409681290882112c167813c864f0a040d1809107820eec18a82d905f20b14165877885c309dc0ce82e106590c5e171828c857b04b4072819507020d4439641358122024c02782e3051a025c1e881eb02ba0a040d1808707a60bec09a876f08de0a2416284e5062e0edc1dc839f07320c9c15e42e384ee0674171832c8ef709dc0ce832e8ef30c5c237477783d21dd61ad872d80ca00c21c0c0e50e590d161678434801b0a440064213868a0e041094773812e02441e780e908b11dc6048809308b60144215445d8122024c22e43e38122024c04a83e300a20f9a236c33900ca0d6a21cc439009e11b23b7c04f049611ba1f4c091012602541f4804f07c90dae092808186d602023b6c09101260c14180843a8ec3024404982ff08bb1d8422e476b82720b3c17e4769840607d21aec10301e50d4e04b8091004501f6037807d06a60d72396c35b06ae1cb209bc097012a02c40064133826e04cc056476781f205b407e42bd81d207ac15e43b1826208a402283b1005d0a6616782988ecb02bc05680f901fa06040758137021606a23b1c11f015d1d760e781ac8e4f08cc0fa425584aa01d209dc13b0075161e0de81ae86e3024404a875c80bb054402e422b84560bea14bc21903f104f609e82968193092c0e9835f06e20c64038814d019106860d08726850f068414341a9834206a20abc149029a161a0aac155032e055a0dcc211037111fe067847e887710ec237476180a210b223dc47d08fe0bfc23d4445829203ca102c20503e9110e2188463009e12421fac3f5088a014c221475f829a030a21dc49b009e10ea3aec11900751d6e06880c288bf0bfc22f4759842207ca3abc2d906290b6e19082da8eab05240614753839e07123a8c1d3067d1d3e11981f68e9b11ec18084808e97052438f4749819e02fa097c0c7025d189e06380988aa7052407a424d849a08f206cc0d901b603ac05644d583fe08bc0fd44d1800a1b421d9c4d509a206a21d5c113014908b601d822d04350ea60028626826b04d417c439d800a198a1cdc0030aa502e605c811701590e5e05d80aa872b075c0dc436b86d606521c9c0050c490e4608880b10159039e060809d027e039a1c7c10301e10e26088838581860334057434f823202ba1a0c11901f904be04c80bf0162033405540e781fe03ea046c23503ed022e073812e808702340214073811601ca141c3330505011e1128046867b0ccc1a74165866a0592194c33d06810a5e19e829685eb0cd417a4071811601c2037c08b00dd0c561988328811f0ccc18a4031811e00c2016c08f00590afe19b82be808b0234022431786660c5a18dc33306350c4e199831286330ccc18c42bb866e0aea1b1c38506c50e1e1cd838686d70e6c1b5438187560e3a1bbc3ab06ed0dfe1d9838884e70e74139437d872e09ca1a2c39504e50cfe1c9827286770e44139419587020652044c37f032901f6044807c80ff022403f402f811e00ba040c0890101094619d82508673023c1a242b1866e0ac2161c33f05850bf619e82fc85f70cf417d42f9867a0be2197c339065d0cb619c832c86570ce4195431d86760c721b6c0b5032a0df41d5836c8707065413983a907050de61bc81948e8f06541c28382877f020c012419b817e028404c40dd8466072206cc0d9033603721b9c3bf06e51d16004803a8e870c8418547418472072239fc23703ed1cf606380c08e77033406147398106010239bc08300c51cd608880f48e670c8415c4731810600a220ac1bd0359102611c81c6808f022c01b812d008d0af619b82bc84a30b44128831c87a70cec09c82cd05f101d60498074869f05ac18c4043826208a4139834f00850d461cd8350868b03a40f5802c80e7092c1a2807286c30e6c1b0428d851a10f4217805508110a361e9845f00a21272097c28d025e0e861d082be87a7014c0278470879b05340604015882a0f3400a83d2882b004400984148e5f0654022837d06af0eac1ab472d86fa0652395c08d008e00c41d8c35707560d321acc39b06b101ce0b5807282cb0b1c0b243a784e601fc1a9839086cb09cc1a7c35707560e521a1c343069d0d4e1df8364836b06d40d74347868e0d4a1cfc343073d0dbe1a3836e86b7023402342b181d207ac15f416582ca0c6a141c16b04960bd418d827d874e074e1d983b0834f0d1c1ad41a186760cfc141827d034e068406581d305610d161b0834507720c6a394c08300bd104e0e781c686830a4c17e416982d2057c0ad841282d3103c0b4842c85e70654179834106f91c9e049816f02fe06a21bdc37b03290ea61a3839c86830d041d4437187660dc21ccc345073209ca1dec3bf07791c9634282350cf90dd61d983748d5b052c3564297852e0bf21afc3b306bd0e860ca839f07420dfa1c6c3bf0719080610081f48e470414390c0b301351c7e08980f48e3b0414079471b83ae072238cc0cf0185) (ReplayFast.packedGroup 6 0x1fc114803700d6019c04b83d7010e0a140d2807305120b0a039c33505060bd424d83ad05561d1c0718476808700dc0358067012e0f5c04a80150502068c0438177008612b417e8289056a125c194800c808700540bb803700d6019c04b83d7012a0fac0488457010e024c3bd828d0662079424b80e900ca1d1c13782250776125418d82cb093500de0358067012e0f5c04a83eb0122115c00a80870126064c0928131025201f403f848705c60a341308043059a0b3c06584950496089401b831b00e60ee40078011073211dc22181eb055a125a021c09507d604c403f812d08e6064414081a3033e09fc1948497063a010c065406b833e09fc162806b063a126a035c2c5012e0f5c035847701c6010c24b82810346050403f82fd06520a4409b847282830b140d1819f028101ae162809707ae0a040d1819f054a032c03580e501d211cc24b832900fe0506163810f090d01ae15280cb00860a8424b404384960ccc033809707ae02541f5809108ae005414081a3010e024c02181eb00fe0bf40bb828905620e8c1d2839f06a21d1c0a0812508e601f409e82e3091e0a34113826106f9019e00a818d031e059c035816300ce05ac23b848709360aac24b809707ae07ac04a83eb050200c43958351044a08a41d1849500fe0afc144876a85d30c6c0f38750856b03a40f583a08567024c04b83cb084e005407180e908220aac12842a385521d820e8c1e700220cfc1bf81d081f7024400a829d0072014412283e3058a0b2c16684550892089401b8129054500e600a829d07c60b1404880930ef60a3407d82cb059a109420b823f044a04a401c82a3898608dc103838b034e0d6a07dc09101260fe40be825b012e0f2414081a3012a11743b0824306260ebc1db83bd073e0c5416c82fb05120ac407d8428853b0b1400a82810346025c0488093012a014c02a83c70ef60a34182825902ea0a74203815f011e0ebc1db83bd073e0c5416c82fb05120ac407d8402853b024404a809307c20b2c16683ff07ee00e426141078122024c00a877b051a10040b983e9058a021c0a1876d02960b2c1668435083204a401c837b06ea041a128c091012610dc027846a83cb038408a4141825a00c40358746822b0a040d182fb012e025407dc2930019038614281a505ee0b0a03fc01500fe1262065c0150122024c21d407f8122024c21c407d802a0244049848b089a014420d4061818e027200ac0910126018400a84c880e308640fe401580e20244049806109ba09dc0cf827f033a0cbc03e8015063a01fc065847b060a0382065c0cb09ad038623d8303090901fe048809300c2135c03f84db0642120c065c0d107a612da03fc0910126018426c84d709560a040d18087050a069404a82d900fe132c0a4847b07d6126c24e817b01c20ad40678311092e131c161828901560bcc194849880ff0244049806109ae032c03f848281970244049806109ae032c068874c81970244049806109ae0c8c19284ab010e0254065847b08ae0fac24d80e1019e0c441b584c70236122a065c0910126018426b8301090201fe06783b3098d01c6048809300c213740cf827f034a06743bd807d002a0c7403f873b01960c1426b80db0642006c03884da819705040a280910126018426c82810346025406584db05f203ec181830f08be0fbc2518229019a12ac04381a5033a135c06d87330036097c0f283a681f70244049806109b602541f884a705e204c40d2819d01ae12ac043809f01fa029c23a80e506d9032e0d2819d01fa046c06b407f8122024c03084dd0122024c03084cb02921cea038c2d90122024c03084dd033e09fc0d2819d012a0c7c03e8015063a01c40a281490602132c1f6846f04c201fc1b4837701ae027c08d848d024a0452038c0910126018426c8457084e126c0be826104960c4403f836706be01c4007801108ee0a9c248401584a201f4048809300c200541a0829f054203ec23b401584a201f4048809300c213740a08091012601840a484cb002a0c0414281a5033a135c19082b309b60b0c17b82e90236131c06b80cf053a120200ac2c50126067c0d2843d002a1294125831b07720d84038800f019611e200ac0910126018404b82a3054a128400a84b085670244049806109ae02440498061099a071c0e482b3086e004425843b3823603f21a0c0910126018424e8497099a135c15981c884a30244049806109ba068c0cf81a5033a09442658341098e0f0c1e282ff099a135c06b8233019e11f425c83b2878b131c0d2819d09ae035c23f43c38122024c03084dd0346067c0d2819d07860244049806109ba0c0c182834104a2132c0cf84b9098e06940ce84d701ae033c24243418122024c03082510682132a1e1c3b30466133216fc32105bd0946048809300c21374128814901810946048809300c213740a4807d09620244049806101f6003c21782ff054610b207dc0930962004c007842080fb0244049806109ba09441e2807d01f6132a03ec0970122024c04a8149079e0f0c1e483d907aa096c122817d006a058c03e43c581fe024404980610976027426242518122024c03084dd012e067c04a83cb078a0f5c1ef81490602132c1ee80fb04a211b41ed44bb8122024c03084c5018e12c225cc0fb04a207ea1e9c09701220f4a238c233038d0bce098822905e5)) (q (ReplayFast.packedGroup 6 0x25c1e481e9083e0a5400e4035802a00b40288039012e024c1e4825b001a0f8c0988229066a09dc0488087033a00d40f384210552117401b804385fe01ca01bc0510126025c1e4808707c6096c01c803503ce1084154845d055a05a401b83188073024c121824108ba0aa4210403581ca00be032807a8037025c04983c9010e09c40f38421055a0aa40b4845d0e8e0eec18c400f802a00b404b809101260f3c1fc877b051a006c01781e703d6114c22c82ad07ea003c25a401b802a00b40488093051a00bc12c83f9048a00341f18229066a021c0cf827f07320ee400d402f833e09fc18e8760803f07ac19c8272803b0a140d282c280370cf418e845c801b00b400a82810346025c0488087012602540068051048a014c1e783e708b6007400f813d05fa0ca42288289003611643b98227066e0ac41d183810732049412c831700f9007e00e802d002a0034028809100a6116c14281a5003e1dcc14982c2803f0b140068015005a014c028809108b603ec22e816b048a0c6c1db839f075e0ef4049877b051a1d8412c801d012e0f3c14081a3003e062c18a82d905f60a24149801b057e116200fc2c5001a0054016805300a2024422d80fb08ba05ac122831b0776024c3bd828d066200740438747003e05e403e401f8662024404381a5033a1d1c0bd8447014e035a00ec02d002a0034028809100a6116c04a83e7048a024c21f801d058a1dec07d828d08ba1d840b5831b076a0d5c0238455059e112401a84c2803b0054016800d00a602440288097079e039422d82810346024c17e801b003a00c4007801107ea0a9c229401d81220a0404a83e704fe0d341ab8047041a115200dc1eb03d211641488450801b00b400a82810346025c049806900720bf400e80430792006c00681eb03d210a4148841e801b025c04983c908160394006802e8037025c04983c901220fe400d801f00d6108a036c10f082d01ae13b828503c1003604b80930792102c07281a305020bf4144809506a20e8c15f800d0851010e0d18281005a00e417e8289002a025c0488093012a01541f98043001a100a021c091012a024c00a802d00aa0f8404b83c701ca04b40f582b107460e941a8836f005e000405a401d802a00b403481a3050200e417e8289008604f403580970122024c1e483f9085203a40f582b107460d4400e802e80d7068c140802d00720bf41448015012e0244049809500aa0f1c1f0840307f603a40f582b1044e0e8c1a88387005e000c0df40698122024c3b880550809010e01682810346024c021842b00720ca2021c02d002a0a040d1809101260154202829d065100b600a82810346025c049802d084e0f2c02180e501d21034128806900fe0ca414980e105f501a601680430126064404a83e50452011401680430566032c04980970796038c2088015084e03a412882ad0862091c0c7835503a601a418c406580f20d94022404f845204c439740438126025c01683cb0122100400e8065012600b42138015012210040b9809507ca021c0cf827f0086050c18e877b051a0cc4130810700d5010e0498097005a0f2c027802f06a202541f28043076201fa021c065012600b42138091080205cc0438043095e06540ad82a50821010e04a8093005a0f940948043083101960278093005a109c00a8091080205cc04b83cb00ca09ac034877b051a01b4017834900ee0ef43ab407780d2024c01684270196057c1998091080205cc04a83e50502068c043834b06a2074c0ca808f02620b1417c807e80db0244049802d0802025c1e58277050a006c00f81e1086501ae03f813101010196065806500d309dc0ce809101260054065802d084e0c040394065812600b4213815f0666013c048840102e602541f280150502068c0438319075e0ee41dd83bd0e8e04940988129083a01fc20c82e3051a098418a839905b208941a282f8809f024c01684270122025c1e5801503ce07ac221829f04a100de1da8357008900b600a803700ca013c0168091012605d4033c77b0519013e04b8091002a00dc02783d1066e0ccc128846f0552118c00884a880cb025c0488015006e013c1e8809301c603a41fa82a104a100b60488015006e013c0ae83e9010e024c0cf827f005a09b41378221044a08a4113846908ce01fc23082e1065a0a343a383270eda0b2c18e402d8122005401b804f07d2024c0168125026204a4227807f08960b8c146804301961dbc3b6833d07720ebc1de806504ba11a41728115026a0942032c0970122005401b804f07a2021c1cc81eb062a094416c81148087067c13f82cd063900b604b8091002a00dc02783d102ba0fa4043808906f606541cf83590702019415e802d00860e0c034835a8087005401b804f012211042308285034a010c15d8251052a0b0a021c01b0122005401b804f04ee0a140ee81e108c900b6043803702ba0dec0328747077602241a180970122005402783d104ee024c0ce8043005a09ac007801107ea110c15780cb06320cbc22f4065812e024400a8037009e0f440ae809303ce07ac221825105520ab406583f5001e0322021c08907060d0c036802c806f02541f5804300fe08a419a803700ce025c1eb809108ae0054043806b092e03a40f5807700c901ae0488457002a09dc049819d00d605f4039c32f051901ae04a83eb0086) (ReplayFast.packedGroup 6 0x42a074c71d0c35025e04980a500ee025c06280770466059204bc0c50e4e1d3c0ff820f01d2025c186831f022d05961008178828b08640b24093814a024c00a814502d500b60ff802d03f9005610c801482ef075c06e40a582f605dc0528077030e17c40c085e2830f029403b80c504661da40c0858a8307033c3aa418184221d3a0a5c1cf0829029603b80a5029601da052c1810125006e19080cf0e920b7415b80c3003602920c0c17f000a140a0a5c5e30bd6075c3a984fe828b052c06180cf07510316002862c803703140a2801a82ff073c0bec1c709aa06c20bdc10b0bc105e6002862882ef18ac00285ee82eb001431286290e461812034c1af03fe01a404d40f1852e04840fe80f105d900b601680f184ca093200ac01503f901de03b86070ba605e40ba80f080ef01dc08c817682eb174c08881770c0e05d40bcc1030b1905d60bc8076812b02540ba81fa82f3011c056417781f201de03b862082eb093c11e4173824200da0b6c1d70ea505ae00285f682970014044c14b0d5e02242fb414b82d6052c0a686dc82d718140a4862c8297052c0a386c082d303341cb406580ca059e0b3814d0292180a0b3c6ad0be900b601682e6807f002401f402584ce00920b2c00f03f9058e1078738816f084439f40a9816e02a20b0c0050c9104e611a82370dc9003e17b809705d6061c007411b843a046a099c189030a00ea095c0c70e91002e005803a823b080c3ac411b847e04aa05ac0b50675042e0028610812700143114015823a024c10c801505d900d601a811b02650426084810b027102060e780810389057e18282b882bb08cc185415b823203e607c813381fa05b401c80eb026604e203ac7290e6e05bc03a415983b20372054c0d50151050e031805f02de09520a0c0c7017d047e3b1811f031200ea09ac6f702921ada095c1f104ae084a006c1190019049e0958165058e04d201ec0830079016e09382190126016c0fe413d8c6a0524304400d801a1d9209dc00d050d04e600681a88127047407e405d83ae1d02006c00d06e201740d2819d01ae0d4a048c111027e03f202ec00d06e20f041b880010006138a006c05d04ee067c13f819d001901760488093033e067402e400d82a608f400640eb815a03ac0574137829a05242e6410d830a06040cc819701fa0432071c1370c42038c3804137826e1c2411c8622826f08d4119862c826b09f417a4131841607ea096c12d026208d411b86fa82631bf411c86f8825b187c30a82330c2504a609485dd0baa08cc2e941298e4a08e411b8678824f086408e8040824b05640938378822f08cc1834115839e14fa083c1d703e60e540d581c481f7080c07240f584061c9a079c1f5046619ba074c2f705a503960da81f281c708dc38140e186420c1a069c2690655032e0a480bb8712154a02ac0bb00a901a607f806905a903260a4835c816b0e3410a40a7829a1d0a04bc2f705cd025616b82d3027208aa047c363071501e608180788117076c0e4408982961b0203cc07901e100a60ea8028810f0dcc0694081836606b203fc235039201f60db808c80f700143214079872201aa03bc0050bc901ce002864480db0014323406b8206026a034c2ef051d019e002863e80cb1aec30f81470dad015639a80ac80a703fc04d4051824202b2027c27504f6077a023c0b1013500e60bf8038808b051c1c480f48087045c09d80ac807306040574037817602b201ac11b01f100c608c80f8805f053438c402d85de0b2200fc1ff052d00760a580f280370cd404540158306003a009c121015d004608e80f8801f0994197400d8122024c00a8067001a0054016800f00a6024404a809300aa0f840988229012e0f1c19a8087060a09640ba8011080e090c0af831907720eec1cc874703ce07ac07183fd08060ab41fa4011801e05d4016800d002a014c0488095012601541f08131012e0f1c19a8281010e0a14008824107fa0aa4157840307ea056c15a8289051607041fd4011802a00b4007805300aa004412c800d0122025404983e1026208a419a808704e6069c0488095012601141f040118126025c04883c703ce07ac1fe82a90805003e01680910126005400780510ef60a3412c8097079e091400683e304520cd404380130022074411c84b4802700b400a800f00a20244049877b051a0964122800d07c604c4114833508a60a7c0488097079e021c22c8773003d003e0488093002a003c3bd828d005a0fe412d809707920b1400683e3026208a419a808700260074214801b031e038c20782ad05561084174845c8037024c04383e3012e0f2404883f904b60074214817d005e079c00d82a30841007607481eb005d004e048809307f20054007877b051a05f4016809707920f8c0068335010e090c120823f00721174210842508520abc16880e9081e105c0b0804e801f00540168013001e0144049823f084a0a0413f820c8027025c049802d002a003c02883c9002610a40f580e904b600341f1813104520cd4043802e8027024c0168015001e014412d800d07c608a419a82770122021c0ce8039003a09cc1cc8347077200c4207801308420aa401a804308b900c601c80930346067c155845d02ca01b2009c09701260f240718013006100d601c8093055a0aa40b4831908b900760168015001e014404980350816))) (q (q (ReplayFast.packedGroup 6 0x2e41cb8037019a001c11780430eaa1c6c37340438e361c5201dc70f0b76032436f400b8012002c019c1190075002e04180130016009606a80328017020c021806301661ce4056800b0049019e38986fb023a16fa031c111000e08bc03180670aa601bc0bb818101f61712037c6e3023a16aa033c06700f2080c3ac86f080cf16fc03585c680c7018c2a986d302ee1b52031c6fb0e361bfa02fc6ef00f2171a02dc1690ebd013e06383cc805f1b9c2d686d50dd6080c2c3400780c6068402f40018026001c2ad80670001001e00986770c9e001c2e88067005e1902003c01300aa193c33b804f00ce1904067805b0cea001c0ea873280db004c337406782b6013a01cc119069e036401c810d01ed015600986710cee164c331820301e500060008640809f013c02a40078e620efc07680070266035a02ac0130cb219dc32781830c81013e009804b8cee1964065864e8047098c11d82790435004e009802302b601b2011c0130caa1a3432f80050196191a009c0130ca219340b6850e8027004c058815b0026012c01180030ac2155c0a480550abe06f43ae84e68047195c33685590292025a009c04b0026008c0ad81d7009e011e0378046809f01cc008402380ce012c011804f0022075c039c7410145013e00881d7009e1d04330404f828e075c3a0851300aa073c20a86888047004c033804b00e6008c0b0806f00e1008e04181d705b2008c06980050c96143419081c9039e08bc03a8143009e127a039c04b00de0142033c04b03ae01cc03380110e8219b2033c03100cd01ce02580130cae075c33680730c7e01ec0e4822f00a101ee3a0801080e7154c38d8113045e01c433540518e6e1ca40b7803902a1012e025865b02b601ea018c0830232010c01880fd0ece02a404c810e809719f4065807a807f0864090803f00a1011e04781fa8027004c023804b0d02197c0368669023200d401b868b0d0e084404581f68097004c03680130caa032c34640478cf6004e00980730026194c02385d5009600d4341867901361a12023c04b0026194c33380b500e6046401b86850cfe06f4023855d02c60e5205ac0130cf1012e00980730026194c32e80cb0d09010603f80108027004c0eb806b01ba19b201dc083007601040258007004a086a009c66501f61652004c1210026014405a80eb0012047c04180da816b04843a280508167020c1168738816300141cd40af8006155a051c0050c9501260e78470807b1d5405185528047020c01e87390092001c0918185004500a606181c9019a00a2055c1cf08110076081801c814b040c2cd40a182fe13a204dc239014d02660a78108812f1d6c334409581661c7c0cd80bd075500ce01980228127087405a408f8e52094c03a408784220232037c22f0e3501960638627014202fa00cc0c7039e104c04e8019036206b411f8105020201bc111808f040d014e00286be803f021c09240118022007c30f861100ee03740eb86188023007c0298065002200d407d8013019a16442c281570185014e00f805300ed019600f81ef00ca024c30e8211025a07da049c077012618f403b8233039206dc3a7409384221d64101874f0b21022e0de8415038606e2035c1d7020e03940f881c880cb007c03b861100a718b423881cf0a05007e00f80530c2a00440b9862f00ee188c16c81bd09a6133c2c38415039618c40eb839502360722029c01f00220864078401f8022007c2ea86350bf200b4304813d017500b608c80af015a03340588092803f007c016861d0c6e01dc3158415039e1422023c0d10eb6022c0ed815e805b0044023802d0c3e056c30181670bea030c06680ab016201aa016c011003e011c0168011012e01dc0328099012a05fc02981ff03f607e4117820f01360bc416d8506813718a438d863a812b02540ff85870b1602241ae409583f2085c04a409982fe142a04bc5f3025e1402032c60b0c7217ec0a480c1018e1412029c17f0b0e140a023c5dd02b6172c2e68137017500b60ad8010803f004403b802d003e18cc2fc863500a60264318401f805a004403b801f0c22056c0aa80650c0618640eb81c9045e03a430e861f0c320c840fd813103fa08242c4821701a6040c09d849309120b040f68298803f00b4008801f002218f42ff815b0c1e05240b480c2803f01dc04b801f008e026401b81110aa6183204cc2890642029406680af0156044405882df05ba026c04c821f017a1d0c1848231024d02963aa873303ae1812023c0f90222011c0bf8506808f0a2419082df041e07e40fe82dd03fe08bc177821f036206bc07081cd0376049c023829a803f17dc00f85fc812f1804097850a8127030c09f809b01fe03da034c0c701cd014e08c8036805b004403b85db0bba17442eb801f83ae05a4399401180220294016801f0bc2178c2c382030b05007e2f385e10bc6007c2c3402d802200b42f085e301f6160a016c0110bce029400885e90b92014c2f680150bbe04140164053828a0292016c297043200b2008c093012e004402980690b9e185c30180b300d701ac2c4406982ea04a2029c10b0126025c03b8117018a0e4c059872708e206ac0344011812e02940b285cf0c2e02cc0298010825307bc09482010bb1059604b8093014a01dc08b80c504661da400880ff0e42163a08bc1ef02521da42c04097812e) (ReplayFast.packedGroup 6 0x1a6c28c80690d1d003635b86bd001200a4004800d0466104c009400d8006168a004c003000e165a001c01b0006005400480210a3201a401d40038012056c00480150042003c01b8025000605fc006801d008e148200ec52100ba13fa00ac01d002a006c01b8697005a009a00ac00f0046002400a80350d9e000c00680310a4e17fc05586c4802b007400480150d3100b610781f903fe008c0da800e804f008c00e800905be044407e813f0a2a1d0c11781fb03fe06c40e7802480470074004815b0d1d0076002800f801e027c0048021007e1494077817f0065003e007801b82b60022007c6410d220024034851a8013011400486b7007a1af2004c0450012003c37b801b0d45003e0078045001200b400e804b00461aac01784448047006c38680270e1500760228009003a190400d8676803b0114004802d00e208bc02180450012013a007c045001200b4007801d00e208bc0118043009f146c026c01b0a7d00760228009005a0074025c6410cee1d2c33a401d808a0024016801d0d56002c28d401d808a002401680650a7e1d2c29e400f808a002437b86630d46007437a8009008a00b409a80710432003c38e86f2808b00240228005004a18fc040850c808b0014004804500961a6c3508025001205b428b404b806e1114081800b09ed0116004868f004a020428a4043882601060058702807f1adc01086a2807b05fc292402d805a1aba01dc63f0042193201cc005006500de35385230d5600ae0408024804f025400c402181de006200bc0070c8100460ea8017017e00ac01080cd004e0042019c02500321af2017c59902061a72016c0190d39009632180250a3a00b4017809c804b009428e402f818e1a4a016c0a50d3d00462a585630aca00b42b382030e4e15a2006c011001a00b2008c0ef00320042016c56301421592014c0050d8100960348692803b1d2c00c401b807a00660128065003200142944019804a0014014801d000a009400d801900ca13ea00dc01d004a001403285390a7e12cc00a817d0a7a072c01687190122006a016c0690a7500a60348536804b007400280250ce219bc33b80490a210096002801d004719bc0bf8510803b13441ce801d000a04ac299401d80d214d200cc2030e4e04540d84013800a1492008c0050add0026004800c800f001c006c039001a004405780110026155406585608023004c008856b025e13b2008c023001a004c0128011003a01e402681ef0052006406584f4805315cc0b684ea803b15c409784f08023007400840258af615b400584ee803b011400e40238046004c00680250afe15f40eb875309e5009607d854f00d61542011c00d002615dc2bc857503ae03742bd401d80f21532009c003001b012c012800d0196008a006c0790b710026003803f0012003400380130a5205fc3684013803a00240068013002200a402e86ed0dae052c29840298dd614bc0a586d4803b003400e8659004b1abc0978528803b0024006801d0026004411c871b00b61ad2009c051045e004c006800903921c6c0ea86b50e6203340a0852e803b003400486ef0a6205b436b400d8002003400e802380f2167a00ec00d0002032c097853e801b0024000800d00f216942ce816d09f1003600480010196017c0eb8079038a16bc0e784fc8003000400986728013002432d801d0d610026036800900f21682004c06d001208bc028800c8013002409781490a821d0c2a1401d825e14aa006c0450021002e0a4873c80131b1c0978544800f001c0058035001219c438486bf0b66032436d4009800e0034003800b006a015416c80090022038c0448023003a16e426084bf011a015c02c874108121c9c124825f03c6024a00ec035004a013c00e8528804b009436e40238e0616c400e86d880130024005c00700161c2435f870700460044071814d0e861c12011c007001619c438486bf0b66032401986da8017002c003800d8d7a167c36080f50d6d002e0038055001a002c00880e3009e053429e87430a75002e019800a801b002c00387030066038c08c80fd0ece04fc0a980850051002e003800b001a16d42db85a90b620c840a4815c801b002c003805501921b6407a86d08017001c02a85b900f21b72003c007001a00d4008800b0046194c2d186cb003a1aca011c00b000e00340088013006a008c01685bb00ba1702016c04f003a14b2011c0350b8601e4374400b800e003400880350046004c016800b00fa1d02016c07f0d8d008e003800d00260044011807f006a00b406585aa805b013c03c852a804700d403f86e500f216fa006c007001a004401186c30d9601743644023800e00340088013004600b402e804f0a8d00b62e1802d0dd200960a3835c80471c3c0a6803b02320e12006c007001a004401180870d9a05dc36740238d8a02dc363400d800e004c012800d0022021c0118177009e1522011c2350e361c5a006c07700461c4c2de8237040a00343884025808201dc01281390dc61b8405386e4804b008c389801d0b79008e108873f00cd001e0048033000e004c02880230e72044401285a3071e1aca012c025005e16940bb85a6805f00bc1c781770d6900be367811d0d75009636285a1023a1ae2005c5a100f21ac2003c00b0026020c00480330076001c028822f0e3600a401781490085001e01d8083004a)) (q (ReplayFast.packedGroup 3 0x56400a84df09c214640098140802b0094006804909ed002634780fb0011004e06380c10c4e05c406f801f00c10036077800c80170094008800b0006147c04086a480170044005851901f613da005c0110026002c01b401381021a6a008c003000e005c00c80150d22031c3518013039e00440e24019803219dc0018013003219c400b80490cc5006600c8065002d006600180170d7e1b0400980490d6d005e00180070a36013429240158006005a009c01300661af429b80410cdd0036006800300261aa428f802b0d49004e0018006801b000c00c8053013e004c01c8019000a1b0407a800c8027006400286b6801f) (ReplayFast.packedGroup 1 0x80110006001c0028009006e009406e874f036e0042004c0030012002c34a4009806e004400680ef001203ec0074009801a0044004802502ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12292 : (runProg 5 (evenMask 217) (s12292,get4 s12292 0) p12292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h69 h73 h75 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s12292 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z2144,Z5068,(R (R Z7433 u85 85) u125 125)⟩,⟨(R Z749 u11 11),(R u112 Z2483 112),Z5579,(R (R Z7548 u82 82) u119 119)⟩,⟨Z1312,Z3109,(R Z6935 u70 70),(R (R Z7769 u99 99) u101 101)⟩,⟨(R u96 Z1600 96),Z3618,(R (R Z7188 u74 74) u82 82),(R u96 Z1600 96)⟩⟩,⟨⟨Z310,(R u48 Z2249 48),Z5139,(R (R Z7453 u99 99) u101 101)⟩,⟨(R u3 Z942 3),(R u118 (R u117 Z2764 117) 118),Z5810,(R Z7584 u119 119)⟩,⟨(R u75 Z1406 75),Z3222,(R (R Z6967 u70 70) u119 119),(R u75 Z1406 75)⟩,⟨(R u96 Z1651 96),Z3830,(R (R (R Z7230 u74 74) u85 85) u101 101),(R u96 Z1651 96)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2350 48),Z5203,(R (R Z7492 u82 82) u99 99)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R u118 Z2878 118),(R (R Z6199 u74 74) u99 99),(R (R (R Z7659 u85 85) u99 99) u125 125)⟩,⟨Z1475,Z3333,(R (R (R Z7012 u70 70) u101 101) u119 119),Z1475⟩,⟨(R (R Z1865 u98 98) u99 99),Z3886,(R (R Z7274 u74 74) u119 119),(R (R Z1865 u98 98) u99 99)⟩⟩,⟨⟨(R Z667 u73 73),(R u48 Z2411 48),Z5272,(R (R Z7521 u82 82) u125 125)⟩,⟨(R u32 Z1209 32),Z3031,(R Z6411 u98 98),(R (R Z7708 u101 101) u119 119)⟩,⟨(R u32 Z1530 32),Z3456,(R (R Z7094 u82 82) u125 125),(R u32 Z1530 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z4904,(R Z7413 u98 98),(R (R Z2028 u99 99) u119 119)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z2165,Z5072,Z7437⟩,⟨(R u48 (R u32 Z787 32) 48),Z2628,Z5607,(R (R Z7556 u82 82) u125 125)⟩,⟨Z1337,(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6944 u70 70),(R (R Z7781 u99 99) u125 125)⟩,⟨(R u96 Z1606 96),Z3672,(R (R Z7192 u74 74) u98 98),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2261 48),Z5144,(R Z7458 u99 99)⟩,⟨(R (R Z984 u81 81) u115 115),(R u118 Z2774 118),(R Z5879 u70 70),(R Z7598 u99 99)⟩,⟨(R u32 Z1425 32),Z3234,(R (R Z6983 u70 70) u99 99),(R u32 Z1425 32)⟩,⟨(R u96 Z1658 96),Z3860,(R (R Z7239 u74 74) u99 99),(R u96 Z1658 96)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),(R u48 Z2363 48),Z5236,(R Z7499 u82 82)⟩,⟨(R Z1119 u54 54),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6302 u85 85),(R (R Z7669 u85 85) u119 119)⟩,⟨Z1484,Z3392,(R (R Z7032 u70 70) u119 119),Z1484⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z4757,(R Z7398 u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩⟩,⟨⟨Z678,(R u112 Z2433 112),Z5298,(R (R (R Z7527 u82 82) u98 98) u119 119)⟩,⟨(R u32 Z1221 32),(R (R Z3047 u115 115) u121 121),(R Z6888 u70 70),(R Z7717 u125 125)⟩,⟨(R u32 Z1534 32),Z3463,(R Z7106 u125 125),(R u32 Z1534 32)⟩,⟨(R u48 Z2048 48),Z4932,Z7417,(R u48 Z2048 48)⟩⟩⟩,⟨⟨⟨Z262,Z2203,Z5097,(R (R Z7444 u98 98) u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2671,Z5720,(R (R Z7569 u85 85) u99 99)⟩,⟨Z1360,Z3165,(R (R (R Z6950 u70 70) u82 82) u99 99),(R Z7815 u101 101)⟩,⟨(R u32 Z1636 32),Z3758,(R (R Z7201 u74 74) u125 125),(R u32 Z1636 32)⟩⟩,⟨⟨(R Z379 u4 4),Z2303,Z5160,(R Z7470 u119 119)⟩,⟨Z989,(R u118 (R Z2786 u114 114) 118),(R Z6042 u70 70),(R (R Z7635 u85 85) u101 101)⟩,⟨(R u32 Z1432 32),(R u48 (R u32 Z3274 32) 48),(R (R Z6991 u70 70) u125 125),(R u32 Z1432 32)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z3874,(R (R (R Z7257 u74 74) u99 99) u101 101),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨Z622,(R u112 Z2386 112),Z5258,(R (R (R Z7504 u82 82) u85 85) u101 101)⟩,⟨Z1164,Z2991,Z6322,(R (R Z7688 u98 98) u99 99)⟩,⟨(R (R Z1514 u85 85) u125 125),Z3397,(R (R Z7049 u74 74) u119 119),(R (R Z1514 u85 85) u125 125)⟩,⟨(R Z1948 u54 54),Z4779,(R (R Z7402 u82 82) u99 99),(R Z1948 u54 54)⟩⟩,⟨⟨Z695,(R u48 Z2462 48),Z5306,(R (R Z7532 u82 82) u99 99)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z3054,(R (R Z6893 u70 70) u101 101),(R Z7732 u125 125)⟩,⟨(R u32 Z1574 32),Z3528,(R (R Z7110 u85 85) u101 101),(R u32 Z1574 32)⟩,⟨Z2084,Z5056,(R Z7422 u125 125),Z2084⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R u75 Z2231 75),Z5122,(R (R Z7449 u98 98) u119 119)⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z2675 u114 114) u115 115),Z5744,(R Z7576 u85 85)⟩,⟨(R u75 Z1400 75),(R Z3182 u54 54),(R (R Z6961 u70 70) u98 98),(R u75 Z1400 75)⟩,⟨(R u96 Z1644 96),Z3762,(R (R Z7218 u74 74) u99 99),(R u96 Z1644 96)⟩⟩,⟨⟨Z475,Z2315,Z5184,(R Z7478 u125 125)⟩,⟨Z1024,(R (R (R Z2813 u51 51) u53 53) u183 183),Z6118,(R (R (R Z7644 u85 85) u98 98) u101 101)⟩,⟨(R u96 Z1452 96),(R u112 (R u96 Z3300 96) 112),(R (R Z7002 u70 70) u99 99),(R u96 Z1452 96)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z3878,(R (R (R Z7264 u74 74) u99 99) u125 125),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R u48 Z2404 48),Z5264,(R (R Z7513 u82 82) u99 99)⟩,⟨(R (R Z1197 u85 85) u119 119),Z2999,Z6338,(R (R Z7697 u99 99) u101 101)⟩,⟨(R u32 Z1520 32),Z3437,(R (R Z7085 u82 82) u98 98),(R u32 Z1520 32)⟩,⟨Z1990,Z4858,(R Z7408 u82 82),Z1990⟩⟩,⟨⟨Z739,(R u112 Z2477 112),Z5502,(R (R Z7539 u82 82) u101 101)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z3101,(R (R (R Z6905 u70 70) u74 74) u85 85),(R (R Z7741 u98 98) u101 101)⟩,⟨(R u32 Z1579 32),Z3614,(R (R Z7133 u98 98) u119 119),(R u32 Z1579 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5062,(R Z7427 u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z2145,Z5069,(R Z7434 u98 98)⟩,⟨(R u75 Z761 75),(R u112 Z2484 112),Z5580,(R Z7550 u82 82)⟩,⟨Z1315,Z3115,(R (R Z6937 u70 70) u99 99),(R (R (R Z7775 u99 99) u101 101) u125 125)⟩,⟨(R u96 Z1602 96),Z3619,(R Z7189 u74 74),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u48 Z2253 48),Z5140,(R Z7454 u99 99)⟩,⟨(R u3 Z953 3),(R u118 (R u117 Z2768 117) 118),Z5867,(R (R Z7588 u98 98) u99 99)⟩,⟨Z1408,Z3225,(R (R Z6970 u70 70) u125 125),Z1408⟩,⟨(R u96 Z1653 96),Z3831,(R (R Z7231 u74 74) u85 85),(R u96 Z1653 96)⟩⟩,⟨⟨(R Z588 u11 11),(R u48 Z2351 48),Z5211,(R (R Z7493 u82 82) u101 101)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z2891 u119 119),(R (R Z6230 u74 74) u125 125),(R (R Z7660 u85 85) u101 101)⟩,⟨Z1476,Z3335,(R (R Z7014 u70 70) u101 101),Z1476⟩,⟨Z1873,Z4740,(R (R Z7277 u74 74) u125 125),Z1873⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u112 Z2428 112),Z5280,(R (R (R Z7522 u82 82) u98 98) u99 99)⟩,⟨(R u32 Z1215 32),Z3032,(R Z6414 u99 99),(R Z7710 u101 101)⟩,⟨(R u32 Z1531 32),Z3458,(R Z7097 u98 98),(R u32 Z1531 32)⟩,⟨(R u48 Z2032 48),Z4910,(R Z7414 u99 99),(R u48 Z2032 48)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z2168,Z5077,Z7438⟩,⟨(R u48 (R u32 Z793 32) 48),Z2645,Z5658,(R (R Z7562 u82 82) u119 119)⟩,⟨Z1340,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z6945 u70 70) u125 125),(R (R Z7786 u99 99) u125 125)⟩,⟨(R u32 Z1628 32),Z3715,(R (R Z7193 u74 74) u99 99),(R u32 Z1628 32)⟩⟩,⟨⟨Z353,(R u112 Z2274 112),Z5145,(R Z7459 u99 99)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u118 Z2775 118),Z5895,(R (R Z7604 u99 99) u125 125)⟩,⟨(R u32 Z1426 32),(R (R Z3258 u119 119) u125 125),(R (R Z6984 u70 70) u101 101),(R u32 Z1426 32)⟩,⟨Z1723,Z3861,(R (R Z7240 u74 74) u101 101),Z1723⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),(R u48 Z2364 48),Z5242,(R (R Z7500 u82 82) u125 125)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z2984,Z6306,(R (R Z7672 u85 85) u125 125)⟩,⟨Z1485,Z3393,(R Z7040 u74 74),Z1485⟩,⟨Z1925,Z4763,(R (R Z7399 u82 82) u85 85),Z1925⟩⟩,⟨⟨Z679,(R u48 Z2456 48),Z5303,(R (R Z7529 u82 82) u98 98)⟩,⟨(R u96 Z1232 96),(R (R Z3049 u115 115) u121 121),(R (R Z6889 u70 70) u85 85),(R Z7719 u119 119)⟩,⟨(R u32 Z1535 32),Z3465,(R Z7107 u85 85),(R u32 Z1535 32)⟩,⟨(R u48 Z2050 48),Z5007,(R Z7419 u119 119),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨Z263,(R Z2212 u11 11),Z5100,(R (R Z7445 u98 98) u101 101)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2672,Z5731,(R (R Z7570 u85 85) u101 101)⟩,⟨Z1375,(R Z3179 u54 54),(R (R (R Z6958 u70 70) u82 82) u125 125),(R (R Z7817 u101 101) u125 125)⟩,⟨(R u32 Z1638 32),Z3759,(R (R (R Z7206 u74 74) u82 82) u99 99),(R u32 Z1638 32)⟩⟩,⟨⟨(R u68 Z385 68),Z2312,Z5167,Z7472⟩,⟨Z993,Z2795,(R (R Z6065 u70 70) u99 99),(R Z7636 u85 85)⟩,⟨(R u96 Z1440 96),(R u48 (R u32 Z3280 32) 48),(R (R (R Z6992 u70 70) u98 98) u99 99),(R u96 Z1440 96)⟩,⟨(R u3 Z1772 3),Z3875,(R (R Z7258 u74 74) u99 99),(R u3 Z1772 3)⟩⟩,⟨⟨Z628,(R u112 Z2387 112),Z5259,(R (R Z7505 u82 82) u85 85)⟩,⟨Z1173,(R (R Z2993 u114 114) u121 121),Z6323,(R (R Z7689 u98 98) u101 101)⟩,⟨(R (R Z1516 u85 85) u125 125),Z3399,(R Z7082 u82 82),(R (R Z1516 u85 85) u125 125)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u101 101),Z4812,(R (R Z7403 u82 82) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101)⟩⟩,⟨⟨Z697,(R u48 Z2471 48),Z5368,(R (R (R Z7535 u82 82) u99 99) u119 119)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z3077,(R Z6894 u70 70),(R (R Z7738 u98 98) u99 99)⟩,⟨(R u32 Z1575 32),Z3536,(R (R Z7114 u85 85) u119 119),(R u32 Z1575 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5057,(R Z7423 u85 85),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩⟩⟩,⟨⟨⟨Z300,(R Z2236 u99 99),Z5127,(R Z7450 u98 98)⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z2678 u114 114) u115 115),Z5745,(R Z7578 u98 98)⟩,⟨Z1401,(R Z3184 u54 54),(R (R Z6962 u70 70) u99 99),Z1401⟩,⟨(R u96 Z1645 96),Z3763,(R (R Z7219 u74 74) u101 101),(R u96 Z1645 96)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z2342 u101 101) u125 125),Z5185,(R Z7483 u119 119)⟩,⟨(R u68 Z1025 68),(R Z2864 u54 54),(R Z6134 u99 99),(R (R (R Z7651 u85 85) u98 98) u125 125)⟩,⟨(R u96 Z1456 96),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7005 u70 70) u99 99) u119 119),(R u96 Z1456 96)⟩,⟨Z1818,Z3879,(R (R Z7265 u74 74) u101 101),Z1818⟩⟩,⟨⟨Z660,(R u48 Z2405 48),Z5265,(R (R Z7514 u82 82) u101 101)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z3020 u51 51) u57 57) u187 187),Z6342,(R Z7698 u99 99)⟩,⟨(R u32 Z1521 32),Z3439,(R (R Z7086 u82 82) u99 99),(R u32 Z1521 32)⟩,⟨Z1993,Z4884,(R Z7409 u82 82),Z1993⟩⟩,⟨⟨Z740,(R u112 Z2478 112),Z5537,(R (R (R Z7542 u82 82) u101 101) u119 119)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z3103,(R (R (R Z6908 u70 70) u74 74) u99 99),(R (R (R Z7747 u98 98) u101 101) u125 125)⟩,⟨(R u32 Z1581 32),Z3615,(R (R Z7136 u98 98) u125 125),(R u32 Z1581 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5063,(R Z7428 u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z2146,Z5070,(R Z7435 u99 99)⟩,⟨(R u75 Z767 75),(R u112 Z2485 112),Z5586,(R (R Z7551 u82 82) u125 125)⟩,⟨Z1316,Z3121,(R Z6940 u70 70),(R (R Z7778 u99 99) u119 119)⟩,⟨(R u96 Z1603 96),Z3620,(R (R Z7190 u74 74) u85 85),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u48 Z2255 48),Z5141,(R Z7455 u99 99)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R u118 (R u117 Z2769 117) 118),Z5868,(R Z7590 u98 98)⟩,⟨(R u32 Z1419 32),Z3226,(R (R (R Z6973 u70 70) u85 85) u99 99),(R u32 Z1419 32)⟩,⟨(R u96 Z1655 96),Z3832,(R (R (R Z7234 u74 74) u85 85) u119 119),(R u96 Z1655 96)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R u48 Z2352 48),Z5217,(R Z7494 u82 82)⟩,⟨Z1100,Z2946,(R Z6294 u82 82),(R (R Z7665 u85 85) u101 101)⟩,⟨Z1481,Z3337,(R (R (R Z7015 u70 70) u101 101) u125 125),Z1481⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z4746,(R (R Z7288 u74 74) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩⟩,⟨⟨Z676,(R u112 Z2430 112),Z5287,(R (R (R Z7523 u82 82) u98 98) u101 101)⟩,⟨(R u32 Z1218 32),Z3035,(R Z6710 u125 125),(R (R Z7711 u101 101) u125 125)⟩,⟨(R u32 Z1532 32),Z3460,(R Z7099 u101 101),(R u32 Z1532 32)⟩,⟨(R u48 Z2039 48),Z4916,(R Z7415 u101 101),(R u48 Z2039 48)⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),(R (R Z2188 u74 74) u98 98),Z5083,(R Z7440 u119 119)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2646,Z5700,(R (R (R Z7563 u82 82) u119 119) u125 125)⟩,⟨(R (R Z1354 u74 74) u82 82),Z3158,(R (R Z6946 u70 70) u82 82),(R (R Z7796 u99 99) u125 125)⟩,⟨(R u32 Z1632 32),Z3716,(R (R Z7194 u74 74) u101 101),(R u32 Z1632 32)⟩⟩,⟨⟨Z377,(R u112 Z2275 112),Z5146,(R (R Z7460 u99 99) u125 125)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u118 Z2776 118),Z5943,(R (R Z7633 u85 85) u98 98)⟩,⟨(R u32 Z1430 32),(R Z3260 u125 125),(R Z6985 u70 70),(R u32 Z1430 32)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z3864,(R (R Z7244 u74 74) u119 119),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨Z618,(R u112 Z2375 112),Z5247,(R (R (R Z7502 u82 82) u85 85) u98 98)⟩,⟨Z1148,Z2985,(R Z6318 u101 101),(R (R Z7683 u85 85) u119 119)⟩,⟨Z1486,Z3394,(R (R Z7041 u74 74) u85 85),Z1486⟩,⟨Z1929,Z4767,(R Z7400 u82 82),Z1929⟩⟩,⟨⟨Z680,(R u48 Z2457 48),Z5304,(R (R (R Z7530 u82 82) u98 98) u125 125)⟩,⟨(R u96 Z1235 96),(R (R Z3051 u115 115) u121 121),(R Z6890 u70 70),(R Z7722 u125 125)⟩,⟨(R u96 Z1546 96),Z3510,(R (R Z7108 u85 85) u98 98),(R u96 Z1546 96)⟩,⟨(R u112 Z2061 112),Z5049,Z7420,(R u112 Z2061 112)⟩⟩⟩,⟨⟨⟨Z267,(R Z2214 u11 11),Z5101,(R Z7446 u98 98)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2673,Z5733,(R Z7571 u85 85)⟩,⟨Z1382,(R Z3180 u54 54),(R (R Z6959 u70 70) u85 85),(R (R Z7829 u119 119) u125 125)⟩,⟨(R u32 Z1642 32),Z3760,(R (R (R Z7207 u74 74) u82 82) u101 101),(R u32 Z1642 32)⟩⟩,⟨⟨Z471,Z2313,Z5173,(R Z7473 u125 125)⟩,⟨(R Z1014 u4 4),Z2796,(R (R Z6098 u70 70) u125 125),(R (R Z7639 u85 85) u119 119)⟩,⟨(R u96 Z1446 96),(R u48 (R u32 Z3283 32) 48),(R (R (R Z6997 u70 70) u98 98) u119 119),(R u96 Z1446 96)⟩,⟨(R u3 Z1774 3),Z3876,(R (R (R Z7261 u74 74) u99 99) u119 119),(R u3 Z1774 3)⟩⟩,⟨⟨Z634,(R u112 Z2389 112),Z5261,(R (R (R Z7508 u82 82) u85 85) u119 119)⟩,⟨Z1180,(R (R Z2996 u114 114) u121 121),Z6324,(R (R Z7693 u98 98) u119 119)⟩,⟨(R (R Z1517 u85 85) u125 125),Z3433,(R (R Z7083 u82 82) u85 85),(R (R Z1517 u85 85) u125 125)⟩,⟨Z1977,Z4827,(R Z7404 u82 82),Z1977⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u112 Z2472 112),Z5417,(R (R Z7537 u82 82) u99 99)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z3078,(R (R Z6900 u70 70) u125 125),(R (R Z7739 u98 98) u99 99)⟩,⟨(R u32 Z1576 32),Z3564,(R (R Z7129 u98 98) u101 101),(R u32 Z1576 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5058,(R (R Z7424 u85 85) u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),(R u48 Z2243 48),Z5133,(R Z7451 u98 98)⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R u118 (R u117 Z2762 117) 118),Z5746,(R Z7579 u99 99)⟩,⟨(R u75 Z1402 75),(R Z3207 u125 125),(R (R Z6963 u70 70) u101 101),(R u75 Z1402 75)⟩,⟨(R u96 Z1646 96),Z3764,(R (R (R Z7228 u74 74) u85 85) u98 98),(R u96 Z1646 96)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z2345 u101 101) u125 125),Z5186,(R Z7488 u125 125)⟩,⟨Z1044,Z2865,(R Z6174 u74 74),(R (R (R Z7652 u85 85) u99 99) u101 101)⟩,⟨(R u96 Z1457 96),(R u112 (R u96 Z3309 96) 112),(R (R Z7007 u70 70) u99 99),(R u96 Z1457 96)⟩,⟨Z1821,Z3880,(R (R Z7270 u74 74) u101 101),Z1821⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u48 Z2407 48),Z5266,(R Z7515 u82 82)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6346 u125 125),(R (R Z7704 u99 99) u125 125)⟩,⟨(R u32 Z1522 32),Z3451,(R Z7088 u82 82),(R u32 Z1522 32)⟩,⟨Z1997,Z4896,(R (R Z7410 u82 82) u125 125),Z1997⟩⟩,⟨⟨(R Z747 u11 11),(R u112 Z2479 112),Z5540,(R (R (R Z7545 u82 82) u101 101) u125 125)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z3104,(R (R (R Z6916 u70 70) u74 74) u125 125),(R (R Z7753 u98 98) u125 125)⟩,⟨(R u32 Z1582 32),Z3616,(R Z7145 u101 101),(R u32 Z1582 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5064,(R (R Z7430 u85 85) u119 119),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),Z2159,Z5071,(R Z7436 u101 101)⟩,⟨Z777,(R u112 Z2487 112),Z5603,(R (R Z7553 u82 82) u119 119)⟩,⟨Z1330,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z6942 u70 70) u119 119),(R Z7780 u99 99)⟩,⟨(R u96 Z1605 96),Z3658,(R Z7191 u74 74),(R u96 Z1605 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 Z2260 48),Z5143,(R (R Z7457 u99 99) u119 119)⟩,⟨Z967,(R u118 (R u117 Z2770 117) 118),Z5872,(R (R Z7596 u98 98) u125 125)⟩,⟨(R u32 Z1424 32),Z3228,(R (R Z6980 u70 70) u85 85),(R u32 Z1424 32)⟩,⟨(R u96 Z1656 96),Z3859,(R (R (R Z7237 u74 74) u85 85) u125 125),(R u96 Z1656 96)⟩⟩,⟨⟨(R Z591 u4 4),(R u48 Z2362 48),Z5224,(R (R Z7497 u82 82) u119 119)⟩,⟨Z1101,Z2959,Z6298,(R (R (R Z7666 u85 85) u101 101) u125 125)⟩,⟨Z1483,Z3339,(R (R Z7018 u70 70) u119 119),Z1483⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z4751,(R (R (R Z7289 u74 74) u119 119) u125 125),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩⟩,⟨⟨Z677,(R u112 Z2432 112),Z5293,(R (R Z7524 u82 82) u98 98)⟩,⟨(R u32 Z1219 32),(R (R Z3046 u115 115) u121 121),(R (R Z6887 u70 70) u82 82),(R Z7714 u119 119)⟩,⟨(R u32 Z1533 32),Z3462,Z7100,(R u32 Z1533 32)⟩,⟨(R u48 Z2045 48),Z4926,Z7416,(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨Z261,Z2189,Z5091,Z7442⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z2652 u50 50) u51 51) u180 180),Z5712,(R (R Z7568 u85 85) u98 98)⟩,⟨(R (R Z1359 u74 74) u82 82),Z3164,(R (R (R Z6947 u70 70) u82 82) u85 85),(R (R Z7802 u101 101) u125 125)⟩,⟨(R u32 Z1633 32),Z3719,(R Z7196 u74 74),(R u32 Z1633 32)⟩⟩,⟨⟨(R Z378 u4 4),Z2295,Z5147,Z7468⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u118 Z2780 118),(R Z5951 u125 125),(R (R Z7634 u85 85) u99 99)⟩,⟨(R u32 Z1431 32),(R (R Z3261 u119 119) u125 125),(R (R Z6988 u70 70) u119 119),(R u32 Z1431 32)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z3873,(R (R (R Z7256 u74 74) u98 98) u125 125),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨Z621,(R u112 Z2377 112),Z5253,(R (R (R Z7503 u82 82) u85 85) u99 99)⟩,⟨Z1161,Z2988,Z6321,(R (R Z7687 u85 85) u125 125)⟩,⟨Z1504,Z3395,(R (R Z7045 u74 74) u101 101),Z1504⟩,⟨Z1931,Z4773,(R (R Z7401 u82 82) u98 98),Z1931⟩⟩,⟨⟨Z694,(R u48 Z2461 48),Z5305,(R (R (R Z7531 u82 82) u99 99) u101 101)⟩,⟨Z1254,Z3052,(R (R Z6891 u70 70) u98 98),(R (R Z7729 u119 119) u125 125)⟩,⟨(R u96 Z1548 96),Z3515,(R (R Z7109 u85 85) u99 99),(R u96 Z1548 96)⟩,⟨Z2083,Z5050,Z7421,Z2083⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R u75 Z2228 75),Z5116,(R Z7447 u98 98)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2674,Z5743,(R (R Z7574 u85 85) u119 119)⟩,⟨(R u75 Z1394 75),Z3181,(R Z6960 u70 70),(R (R Z7851 u119 119) u125 125)⟩,⟨(R u96 Z1643 96),Z3761,(R (R Z7215 u74 74) u85 85),(R u96 Z1643 96)⟩⟩,⟨⟨Z472,Z2314,Z5183,Z7477⟩,⟨(R u68 Z1021 68),(R (R (R Z2809 u51 51) u53 53) u183 183),Z6110,(R (R (R Z7643 u85 85) u98 98) u99 99)⟩,⟨(R u96 Z1450 96),(R u48 (R u32 Z3284 32) 48),(R (R (R Z7001 u70 70) u99 99) u101 101),(R u96 Z1450 96)⟩,⟨(R u3 Z1783 3),Z3877,(R (R Z7263 u74 74) u99 99),(R u3 Z1783 3)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R u48 Z2402 48),Z5263,(R (R Z7512 u82 82) u98 98)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z2997 u114 114) u121 121),(R Z6334 u119 119),(R (R Z7696 u98 98) u125 125)⟩,⟨(R (R Z1518 u85 85) u125 125),Z3434,(R Z7084 u82 82),(R (R Z1518 u85 85) u125 125)⟩,⟨Z1989,Z4854,(R (R Z7407 u82 82) u119 119),Z1989⟩⟩,⟨⟨Z738,(R u112 Z2476 112),Z5459,(R (R (R Z7538 u82 82) u99 99) u125 125)⟩,⟨(R (R Z1301 u73 73) u81 81),Z3080,(R (R Z6904 u70 70) u74 74),(R (R (R Z7740 u98 98) u99 99) u125 125)⟩,⟨(R u32 Z1578 32),Z3575,(R Z7130 u98 98),(R u32 Z1578 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5060,(R (R Z7425 u85 85) u99 99),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩⟩⟩,⟨⟨⟨Z309,(R u48 Z2248 48),Z5138,(R (R Z7452 u98 98) u125 125)⟩,⟨Z936,(R u118 (R u117 Z2763 117) 118),Z5795,(R Z7580 u101 101)⟩,⟨(R u75 Z1403 75),Z3211,(R Z6964 u70 70),(R u75 Z1403 75)⟩,⟨(R u96 Z1650 96),Z3829,(R (R (R Z7229 u74 74) u85 85) u99 99),(R u96 Z1650 96)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u48 Z2349 48),Z5197,(R (R Z7491 u82 82) u98 98)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z2866 u54 54),(R (R Z6197 u74 74) u99 99),(R (R Z7653 u85 85) u99 99)⟩,⟨Z1466,(R u112 (R u96 Z3310 96) 112),(R (R (R Z7008 u70 70) u99 99) u125 125),Z1466⟩,⟨(R Z1843 u4 4),Z3881,(R (R (R Z7271 u74 74) u101 101) u125 125),(R Z1843 u4 4)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u48 Z2410 48),Z5267,(R (R Z7518 u82 82) u119 119)⟩,⟨(R u32 Z1206 32),(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6409 u98 98),(R Z7705 u101 101)⟩,⟨(R u32 Z1523 32),Z3452,(R Z7089 u82 82),(R u32 Z1523 32)⟩,⟨(R (R (R Z2024 u99 99) u101 101) u119 119),Z4897,Z7412,(R (R (R Z2024 u99 99) u101 101) u119 119)⟩⟩,⟨⟨Z748,(R u112 Z2480 112),Z5541,(R Z7546 u82 82)⟩,⟨Z1307,Z3108,(R Z6933 u70 70),(R (R (R Z7765 u98 98) u119 119) u125 125)⟩,⟨(R u96 Z1599 96),Z3617,(R Z7154 u119 119),(R u96 Z1599 96)⟩,⟨Z2136,Z5066,(R Z7432 u85 85),Z2136⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12292 ok12292)
