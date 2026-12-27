import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s15606 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 127554355527716) (lf 1204357) (lf 1204357)) (lf 4228341791) (lf 8389238829) (lf 8043744272225569259548)) (node (node (lf 7822122132367603810436) (lf 7748524321546269409330) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 120410416455883) (lf 140204578857147) (lf 16778534920)) (node (lf 1384489) (lf 134704470319301) (lf 3424553) (lf 111061814788104)) (node (lf 1089973376620322962) (lf 8523604059) (lf 3383707) (lf 909817294212071438))) (node (node (node (lf 2751668233) (lf 115460666966066) (lf 2751668233) (lf 2751668233)) (lf 516153) (lf 16443662547) (lf 7379535385880762466334)) (node (node (lf 102815008776339) (lf 1126027463479853126) (lf 102815008776339) (lf 102815008776339)) (lf 12322848423588720590862) (lf 1153060609204125884) (lf 11141390374)) (node (lf 1425580) (lf 135804653068487) (lf 3522881) (lf 6567680478356856487948)) (node (lf 135802102669491) (lf 778321) (lf 8043492064049366286352) (lf 909835985910022158))) (node (node (node (lf 1171471) (lf 1949898) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 139104664576181) (lf 9150566932148176764958)) (node (lf 10551960982613844549646) (lf 7583965201) (lf 2105585) (lf 1098987171535028294)) (node (lf 131403519221927) (lf 1794139) (lf 3391829) (lf 9002902897670079692812)) (node (lf 12416622761) (lf 1990885) (lf 7379409283991684235292) (lf 84672327663636))) (node (node (node (lf 10403094675) (lf 9076689881661633511450) (lf 10403094675) (lf 10403094675)) (lf 117661167575234) (lf 1144050661371822294) (lf 8043618185729653817398)) (node (lf 160532187643941) (lf 120410819158163) (lf 3178773) (lf 945837291111350280)) (node (lf 11879702673) (lf 8389369947) (lf 3309941) (lf 90169483231246)) (node (lf 4094124061) (lf 136904835899561) (lf 8043591149838238384156) (lf 1099009160895168532)))) (node (node (node (node (lf 11074117765) (lf 97867675353126) (lf 11074117765) (lf 11074117765)) (lf 4228243487) (lf 140203773255855) (lf 9371927859933582409756)) (node (node (lf 10330573028833030774804) (lf 1126008770439725106) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 119860593516738) (lf 1144052860663513274) (lf 1157516373229092878)) (node (lf 89464347826477860678565896) (lf 9003002018649834406036) (lf 3162419) (lf 130853829492744)) (node (lf 64324987412501) (lf 8523604047) (lf 3506559) (lf 6567788565847425204238))) (node (node (node (lf 24740957921293) (lf 135251876560946) (lf 24740957921293) (lf 24740957921293)) (lf 1564857) (lf 16577880243) (lf 7896044219945569435678)) (node (node (lf 1286173) (lf 16779165898) (lf 1286173) (lf 1286173)) (lf 122609439695047) (lf 14093889002893308837950) (lf 2105546)) (node (lf 3020201997) (lf 8120901717) (lf 3227973) (lf 90169349013516)) (node (lf 135802505322663) (lf 106390194915959185433296928) (lf 6862891440528599253016) (lf 9002902898769591320590))) (node (node (node (lf 43433863553039) (lf 127557442535506) (lf 43433863553039) (lf 43433863553039)) (lf 178126521434181) (lf 139104664461525) (lf 7822230229749414133804)) (node (lf 1318945) (lf 14027448465) (lf 3449251) (lf 9395339272)) (node (lf 12819226767) (lf 121510733439131) (lf 3440993) (lf 1071984264059093004)) (node (lf 16711622825) (lf 15638241477) (lf 7895918118056491204636) (lf 107762072190996))) (node (node (node (lf 14161240211) (lf 9076599815166644076580) (lf 14161240211) (lf 14161240211)) (lf 57729259970569) (lf 66528440393833) (lf 8043735281518988918842)) (node (lf 125905692565637) (lf 8929206034056162730178) (lf 3424537) (lf 11945787400)) (node (lf 16174686381) (lf 8389369885) (lf 3424633) (lf 108861181181966)) (node (lf 8389107741) (lf 132506789159081) (lf 7600896313666168111132) (lf 97866870046746)))) (node (node (node (node (lf 13221798021) (lf 115459861659686) (lf 13221798021) (lf 13221798021)) (lf 12819325103) (lf 139654017433774) (lf 8043555122140730982430)) (node (node (lf 118759605141657) (lf 1071965576119238724) (lf 118759605141657) (lf 118759605141657)) (lf 114912724082829) (lf 2072701) (lf 1098966829294845966)) (node (lf 128104984289447) (lf 1761367) (lf 3424565) (lf 1098987168514752520)) (node (lf 9002857885867424759972) (lf 14967070927) (lf 981891931620196380) (lf 7305712371992677990414))) (node (node (node (lf 95117487743109) (lf 13557612614) (lf 95117487743109) (lf 95117487743109)) (lf 1548465) (lf 9224480056519836713138) (lf 9297996769550045495326)) (node (lf 121506572181645) (lf 122609439694991) (lf 9445881518900173848766) (lf 2048161)) (node (lf 11611185293) (lf 14564384981) (lf 3211591) (lf 127552744914956)) (node (lf 8120639541) (lf 1826977) (lf 7822230218754297856024) (lf 130855440859150))) (node (node (node (lf 113261375783055) (lf 16376512628) (lf 113261375783055) (lf 113261375783055)) (lf 8412634141899923931268) (lf 140204444672243) (lf 8043618181331607306286)) (node (lf 270353) (lf 16174948553) (lf 3244301) (lf 9529573384)) (node (lf 131403384938639) (lf 138003676356811) (lf 3211625) (lf 6051198666989325418510)) (node (lf 16845873339) (lf 15369543845) (lf 9297870667660967264284) (lf 15973122068))) (node (node (node (lf 29139004497941) (lf 909835987520634918) (lf 29139004497941) (lf 29139004497941)) (lf 128106595147973) (lf 113643749955258445145505848) (lf 9371927876426256826426)) (node (lf 1026919682362613892) (lf 1744981) (lf 3277083) (lf 14093533192)) (node (lf 168228903354419) (lf 14832853149) (lf 3187075) (lf 15973072910)) (node (lf 16980091067) (lf 1117020815994978472) (lf 8855274910680699322396) (lf 15973171226)))) (node (node (node (node (lf 319503) (lf 135251071254566) (lf 319503) (lf 319503)) (lf 12819292319) (lf 9445818464106941382832) (lf 7822230222052832739358)) (node (node (lf 50031738724379) (lf 1071972173323321414) (lf 50031738724379) (lf 50031738724379)) (lf 990906280989769924) (lf 139105067049149) (lf 801729254290505748)) (node (lf 8560118009301034123428) (lf 135804250415303) (lf 3408193) (lf 1099005860212703240)) (node (lf 9002857885867424645268) (lf 17114587351) (lf 5829873768000938803216) (lf 1125997772907364366))) (node (node (node (lf 774704907479523460) (lf 134153707094086) (lf 774704907479523460) (lf 774704907479523460)) (lf 1450145) (lf 68727329169461) (lf 8043708244528061857822)) (node (lf 1302559) (lf 8781650092566125297806) (lf 1056881) (lf 130852689494042)) (node (lf 11142112670088899641358) (lf 14564368585) (lf 3162451) (lf 7305793435686459179020)) (node (lf 12416639157) (lf 1777873) (lf 6420178592157042720796) (lf 9002956941965119864846))) (node (node (node (lf 82209907429036952849072136) (lf 7748524308352129875994) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1468220762757857351) (lf 140204310421719) (lf 8855392017465150701620)) (node (lf 1319057) (lf 185823237144659) (lf 3440913) (lf 1098956382188716040)) (node (lf 3288670225) (lf 138003407790235) (lf 3506545) (lf 7748299121773691174926)) (node (lf 16845856947) (lf 66528037642281) (lf 8043555121041219354652) (lf 6567788569145960087572))) (node (node (node (lf 1243039680132481045) (lf 137452510822438) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 128107668906181) (lf 9445854497302812360920) (lf 88520619204628)) (node (lf 100067236446375) (lf 64327135043605) (lf 3178789) (lf 16509747208)) (node (lf 102816619585683) (lf 16980353229) (lf 3473789) (lf 7305604285601620901902)) (node (lf 12684992669) (lf 1024045) (lf 8043681221830785957916) (lf 97867541135396))))) (node (node (node (node (node (lf 1597587) (lf 15973253156) (lf 1597587) (lf 1597587)) (lf 8523341883) (lf 140203907735759) (lf 8855419025868775440412)) (node (node (lf 7822230220957885309074) (lf 8560181060790966075442) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 981897982156300482) (lf 140204578660539) (lf 725160913396727822)) (node (lf 57727112241189) (lf 119311307415701) (lf 3457321) (lf 945847186716147720)) (node (lf 1482805) (lf 6376087583) (lf 3408255) (lf 1071946880797409294))) (node (node (node (lf 22541666230281) (lf 127555295051826) (lf 22541666230281) (lf 22541666230281)) (lf 516145) (lf 16443662515) (lf 7527109338470707314718)) (node (node (lf 120409073901723) (lf 1099009164250611782) (lf 120409073901723) (lf 120409073901723)) (lf 114912858300615) (lf 1720445434923499582) (lf 11946696754)) (node (lf 1523884) (lf 1108007568621101266) (lf 3547567) (lf 7305550241306580729868)) (node (lf 135802102669479) (lf 761945) (lf 7822230214356251344912) (lf 7748524301755060109326))) (node (node (node (lf 2080514063) (lf 16376217716) (lf 2080514063) (lf 2080514063)) (lf 1728707) (lf 139104933028053) (lf 9298140884738121613342)) (node (lf 999887088878043278) (lf 14027448525) (lf 3187075) (lf 137452242346054)) (node (lf 12819226791) (lf 52232909905947) (lf 3318163) (lf 9076689873965052117004)) (node (lf 12416622745) (lf 1876163) (lf 7526983236581629083676) (lf 90169885884436))) (node (node (node (lf 12013707411) (lf 1126008768829112346) (lf 12013707411) (lf 12013707411)) (lf 117661570228418) (lf 1144050661371822262) (lf 8043681238323460374586)) (node (lf 160532187676709) (lf 120410953375891) (lf 3227925) (lf 130851815981064)) (node (lf 16174686383) (lf 6241869853) (lf 3252619) (lf 91268994875406)) (node (lf 8389107771) (lf 128108474212521) (lf 6863008536317934354460) (lf 1108016360149925908)))) (node (node (node (node (lf 13221601413) (lf 107763280150566) (lf 13221601413) (lf 13221601413)) (lf 8523341871) (lf 139654084813006) (lf 6862945487022662680606)) (node (node (lf 10330573028833030774792) (lf 9076897060438632464434) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1679437) (lf 1144052860663316666) (lf 1157533965415399438)) (node (lf 97318121824421) (lf 9002984002601856041108) (lf 3277107) (lf 130855037599752)) (node (lf 64324987297813) (lf 6375989279) (lf 3539327) (lf 909818393723715598))) (node (node (node (lf 42333143965709) (lf 108864805060676) (lf 42333143965709) (lf 42333143965709)) (lf 1564849) (lf 16846315731) (lf 8043618172535514284062)) (node (node (lf 15944730714125) (lf 137455329689716) (lf 15944730714125) (lf 15944730714125)) (lf 131405532717255) (lf 140204578889967) (lf 14094180434)) (node (lf 11879686309) (lf 5973385241) (lf 3260741) (lf 91268860657676)) (node (lf 1107989974287311026) (lf 1827037) (lf 8043483061248158040088) (lf 1126008768023805966))) (node (node (node (lf 113811198713999) (lf 15973630034) (lf 113811198713999) (lf 113811198713999)) (lf 178126521466949) (lf 139104664461493) (lf 8043618180232095678508)) (node (lf 270367) (lf 14027432137) (lf 3482023) (lf 891789696731021320)) (node (lf 16040583343) (lf 138003542139083) (lf 3490145) (lf 1108016359613054988)) (node (lf 1531963) (lf 15638241445) (lf 8043492070646436053020) (lf 108861583835156))) (node (node (node (lf 14161436819) (lf 7305712385186817523750) (lf 14161436819) (lf 14161436819)) (lf 99135754527527676485861384) (lf 66528440393817) (lf 8855419042361449857082)) (node (lf 810742502202318980) (lf 8929188018558074372242) (lf 3473689) (lf 13153894408)) (node (lf 16174686377) (lf 14832853205) (lf 3449251) (lf 13557153806)) (node (lf 12685107381) (lf 136904835670185) (lf 7822257242551085383708) (lf 108861986488346)))) (node (node (node (node (lf 122889) (lf 127554489745446) (lf 122889) (lf 122889)) (lf 12819325087) (lf 1974385) (lf 6862972508620426952734)) (node (node (lf 1269787) (lf 9002902928456405270596) (lf 1269787) (lf 1269787)) (lf 121509793849541) (lf 8389566557) (lf 1107974028549603342)) (node (lf 128105521160359) (lf 48934106587207) (lf 3359035) (lf 15973564424)) (node (lf 9002857885867424759956) (lf 17114587355) (lf 878304192522305566) (lf 909824990793580558))) (node (node (node (lf 112710479126669) (lf 115462009143366) (lf 112710479126669) (lf 112710479126669)) (lf 1548449) (lf 2007157) (lf 9371783745845017919518)) (node (lf 6936696433977169445004) (lf 131405532717199) (lf 1056895) (lf 747686059164614682)) (node (lf 12684992653) (lf 14564384969) (lf 3424585) (lf 15973056524)) (node (lf 3825541145) (lf 1810649) (lf 8043618169236979400728) (lf 1098989369283215374))) (node (node (node (lf 927837191354318991) (lf 16510730358) (lf 927837191354318991) (lf 927837191354318991)) (lf 8412670170696942895236) (lf 140204444672215) (lf 8043618184630142189620)) (node (lf 1319071) (lf 14027399313) (lf 3260685) (lf 747675606019325960)) (node (lf 8781505959783715618958) (lf 122610245001371) (lf 3285391) (lf 6567707501054132387854)) (node (lf 12819325083) (lf 1099005867796758692) (lf 9371657643955939688476) (lf 134150351650836))) (node (node (node (lf 46731190542357) (lf 1071965574105972774) (lf 46731190542357) (lf 46731190542357)) (lf 128107132035271) (lf 113643749955257345633878072) (lf 8855392028460266979400)) (node (lf 1026919682631049348) (lf 64327135158341) (lf 3391773) (lf 15570108424)) (node (lf 168229171789875) (lf 14832804045) (lf 3219847) (lf 134149948997646)) (node (lf 12685058221) (lf 1117024664621220008) (lf 9150422815860589019164) (lf 134150754304026)))) (node (node (node (node (lf 581647) (lf 16778575910) (lf 581647) (lf 581647)) (lf 17114325175) (lf 1153054011328954544) (lf 8043591150937750011934)) (node (node (lf 50031738740763) (lf 9002956972751445442630) (lf 50031738740763) (lf 50031738740763)) (lf 990906280989769868) (lf 1153060609606975708) (lf 130852689444884)) (node (lf 1044936280432255142) (lf 122609976631495) (lf 3440961) (lf 134156391448584)) (node (lf 1499191) (lf 14967038111) (lf 6862891436130552741904) (lf 7305793436785970806798))) (node (node (node (lf 918820095555379332) (lf 16778838086) (lf 918820095555379332) (lf 918820095555379332)) (lf 9445588753034933305504) (lf 1675405039931916340) (lf 8043735266125826129950)) (node (lf 34636696870927) (lf 8781650092566125265038) (lf 2105599) (lf 1157533967026012198)) (node (lf 11879702695) (lf 16711885013) (lf 3277139) (lf 7748524300655548481548)) (node (lf 12416639145) (lf 1777825) (lf 6641539521041959993372) (lf 1071984264193310734))) (node (node (node (lf 82209907429036952849055752) (lf 8560181047596826542106) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 118211393167559) (lf 140204310421687) (lf 9150539922645040398388)) (node (lf 1351717) (lf 185823505580115) (lf 3457297) (lf 9932275720)) (node (lf 7583703057) (lf 9224371956933029675162) (lf 3539313) (lf 1071938084704256014)) (node (lf 16845856923) (lf 1621357445551554600) (lf 6862972507520915324956) (lf 1071947980711706644))) (node (node (node (lf 1243039680132513813) (lf 137454926741542) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 8560262142083443769540) (lf 9445854497302812229816) (lf 16778535041)) (node (lf 11678318759) (lf 102762974726248130400632852) (lf 3260709) (lf 2048008)) (node (lf 1089973376620331187) (lf 14832738461) (lf 3506557) (lf 1071941383239188494)) (node (lf 16980091053) (lf 630829) (lf 8043699236229295472668) (lf 108862657576996))))) (node (node (node (node (node (lf 13020315780) (lf 134151425392676) (lf 13020315780) (lf 13020315780)) (lf 4228309023) (lf 140203907735727) (lf 9150566931048665137180)) (node (node (lf 7822230218758660702340) (lf 1071965574911279154) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 113263389532354) (lf 138005018534075) (lf 10805690382)) (node (lf 57727112224777) (lf 121510330671253) (lf 3506473) (lf 130853024088072)) (node (lf 29140480991253) (lf 8523604055) (lf 3441023) (lf 9002749776382260445198))) (node (node (node (lf 40133852274697) (lf 15973367858) (lf 40133852274697) (lf 40133852274697)) (lf 96718788214909369626001440) (lf 16846348531) (lf 7600896314765679738910)) (node (node (lf 981886983952629915) (lf 1108016363505369158) (lf 981886983952629915) (lf 981886983952629915)) (lf 131405666967755) (lf 14093889002893308837950) (lf 13288874054)) (node (lf 1523886) (lf 1108007568621101254) (lf 3178821) (lf 1071934786035105804)) (node (lf 105015642841255) (lf 1056857) (lf 8043618164838932889616) (lf 8560181040999756775438))) (node (node (node (lf 25840603766799) (lf 16510435446) (lf 25840603766799) (lf 25840603766799)) (lf 1613893) (lf 139104933028021) (lf 9371927861033094037534)) (node (lf 999903581619609754) (lf 14027448521) (lf 3318163) (lf 137454524047464)) (node (lf 11745419407) (lf 121510733439179) (lf 3375457) (lf 1126008767889588236)) (node (lf 16711622837) (lf 16242213058) (lf 7600770212876601507868) (lf 91269397528596))) (node (node (node (lf 14161191059) (lf 7305712384087305895972) (lf 14161191059) (lf 14161191059)) (lf 1646665) (lf 1117028513516011702) (lf 8043699252721969889338)) (node (lf 99517413531813) (lf 133605092909203) (lf 3293461) (lf 11006148616)) (node (lf 11879686313) (lf 8389369941) (lf 3375481) (lf 97866064740366)) (node (lf 4094074909) (lf 136905372803273) (lf 8043600157037493141532) (lf 90170288537626)))) (node (node (node (node (lf 11074183301) (lf 108862791794726) (lf 11074183301) (lf 11074183301)) (lf 8523341855) (lf 139654084812974) (lf 8043537107742221467678)) (node (node (lf 84628054252200188107194376) (lf 7748524331441874059332) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5167947789) (lf 1135045111048782010) (lf 111061480095758)) (node (lf 101716168335525) (lf 9003002017000365523092) (lf 3309875) (lf 945864778902454280)) (node (lf 93091568025198314593222676) (lf 8523603999) (lf 878288799225069596) (lf 1071947980309053454))) (node (node (node (lf 1207006483456327693) (lf 13557596228) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 1564833) (lf 16846315699) (lf 8855274911780210950174)) (node (node (lf 51129237069845) (lf 137454927102034) (lf 51129237069845) (lf 51129237069845)) (lf 113813078204559) (lf 9445881521099733975230) (lf 1949857)) (node (lf 11879686285) (lf 5973286937) (lf 3293509) (lf 97865930522636)) (node (lf 3825655833) (lf 1827033) (lf 6862900447727854010392) (lf 945866981952339982))) (node (node (node (lf 95668115996815) (lf 15973810280) (lf 95668115996815) (lf 95668115996815)) (lf 117111747322053) (lf 139104664330421) (lf 7822320301741961707564)) (node (lf 270365) (lf 16174948557) (lf 3514795) (lf 130851279044616)) (node (lf 16040452239) (lf 122610245066955) (lf 3514795) (lf 137454926528524)) (node (lf 1414164371881812018) (lf 16443547845) (lf 8855148809891132719132) (lf 13557202964))) (node (node (node (lf 945853788618653843) (lf 1071954578989531174) (lf 945853788618653843) (lf 945853788618653843)) (lf 114912455614661) (lf 66528440393785) (lf 9150566947541339553850)) (node (lf 1026919682631073957) (lf 8929206032956583854226) (lf 3490073) (lf 13288128520)) (node (lf 1466419) (lf 14832853197) (lf 3506553) (lf 115458251046926)) (node (lf 12685107373) (lf 1117024664621449416) (lf 7896044218846057807900) (lf 13557252122)))) (node (node (node (node (lf 319497) (lf 15973269542) (lf 319497) (lf 319497)) (lf 17114325179) (lf 13577380161131920359472) (lf 8043564129339985739806)) (node (node (lf 32437673631771) (lf 1126008771647684676) (lf 32437673631771) (lf 32437673631771)) (lf 112713566560397) (lf 8389566525) (lf 137449759162382)) (node (lf 128104984289445) (lf 65426781003847) (lf 3350935) (lf 134153975529480)) (node (lf 9002839869819446395028) (lf 14967070879) (lf 981891931754414110) (lf 1071954577378918414))) (node (node (node (lf 112711552868493) (lf 127556637229126) (lf 112711552868493) (lf 112711552868493)) (lf 1515697) (lf 68727597867093) (lf 8043681222930297585694)) (node (lf 8117414157133615939732) (lf 131405532684431) (lf 1056893) (lf 891801247240732698)) (node (lf 846773498580074636) (lf 16711885015) (lf 3359055) (lf 7305712370893166362636)) (node (lf 8120639529) (lf 1810641) (lf 6198817663272125448220) (lf 137452510625806))) (node (node (node (lf 113261375897743) (lf 2048238) (lf 113261375897743) (lf 113261375897743)) (lf 8412670172895966150788) (lf 140204444672183) (lf 7822320306140008218676)) (node (lf 1319069) (lf 1728595) (lf 3293453) (lf 891790796242665480)) (node (lf 3288719377) (lf 138003407855819) (lf 3457393) (lf 7305577264003856629774)) (node (lf 16845889723) (lf 1908841) (lf 6862945485923151052828) (lf 135249863294996))) (node (node (node (lf 46732801155093) (lf 1126008769634418726) (lf 46732801155093) (lf 46732801155093)) (lf 128107668906183) (lf 136905775456473) (lf 9298113886230101524552)) (node (lf 1368103) (lf 46734814781461) (lf 3359007) (lf 1949704)) (node (lf 168229171806259) (lf 16980353237) (lf 3391869) (lf 135249460641806)) (node (lf 12685058205) (lf 1024113) (lf 9297996768450533867548) (lf 135250265948186)))) (node (node (node (node (lf 581671) (lf 108863597101106) (lf 581671) (lf 581671)) (lf 12819226783) (lf 16577896691) (lf 6863008537417445982238)) (node (node (lf 1270064576834289691) (lf 9076743949046417866822) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 990906280989720716) (lf 1153060609606975676) (lf 10805788698)) (node (lf 1044936280432255140) (lf 135804653068499) (lf 3473729) (lf 16779165704)) (node (lf 65424633258023) (lf 17114587343) (lf 8043483056850111528976) (lf 1071964472983715854))) (node (node (node (lf 918828891648401540) (lf 14094516306) (lf 918828891648401540) (lf 918828891648401540)) (lf 1614019) (lf 1675407238955171892) (lf 8043744273325080887326)) (node (lf 52228882915343) (lf 5436465169) (lf 2105597) (lf 137450094862374)) (node (lf 11879702671) (lf 16711885001) (lf 3293523) (lf 8560181039900245147660)) (node (lf 12416639129) (lf 1712289) (lf 6715326497336932417564) (lf 1099009160492515342))) (node (node (node (lf 936845490254913678) (lf 1071965573300666394) (lf 936845490254913678) (lf 936845490254913678)) (lf 963883583378350274) (lf 135805995245751) (lf 9298113875234985246772)) (node (lf 29140078370853) (lf 120410953392339) (lf 3490065) (lf 891794094777597960)) (node (lf 11879702701) (lf 6241869909) (lf 3178869) (lf 9002677718788222386190)) (node (lf 9224227824150620029082) (lf 132506789388457) (lf 8043564128240474112028) (lf 1071965572898013204))) (node (node (node (lf 99516339626131) (lf 7305793456577180106802) (lf 99516339626131) (lf 99516339626131)) (lf 1044953874766045382) (lf 9445854497302006923448) (lf 1318920)) (node (lf 12215189671) (lf 119311307530437) (lf 3309861) (lf 891797393312530440)) (node (lf 1089971177462849682) (lf 6376087639) (lf 3539325) (lf 6567779558648170446862)) (node (lf 4228341815) (lf 8389533773) (lf 8043708243428550230044) (lf 13557334052))))) (node (node (node (node (node (lf 10000375941) (lf 16778559524) (lf 10000375941) (lf 10000375941)) (lf 8523341879) (lf 132507191861423) (lf 9298140883638609985564)) (node (node (lf 7822230220957885309060) (lf 9002902918560800620594) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 119860459299010) (lf 1144052860663513306) (lf 738678859104550926)) (node (lf 89462576903014139050622984) (lf 9003002018649834406084) (lf 3359023) (lf 891810587452260360)) (node (lf 64324987412517) (lf 6376054815) (lf 3473791) (lf 1125990076325855246))) (node (node (node (lf 1155085) (lf 134152364916786) (lf 1155085) (lf 1155085)) (lf 1564861) (lf 16577880275) (lf 7822257243650597011486)) (node (node (lf 981886983818403986) (lf 137454927003718) (lf 981886983818403986) (lf 981886983818403986)) (lf 131405666967751) (lf 1720445434923302974) (lf 1654945)) (node (lf 1417261) (lf 5973401625) (lf 3195205) (lf 81373255860236)) (node (lf 135801968418983) (lf 729121) (lf 5829873772398985314328) (lf 1071965572495360014))) (node (node (node (lf 43432789811215) (lf 2048202) (lf 43432789811215) (lf 43432789811215)) (lf 178125984563269) (lf 136905641074869) (lf 8043618178033072422952)) (node (lf 999903581619609742) (lf 16174948559) (lf 3350935) (lf 16779165857)) (node (lf 16040452263) (lf 138003542139091) (lf 3408225) (lf 1098989369148997644)) (node (lf 12416524441) (lf 16443580645) (lf 7822131141761518780444) (lf 97866467393556))) (node (node (node (lf 12013756563) (lf 1071954578855313444) (lf 12013756563) (lf 12013756563)) (lf 57729259987013) (lf 2039929) (lf 8043708259921224646714)) (node (lf 125905692598437) (lf 133605361344659) (lf 3326229) (lf 11140382728)) (node (lf 11879686289) (lf 6241820701) (lf 3408249) (lf 107761669537806)) (node (lf 8389107765) (lf 136905372803241) (lf 7379535384781250838556) (lf 91269800181786)))) (node (node (node (node (lf 13221666949) (lf 13557350438) (lf 13221666949) (lf 13221666949)) (lf 12819325111) (lf 131957436039342) (lf 6862963501421172195358)) (node (node (lf 972878685320454292) (lf 8560181070686570725444) (lf 972878685320454292) (lf 972878685320454292)) (lf 114912724082885) (lf 1144052310303523002) (lf 945844441963970574)) (node (lf 128104447402149) (lf 9003002018649834291348) (lf 3326259) (lf 130855171833864)) (node (lf 134702591025331) (lf 14967070935) (lf 878304192388087836) (lf 1125991175837499406))) (node (node (node (lf 1207006484530167821) (lf 15973515332) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1548473) (lf 16309182643) (lf 9150422816960100646942)) (node (lf 85837127663781805736230924) (lf 131406606491851) (lf 9445881521099197104318) (lf 2105582)) (node (lf 12684992677) (lf 8120901657) (lf 3342661) (lf 108861046964236)) (node (lf 3825639449) (lf 1827025) (lf 8043492068447412797464) (lf 1044946173754671118))) (node (node (node (lf 113260302041231) (lf 134155988795496) (lf 113260302041231) (lf 113260302041231)) (lf 8412670172896167502018) (lf 2023543) (lf 8855392013067104190508)) (node (lf 270361) (lf 14027432081) (lf 3547567) (lf 666610811518697480)) (node (lf 131404458746023) (lf 138003676356819) (lf 3539297) (lf 81373390077966)) (node (lf 12685107379) (lf 16443547813) (lf 9150296715071022415900) (lf 115458653700116))) (node (node (node (lf 1220629) (lf 1071964474594328614) (lf 1220629) (lf 1220629)) (lf 119310502125765) (lf 113643749955258445950812216) (lf 9298140900131284402234)) (node (lf 1026915284316102788) (lf 8929206034056095482002) (lf 3522841) (lf 1654792)) (node (lf 32439284441139) (lf 16980353243) (lf 3539321) (lf 127552879132686)) (node (lf 12685107357) (lf 1080992018976014504) (lf 8043618171436002656284) (lf 115459056353306)))) (node (node (node (node (lf 581641) (lf 134151559610406) (lf 581641) (lf 581641)) (lf 12819292335) (lf 1153054011731607728) (lf 6862999530218191224862)) (node (node (lf 50029859676187) (lf 8560235114981610897478) (lf 50029859676187) (lf 50029859676187)) (lf 121509793849485) (lf 14020102025498824769596) (lf 10805739540)) (node (lf 128105521160357) (lf 119311441748167) (lf 3375425) (lf 16778870792)) (node (lf 9002857884217955877012) (lf 14967038159) (lf 981891933633462330) (lf 9002812826777043746830))) (node (node (node (lf 112711552966797) (lf 15973531718) (lf 112711552966797) (lf 112711552966797)) (lf 1515681) (lf 68727597867061) (lf 8043699237328807100446)) (node (lf 8117414157133615939724) (lf 8191291231262545068174) (lf 1056889) (lf 111061480194074)) (node (lf 1360121175547961358) (lf 14564384921) (lf 3539279) (lf 1071954577244700684)) (node (lf 8120639513) (lf 1810593) (lf 6346391615862070296604) (lf 1071972169565224974))) (node (node (node (lf 82209907429036952849072140) (lf 16779214964) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1630279) (lf 136905775308983) (lf 8043735278220454035508)) (node (lf 1319065) (lf 1522266157846528083) (lf 3326221) (lf 111060203978760)) (node (lf 3288702993) (lf 120410684874907) (lf 3482023) (lf 909808498118918158)) (node (lf 12550824091) (lf 66528037642313) (lf 8043537106642709839900) (lf 16778428436))) (node (node (node (lf 1243039678521868309) (lf 130855441055782) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 128107132035269) (lf 136905775456441) (lf 88520216551438)) (node (lf 100617059377319) (lf 64327135158293) (lf 3490079) (lf 16375513096)) (node (lf 102816485367955) (lf 14832803997) (lf 3416479) (lf 16778379278)) (node (lf 16980091061) (lf 1024077) (lf 9371783744745506291740) (lf 91270471270436)))) (node (node (node (node (lf 1677860873) (lf 13557448754) (lf 1677860873) (lf 1677860873)) (lf 17114325167) (lf 16846332147) (lf 8043600158137004769310)) (node (node (lf 120407060603027) (lf 1126015368851767366) (lf 120407060603027) (lf 120407060603027)) (lf 1695823) (lf 1153060609606779068) (lf 11007172644)) (node (lf 12550791341) (lf 135804116164807) (lf 3506497) (lf 78074720927756)) (node (lf 101717107957927) (lf 778329) (lf 6862900443329807499280) (lf 1126007668512161806))) (node (node (node (lf 918828892453707908) (lf 15570911336) (lf 918828892453707908) (lf 918828892453707908)) (lf 1630403) (lf 139104664576213) (lf 8855419026968287068190)) (node (lf 52231030431771) (lf 5436416017) (lf 2105593) (lf 111062621102130)) (node (lf 16040468655) (lf 14564270233) (lf 3342675) (lf 1071965572361142284)) (node (lf 16711622839) (lf 9445732885817342951584) (lf 6862900449926877265948) (lf 137454926544910))) (node (node (node (lf 936845490254913676) (lf 9002902905366661087258) (lf 936845490254913676) (lf 936845490254913676)) (lf 113263121064130) (lf 140204310192311) (lf 9371900851529957670964)) (node (lf 160531650773029) (lf 118211795902611) (lf 3522833) (lf 111060606681096)) (node (lf 11879702697) (lf 6241869901) (lf 3277173) (lf 84671925010446)) (node (lf 4094124085) (lf 136904835899593) (lf 6862999529118679597084) (lf 9002902902068126203924))) (node (node (node (lf 6641530511650192507012) (lf 1071964475399634994) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1044953874766045380) (lf 9445854496202495295672) (lf 13557309448)) (node (lf 12215238823) (lf 121510330785989) (lf 3326245) (lf 891803990382395400)) (node (lf 1089973376486105234) (lf 6376087631) (lf 3359103) (lf 7305649321597894688782)) (node (lf 4228341807) (lf 8389533741) (lf 8043735265026314502172) (lf 115459727441956))))))
set_option maxRecDepth 524288 in
private def p15606 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14b4179824912560b5a4b1c06b05dd25862a0851e92bf076c092495d881212c24adc01104a125660cf8957822603f24aac163082d097619c833104b9254e00a86ea92a30154027810f82c2017a078c10f125e03f407881b9042e06aa4a7c26504c1253624b85410a31252e0cd80fc92930cc418783ab06491e363c6894780261bd2384c0170e11251600e87389287031402a4711802a1c424a0c1f302ba08ea44dc01d1135225e00e88968e0f0054383493f85e610f249ec19d02e10b3616688e692770edc1de80d501b20a6401d4939803a226249bc169082d0d3e00e834e926b0074499c0150dd924c6163825e925f043c07d48e191c2128a496c2d9125709941888260925314b4125434788560bb41758317068d23662468489043623620f8c48f090e07c4250492781f6101c1f941bf837e11ea153c2a704e6097a446c06b02fd1c0e00e888c869f005c3814347868e0d3c1df4925891a128411384b0924710ac1774921859a105a48fc2c7082d247600b86e48283050408880fa9237004c3b3491985ee0b62304c41f0c11245e26b852e84db09b412f491584e2097a489c01d0e1d13de27b8224922313242c2490f84e20982484c33508f5241e0c3817091ef15cc244446988d210ea475c18902e1237e167805c91b7042c07d48d18a8e1422465c2c702d6239a45cc0fb0202037a2fbc2b504bd15ce0fd84a08ae30bd42a1456b830e158e45c81708abf004c379455d847a107c2fb45538306049c0794551899a16222a6c3d104a9150e46282d889b7107c46540cf819e136a066c0cd11a114561958908897f033447b44a7897e237a239c4b708e511c625b8470815f033405744a38966129a237c4b30945034625b846e80b7034402d405781a2015a046c0cf0119022606780888117033c0454497896a125a27bc54d09ed143e28a850e89cf145427344d78a2a135a272c54309c913562a184d48a6715ac299454f8aa6157a278c55309e113462b184d08a9315cc2a845478ae215721d4c54f075115162a483a88a3f151c1d4451d8a8a0ea2112c51f0449032e28e822480b3034402c40c18196030246cc4bb120d021e1218086811f035c04742538022094a322c0d10c89233600488cc897b12f446c468b8382236a02fc0d900bd017606c805c816b035405a4251847a0942059c0d5016502de06a80b6850b090414240c781a6031a062c0d3018910662608418882f130420b4255847a0952175c24305d50ba612182e8849f08f41274261847e098212fc23f04bd0bb612182ec85df090c177428384820a0a143c241050d128625e84a088ff12fc23f44b1897612c223ec4bf08f911ee25f847a88f312fc23c40c381a6030a257c4bb095d12b625d84ac893f12f424f449d897a127224dc4bd093506f606b81bc8b030dc447545018ad614022a5c4910919148611283a90a96148228bc5170449148e11285230a41098e11f82b504c5141e2c085068d131a24357428984821a2c14448af828a03fa35dc24107891a2645784bb098210340a686890032006c35d468b81460152344c68b0d11243613382469217011c02486149213033403981b3011910fe21f84490789241e1c984b085970b2c1b683be882b12e420a4905897a0714222847a810f10a403582ee8107021c0008082837b06f4047490386660e5c16283be91e70ea447980c089b706dc19783a909b60222047c337011d19c60a28124836b06d408444dd8a9a1372322c15b0582015a319c41d0c130f1c1e245f7879a0f122e9c6330c1217dc04d85d28c67191431980970ce1240611f83c491ff093414e464581320254322425387a2094a2abc0cf06d201c447b45038aae140a274c56b09d1146e28d822491fb033c046805b11f713a42b584d889db153427648f980c2001247bc1e9015d23ce27a854489b713a42b585488997132c26d44f58b0213d226fc24b11e60382267c4cf09bd23d612388f301bd155626585548aef01bc187457580ca159e00380048a8315dc2ba42fb85f615042b348f389fa14b62a1852c89df133c27748f18316038a477c4bb073a0efa476c23f04c512961d484a50afe1512475c1f501aa01f404f80b491cb03541b888e491d3107c1e248e587220efa15bc23d058a0e4447282b7077e0a0419c825488371304168841a91cf130420d48e586d60db412a45198a32089215bc2c5056e0efa471c23d04a523864708224856f09bc15b4569847e00122a5c4cf0a9d132626485688a8315dc2a044cd899a152c1d448e18a2e15fe2c0857e91bf0fac23f45118ad6144246ec4250789236e07281f3032123661bc84a0867f10b41e2409181ae0cfc04848d781ae024246ac2410511144e2c0851291a70764092425d847e0972254c4b30951234625a8369044a02bc28c84f38aee13ca467c4b9082a08942aa85570a392336098803891970f3c1e2453d88520f1229ac063000913162c08534817314f421e84c50ac1027605c809c89ff10ac1e244c7898e13fa27cc28b0495130e26184f901c5232617988c785b6231612588c38a4a14e2460c00f000913862b884e0917f150c29e453b8aa614ea45ec27107d922ee055807a8d17006400e868a9173038c28488b78ae213e245ac18702e5142e2a9850a9167002c00245258ae21492458c0ab005d14c62b98530915f130425d81470819) (ReplayFast.packedGroup 6 0x175c1c38137008a011c2ee895d0bf904de06980d50b96164406484f7026e179422885dc870f035406985cb07760ef41c583870bfa180412d827c88a308dc11c80f70853136c08c436581aa021c30383b7046621b424f4329883e123a09cc0d5076e08cc24f84a1083e164424780d1876208b431989f4810f034c06a85cb040203642ce85ab077a12440f183650c0a06dc1978087091603441ea813902ae05540ad85d90bba180c202893682731244245832f036e12d406a80d90b3a034c2e583b1019208b429185170ade14dc2ad850708e2113c25889ff119e180c20184050bfa17741c580470542007409c40d181aa08e41de88e707ea180a043c4b501aa03642ce80d30b960ec406483bd047208b404384ad0ba60e3406883d511ce180c0ad88e081a3034c06a85cb071a12d406c859d01920344301815b0582148c290856f092611ca068c0d301aa172c1c684b501b2167406483bd0472105c25185850b12162c264852308e6055424985dd099a101c15e85fc810f12d406a80d90b3a034c06483bd089e021c1ea84710aca15bc2bf852302ae05540ad85d90bba180c49b840508de174a043c44f096a035406c859d0776034c06483bd076e08e447386c50c06056c1eb83d907fa0ffc29185f90bae17ec2ec858b0ade11bc06883290362174c21985ff0bc21a2c1268307085201ac0c0845f010d0d960f184b50922034c06a85cb040203642ce85ab077608dc06483bd0472114424585d31406239c23e847f0c06113c219815b08de160c2c585410a46125c0d783650bc2111c2ff4a0381aa03642ce8681004a008c2fc83eb0bad1996011868088a312441dd83b1046e08b422884ad08f6107c24644518922114424686b08c5f0364069859f02b618b22f9c0d301aa18bc04b85f28b5b034c06a86648b53034c06a80d70b52025c2d64a018c8a02ac04449ff81b203542ce89c7057a180c20185fc8b5f02541b486428b57034c06a80d70b5e02542d543e7877a08e41f388e6818313d406040cb80b2132c06544f7835a13dc06046658cca18c215bc295001625b41438931056e09424fec35512ea0ba41b989bf047505760ae813493f7097c47682650622230a4fcc1cf024527de0a280fa86530ca421a80d093eb182425649f3873603124f8c1c5088e11fa0b3c16700bd27be0a6812493db098416288ec93d723c40c589e987f210f24f3c287058623524f2c2f308d104f60a4813d032d278e0c289e181c605cc4c2c1270396048a491c2c3085625c42158923130a0bb24efc2f505b5277646981d90246057421688d513b6123c0cb895d031f06840c7817a93b7089c0ea833d1355276613883c907dd275e255840a8103001c04049d5839605ca4e9c147081d274620b83f2939f036406982ad009d2736274851a939707a424b49c9838206e407e49c782b60b0420a48fb836e0cbc04588fb00b1271602282090181270e0dd815f01ee046a4e0c1b701a126fe19c833104c126f618d88ec91870b64461824892630ab4142441b883624c4473427f84be23b4199827e88f30cd423c49bb89ce14ba4dcc1310245127624e84a107560dbc258848e936f050c0cb411f823e24ba4b4c13112d110661638419024204ac47349698242048c4b98968936b0eac14e43938726120c256433d843e08540924253867a0cec12949af842e083c09249ab891621b6247841f094103ce00883d1135603cc077812303d626ba3c4c789056621b210dc39d043612b22a6c54d050926ce208816311cd26b61c7823b06660cc4129495b91ca0e5c12983310475153600883d10a9a0a1c4ad833907220dac162823a93530a1446a825f11da26661c7899892d300240988969135226b4079496192c2125a4d6c1eb135926c60ed80a6935f048c0908211135b057c0cb49ab81e6070407749a9826200244b481c101e505460a880fe934f0dcc11d49a5873a12ba4aec39d12b9268e1f5811c9343099c124499f828a086610c8670933b0d5449141ed824a07b4090499b828e04824ccc333059507460e88122932f049410cc0fb0242083c0dd8994818f08641cd80c6932b05940f6819693270b6c273853e93230364069804d828a01324c7c53f05b1263646182da931710bc1754419858e101c0b184189313051c07f49878736030a4c2c33113070e5c11d48cb881a104446580fa872b10b40bf40a384260e5405180c4929b115c0df43a787460e941d382031299129e0e484a6836306c421b80d093030e6410d845f095925fe092812103da059c09a497d91ce25ee24f89798c121282220c441078925de13c83f092eb0d54143497382420844091497186da0dcc176496f807e00ec0b3805c92830a5c14249038226068c07e44bb897625021a3c4bb068d0b2e25d82ca91cb12ec48142b789760ada1dfc4bb11c908ee25d83be832f12ec11d4195832e08bc0ca46af862a0962354c341053e2352332c0970be918de21e82db117e1582308c29b00160a62307c05d007112961c6820d094917ee2fd8637012a19922dbc5b70c220264307466f83b6048a057c369015d196633780950c0d192632c865d07fe192225dc4bb0d511a26285817089771abc25d868892db0a54142496b892a14824b4c131001203ba4b3c425064513060c580e08977130425d82ab081525960d580fc848f0a2c123492b917e)) (q (ReplayFast.packedGroup 6 0x11ec34885f308d611b44b5404781aa00a404b858f07760ec411b822d008e1ab404485f30d6212ac07b408981b2035404b859b0bb60b0425c83830b52032419780bb0a3a13d44e24047810e00a435680d901aa025c2cd82c10972163c1c185a9019210242f48047017602242f981390bda0c9c4794089865e022205dc0d50b1e08cc1db836106ba17d42f58095887e1282044c0d901aa166c160815b09720eec06483bd099a14742ac84c5082a0a841ea83d704ae09f42f3408781b2035401480970b36163c2d480d30446083405d8209040a174c2ed85e3039a04dc2f885f30582007c47d402981a60354014862b011219ac043820d0412174c0e68650810f035401485ef01a618ac2cb83bd04720224335841711ce02b432c81e906d2035c2d980870cda0cbc0db809501b2169406480bd0ba60e3425185890b16133429182bd02aa199c2038650817b0ef411c841701b21694069862b0192073420186510cce05541c582bd0a4102b611983b712f5022606b80290b66021c336832f036e02542cb80d50bde03642d280d30c56032411983b702b60b0405f8659093e128420f80ad011207941c38652815b165c06b85b301b21694069862b01aa083405d8209040a174c47d86510cc2034401189c30c8d022605e82c102b6148411280ad09da022205ec15b017902fe0ad832f036e07a406580bd817e02f411284dd09da2802065c1e906d20b040ad832f036e14841d480bb099e191405580ce810f0254014859701ae16cc06a85ef01b21694069862b077608dc0648233076e078404381b3035a06bc32386610ca60f9c09b866b0ba60b041c680cb094211ec2538659089e198c1b4832d0949032e06b85b301aa17bc069862b019210cc22384450cd219641b3832b12c10256014859701a618ac06a8233077a0edc11c84b9096a19ec335865912f2239a043c0290402078404380d70b6603542f780d90b4a034c31583bb046e032411983b70472089428c851b09ba13b406585410a02198c0c68647004614543348095094211fc32c83d507ca042433580db05820ffc02d864b004e04d20c6c02904020784043818c8403165c069862b01aa083410285d3026e19820f0c0d5005217bc069862b04660edc0f281e90ca610a432c418d81ae16cc06a85ef01b21694069862b07760324112851909da15040658663094e0254334832b00e60222065c4ed09ba0cb422840958866110c32c8369092d021e06c85a502b2056c32383e70cd500a606c80d3019203542d58087012a07842ca85a100520e7c1d283a306560c9c196832f0c7618f431a8641019604e42e9818d0402148c0ac815b0c1a11bc31f42018776034c0d981af0c1a186c22384a6831b0eec11b80d30b1615f4254844f08f610cc221844c82730eec1d88237045a114c07bc47d13ea11ea065c0d30b2a03540fe82030c3e04dc2e9402981a6021c04a80d90b4216540f085ab046e032406a823301ee18340118159036606342e980cb0c7e12e4160813903fa187c09b864107b200a447e805b00de01c426c861b0992140423981b50866036c0cc40298366056401180d301aa08cc11c8027005202ac2db808d026a13ac06d8503036904e60d981590046089409c84dd0401032e06c80d30b4203241de8239082e100c0e6863900a6185415e890b03fe19dc065418d8b5606cc06c80d3012a16840ac802303c2032425982030272148c11280ab0b16137402d83a1094503de0698087012a03642d085950b56032406a8233076e063407b8221035a06dc0d7861f0c82186c1f3863f058204dc2e98405089e115c31e83850952162426685af08531114250440581a6025406c85a103c20eec11b890508fa06fc2d7864307aa10cc24b85790aaa271a09bc3bb076208dc116845508fa27d40df40f7810e0254069859501aa04dc0ff81fd0406185430f85d3039a18fc07b83f50c850e261d8822d071103de07b823704660edc11c849f094203442144389896212bc212848c839b0ef411c8405082d04de0438095031a036406985a10192035411983bd076e08e409b815502b6185431f841708de101c20286350c72174c4d582bf0712127c25185af0aa104de0438095031a036406985a103c216ac1dd80c90a46146c112857d09d213742288635026e186c0e68641094e10cc22285af089b125c32141cd810e025406981370c3616ac06c85a1019206340f0851b09d2089426e84510c6a11bc31f85170a26148c2be8233076e0734250844d092618ea09bc0c9010e02540c681e10a3613a42d58071026e0232249c073003e02320e6c08703c2025406980d50b5e190c24b843707fe10cc30d85b70d1605b40e6446f877a08e41f488e688a3009415f8365811a0806055805a831b034c25c84b70c7e0f9c3204137810e034c04a85ab01b2007c2d040878b5608dc06c80d30192035411983b70472035c2e5859d0402021c30384a1086604dc22284430bc2020c2ff81df035e01d419586790272175c1f3860302b6146c2748511011a063401280db134617e209cc02302b227340464137876e08cc06a80870c0e127c250841f01a6172c10085910b560ef411c86050272239c3018365026e077c2f0838788960f1209bc0d501b216740ad832f036e12dc21980d30b96032411685230a2e15bc283847313820f5c1ec844f0bf2) (q (ReplayFast.packedGroup 6 0x132424b843308fe173c0db83d9036208942da85bb03fa039434585bd034e046200fc3d500a6035406c80d30b320b040ad84b901ae169c1dd823708fa173c0db83d70b82007c024405786c20d742e880950b8d007e06a80d901a6166406b801f0b4d012606a80d901a6166406b85a701920ef41db808b09d613a4265854500b60d7c1ae80270b8623fc2e3404784660edc02484a1008e0edc11984a10711014e06a80d30b1a035c2d38327065e172409c85ce8093011406a80290056026c06c80d30132166401185cd0582056c25c858d01ae169c0648433009217441b081e3092e15ec266832b064e0cbc2e385c90b9e111c09c85bb0ba606bc1d3404981aa00a4015809b01a602642c68233076e127c20f8387005200ac04d809901aa034c2dd858d01ae169c21f85c7010601d434d4045805200ac04d80d501a602642c680d70b4e0ec411983b7045a0df41c085c90ba6011425884af08be11642de83c5091a1284224844b0b8e16ec041817b00ea05bc34c404581aa00a401580990136034c2c68233076e01140f181df0ba216ec250844b0881011601580290136026406980d50702174c1bf85c5081216e40ff80d70b4e16341be85c90272173c0db80d90b32008c2e682c102b6032446783d70b82096c04b89810d8603fc00e86bc804700a401580990136034c06a83bd0472105c011838106fe174c20185c4804700a4015809b0132012402280d301aa16341de8239082e239c05685d103c60d8425a83d501b2166406b85a7077608dc06484cd075215142bd850509de14cc24b843300461704012826b048a014c2e7847b0d0212ac24540538866034c06b80d50b4e0eec1db81b7086a02342bb85c6804710cc02480d301aa16341de823911ce02b42e883d501b2166406b85a7046e08cc039846f0b9e16d40db8437004605640da85bb011a036c03781988093034c06b80d50b4e0cb419785c100e6173a022c02b01a600a404d809901aa16341de8239082e239c05685d103c612d406c859901ae169c06483a1057a0afc2e285c1010e101c03985d30b72173c1018155036e2382015c02901b2034c06480d504660ef41db82390b5201142c985bf0b3e02bc02985f3036e00ac1d082c1057a18b43128417010e101c4be85d30c2616b4105815503d22382015c0290b52014c2f9832f036e02bc06980d5008a16fc1b180d90b3e032401585d3070213341d48589099e13bc02484a30446114405d8621004611bc3054049805216a402985f3065e032406980d5008a16fc1b180af0056174c1c080bc805702bc01485a900a617cc19780d301aa01142df8363019201c41d484ef099e13342b681b701b2167c2c983bd047202fc31280cb11ce07341ea80ad0c2611cc2d68155009210d422880570c4e00ac31040cb81a6011405780290b52014c2f9832f01aa16fc1b180c900e202f61d481b701b202f42cf40bf815e00a42d480530be60cbc06980d5008a16fc1b180c900e20ea40db80d90b3e021c05ec62f003e02ee27784cf06c901c601480530be6034c06a80450b7e0d8c2d4837d06860dfc314862500e21024092409789560eec1d8832480e30cbc06980d50b7e164c1d88233076e08b425884af089e116424683c50942112c21984490c2e2704313807105f5021e1de82390806105a029c0af01a601142c9802901aa021c04b805306fa0e0431481390ba502be06980450b26035411983bd076e08e425c84b3096a18b42e9863111ce0344250409781a6011406a85bf0b2600a42d483bb046e0cac193832d0c4e18a431081390ba601cc317802b012e11f423f89f108ae110c30b861d0b5a079c03881af040e033204bc0d30b2604e406c859f04660edc1f5860b004626ac340402b81a603642cf80d50b7e0ef41db8027005623fc3114073877a08e4039408781a603642cf83bd04720b0415f862d0c4201ce1f288e680a700a406980d5008a16fc1b180d90b3e16a406483bd0472133428f83a90af6141427984cf09de014c31688e707ce0f94305862102b206cc22840538052034c06a80450b7e0d8c06c859f0b520eec11b8233077a0edc209815b00a610cc250847f0b5a0f541fe83ff0c4616dc0398627010e185c0d7855708a2009c47f8620810f034c06a85bf03d203642cf82370466021c01380af00b601bc011819901ca182a043c233077a0edc11c8135053a0f2c072824d07dd01ce06980d90b3e03542df8233047201cc21c84bf0c2e009c09a80db01ca182c01181b30211014e06980d90b3e03542df8233076e272c31884a1088611143138617035e124a023c48b0d8d011606c80d50052025c2cd80470be20b040ad80d3008a174c2598087070616a41dd8237019208cc1db84a30b0e16242aa841507aa022424f85ad06c2133419785f300a611fa044c233076e26aa029c4330b0615042c480c901aa0d8424b84cd03ce0cac2ef84470bd5011e06980d5008a174c259808701b200a404b859b0b1e0e0c2d483bd0472105c47383d5015a128c2d6848b0b0a16242c583610992011c2f983e70cca1752023c0d901aa166c06481b7065e11cc2668495057a148c2f48155080e176a022c08701b2035401480970b36163c1c183bb046e034c06483bd0472011c2f8841711ce073420180ad0bb617a402980bb0b5a055402282bd0d2a12d425586090d26) (ReplayFast.packedGroup 6 0x9141e080c7037a117c065830f05ba0dd410384870f69032e22f86190b62197c1c681e2811f09141e983d500d20b8c16f8903130e023c0658783061a195c30c85b103fa042e196810b0ed507f61c1844f012a117c32d865f00a6030610680c10ac9032e12283d31206023c034898705be0b8c1ea80b1061a195c30c85b10706078c07e810109be032c3b941e3889e025422f865b0cbe014c10689110951020e1e0808303c607f2195c25b06560d0a186c30d0eba06143cb434384b60fcc1638407082d016e070805b061a1e5a056c24507a609141ae8343011b0234056836b061d0d0e03583c102fa021c107819f02de0edc1de834286bb0c5c13a826086870c6c18b8685047506a61e0831f04c223b44f683df07c609d4232846101f606a4204839d134a0ae44ba829706aa0c3c174432f82e2158c286840112510976070868909f50336000825d0eae01ec0668562865b0f0407e80ff07c21194231831d043e12ba195c16307e50c1e1b7849a854b02a401f425d89ca14340b8879283db051c0f641fd80d602b44a482ec82df073c0b7813b032d079e16482ba82df073c090812d032d0556092812101f603fc08989af132902c63c083c102de1e1a041c06b04b9015e126805701061a3c3d681370f6d020e04186910f6604dc3de40838ec209140fe808307a50246263850f0549020e12280910106079c0584083848a0244041853913f614941558155030e1e520fec761048a0f4c0fe868d0f6209ae0a380ba83fb07f4297852b098e153c4f58683026e1d6a0fec24b02aa0a2c0c5828505561d6a0f3c52f0a56143c29d82d9062209841f180fd0336241c3c940b184921e4c132826106220122048c0070782018c135817d033e07f413a809103ce01fc058830683fb098412f839706460cc40fe430d830e062c3a94205830e0a92041c3c3000e0014037824505b60b641a08311050e0984102829704ea0c1c0414155849609241458265050e0a141a082ab054624ac27e856101c210ec080846701f625541f940578eda09343b080570ee61dac0aa830c864f26341244155800e1a1412283270eca05540244327878614d202bc7730ed609343b08057061b0afc3d587a70f2206860a388d280af015c3b082450e9e0684342876502ab0c543ba87770ee20324255815480af1d843a781a1062a1dd43bb80570ee10c2e468843c85f712ac23142d789fa1434152c2a501c10afe0c382bd049614bc263850f01c6261445a42bd85160a1c1a082db0c6e14e420084c28093061c16c80490a7222dc29280e30802092a152c101129605c2150c5390a7e22dc13ec50f13c506862b882d9034214e2135c06304bb069c0be410989560422129c16102a509363b18225802a1b42111c3c30ae9088600e876884131efc1aa820882170f04085835511aa279c1ce82ba84170234056834d0502097411d420982a21ef41e08287051612f4125848d0a5e072c0ec850f116a1e520adc34102b5081e1b58373050d081600089fb04c227b4154827504760a5c14383bf12dd080e3b982f30ed907860f087b484030bc434882f9010507fe1e187a905e60be43d185750ea907f619b81e683d301943a741e7800e02120f2c2a505220a120f1c38f064907863d681e10f26061c0c741e183b2021a0efc3550eed074635482d6839b131c2a789ea836f1e043bf8687026d06d61aa8975124623520d9c36b047506c6297894f0491015e064815100ad06b618683b3061506860c588b70a8e23c4200893e831f032c0c6c24b0a5e14ac263854f13d2038a065c3fb07ee038c065843c81af0fec1fb80e3127e032e2a784fa80af12ac1e081d90196015c24440cb91a607640a580cb02f5020e06b80d501061a0a0b7c4ab0215056e27c828682b300743b1415582a20f041e9810906820d2c16d81550a7e072c0ea850f02ea065c0cd847708c504261e08109050d05561e088f70245054609981d082730a5c11d4137855626a208cc75905f21ee2085c35512ea042614b81f081ef0a1446a828b0682231a072c2f305ea1d72068c34105160a1a067c07b11e203360548127007d032e0d08196819304b409f8120817f08f44d640bd847a256a05dc99701fd02e61e48976815f04ec46d4053865e014a056c42f12c50296211818e8137267c0a84099828e104204bc23d04a5025619a894c811b01ac4c54089842a0e4a043c42f111901d6145828480e703f407f810d021626da038c24b05160a1c3c0405b81c2061c0c2875c80af08cc1db84a080a706dc2384049830e02e416c4047845a08dc0d54045891a122c212895c8057109c18f82ee80530acc46a4023828e03ea00fc0d301aa029400f86b70046034c06a80a5003e1ae2011c12511aa034c06a80a5003e0aac0a386b5003a1aca00fc3bb046e036406980c901aa08cc1db80d7005200ac04d80990b4e166401185cd0972056c1608045003e174c0448203093e128c2e885830b0e15fc1b081e30a82155428e8497082a0cbc21983d508fe173a00fc04501aa00a4015809b01b2034c04c85990046173416084b90b1a032411983b700a6007c4e3855900ae133200fc0290056026c04c8053008e011406a80d901a6166401185cd0582056c25c80d70b4e0eec11b80c904660edc11c83d5003e113c255849f0ba20d840f183ff0a3e151426685b70a82)))) (q (q (ReplayFast.packedGroup 6 0x19c031800102a207644698123009601f401d82970502007c4ee40a5814a0252062c3c7095626cc4eb40a5879a0294062882f014a0a1414880cd878e053406488e7081d0316072828511aa018c06287d6814b0f34159882f0566029403187d0814b0f1c15980cd06820a1c1458571062a1ab442980a510a9033617a832704ce213204ac0cd00c602540b88191025a0acc45181830f95064614a83d283070bdc143834105b614e427088b7019f00040c580ce82e3025406683c91056018c0c1817101ed060e17982f50fbd05c603182b30fba0acc17a88a302b3062c0c74095819a018c04a8139802e1b6a04ac0950272050600b86f6827300040c582f707a60a54143834105b614e427088b7019d04b64b683d2812b025409640c586a20312099c14d024104b61e48119802e1baa04ac0950231031603380c48233018c07b82f305ea1f4a04ac2b300c61f4415982f510a2062c04a40c583b2234c0a48123018a00d402740a582a2076446980a50279044610e80c481cb0bd407b40cd9006201c0a688d2816b02d43b881a10eed02d60ac876880fb02d401b807c806702d4019807d86e20a1a02dc13313f1009601c803d06f602d2003c02500b601f44e483c3000a001c0ca81b7033101f64e48001019a000403e40cd82720662060c52d117e020e4968248810304b406b811080fb04e4088405b819a009402d80cb00fa0bc4040878b0786159c00a80c08103032c1e082eb062e0c6c176834501ca020c11980d5046e02040cc4083823208ec151828480fb1dac02d80cb00fa032c1e1856701ae06540cc8209046e0794155894111aa0a141a6820b062e046203ec687036a1e1a02dc05b037a016c3c08183031e1eca02dc203048a0f4c02d8083000e04e41e1856704c223b44f6806300fa09d40c8896f046e0632041c083032a09141e98183036e06641148235046e07040e281710a5e131c0718127024204dc0a9405b81060f0c188805b0ace020c188805b048a06ac1e9405b8306016c29c82d9028106f63d982f30f5905c6125817105160aac142417184960924145826502e20a120dbc1cf03e6048a0d5c0d7078206540cc8235038207140dc818103b2075c0d482a304b60aac4e841a991aa0a141c7836d06b50636154811882ef00e446f803e82e3247c1f940cd819a00920a7c0170da103360a780cb0786159c06640e583860cdc46b40cd819a03920b7c0d501b200e209cc1f503e604e411881f503e6183a0a7c20301c905060c787b8825b06540bb89c9024607cc0cc40e581ca1dca088c06313920642072c7610306063a06bc1f303d6048a065c06b00ca0652063c3c105f502c606b818c815b085c25d4095857a092c29781cd0a55016e0008183116e1494071824b024e0a2c1438581007d009612680250786016c2ba820280b709141e9820105e20f0404a80cd03520d74056811100b6098447689ed05d20bac1df805d07220004165803a80b709141e980cd012a06a405880ad018e080417880e507820bb418d830d06ba02ec06581430246072c0b98509116e016c08080fd037e06ac195822f04be09cc1a3823b06920772072c24507a6025407280cd016202b4063830d040201a40964111845608d40888964825b000405d812d019604ec1da805d007a0dec01c40cd819a1ea417c8754825b00040a080cb825a053c11480ca8283048c0a08057053200fa0a7c127026604b42b181970336050c07f41418246015c09cc03f059e00e2085c1ed028e032407f8125041e065a072c095048a0f4c10080e506ba042c08c8287050a0d14151823a82330a4409c410b855226f2072c1ff019b005c06040cb824e04cc2b181970336255a063c79705f21d4a060c6cf05f21b62058c78505f21d4204ac0e50231014e1078052811b089c118822f0356047407e40878782021a02bc1ef0169009602b802505aa031c3b04087862e26fc175402580ae00940418685026e0822041c257036e1e0a012c05704460092038c8d513ce260a012c24d004a015a029c21101fd009612283d3004a014c038809501060eec1dc830d0782021c0cd808d05de077c3b5408d8002050407e80ff0202044c0a784df00ba065c145803b03f200f2043c083010e1dac4ce8776810f0ee41d9830d048a02c4186808705c20ce419d88d5050e0a2c26f8101124d021e18683c105d20d54183865d061a0cbc3cc408385aa09140638083040e0c3a041c3c105d20d141a681e280e301c43c14053804a09141e0806b010e05f40cf808d041e0eec0b7402585aa0f0402983b9075a0cc43b080250576020c17681df018d020e16a82e311aa031a012c05306620cdc0418761061a0ccc1dc824507a616c432a814100ba168c01286d08107014c1dd83c100d6021c0be819f041e05ba029c053012a1e0a029c053048a020c1e9807101820c941cc839708160f7407e40c783c21eca060c19b061a09141e0832507560ebc1c78397061e235417680b18f260a6406640718f0a1d443be818900e2023e0cd898880e305c4286852d0f0e1e041aa807080a7091404183d307aa023c058876100a6042a04ac2090f61014e186831d089e0f0406381bd012a117c02983b512e20aec142876a80a7091418786190b62196c32f8053071a0302058c24501060f4c1ea80b1019626220f1c35503ca1a5411d40cb861a) (q (ReplayFast.packedGroup 6 0x65608482ab0472106c4e94191856a27bc131814d00aa084c4f9409f8566027a03ec01f021200fc03e86c0831f0c6413041578ffe01ac3fc40dd81ba01ac0ab416182c21f1a0b2c06b1079058603087e880b30164034806b0fd1055e06e80650f8d04e63ff80690fc9046e0ea8124813b053404e4119902201943e2410b8f8a01843f3409d824a01540e5809c8213042c01f40b58a4a02d2083c10707960f3c427410790020f1c40240eb8ffa0f2c41f40e7907a01a43f640e38f9a019441e40c98f9a01843f640a5851a029445d408f8312063a00fc01d003d015e00e880e803f007c00d876b02a2203a00fc01f003a006c047811907a204d200fc01f00ae01ac064401f81c6006c00e801e812b019436d401f879e0f2c02b8069003e056c04a813304ce0be40c48249023614bc27388bb036e037c3f340e3811e247206ec82100c61f3a017c917005d023e02b806b0192015c0b280dd0036007404a817709f6142c0db88b50396023c4f7876281bb015c0b2801b003a04cc1e383cd0252056c04a818501c613f429680eb02310256032819103d101663f780671041015e04a805900ae04641e8891c80af015c0318059003e04641e6816101ba006c00e81390266062c17b80a309ca22ea02bc0570191037602b801b003a0652051c56109fa06f202cc05700b2018c064408b85ea0bcc08440778e6e0acc390405980b20f2c1e3813905ea006c00e813301460564073405980ae059409c82f5039a099c12485270a5214bc29585310a921344273853b0036007400b81d10626065405588bb00ee277c0d7834101160a1c275828b0996140c017802d02ae016416083db01ba041a0cac19500ce1d7c0a887e683a3074412c4195901205443b2419182a21f120bbc12911e1039e40182b30ec1015e073805707962472059c0b303de07e409140e781ce05dc00e83d11016054400d876682ef00740bb418393de0534159828882ef015c00d81358fee05443b040e7803a015c0b281cd123a0f3c1338245003e04d4179832706820a1c4f3829d040e099c122801f04ae0a34486852b0a76039c16d4165803e058600d801d0235039e1a0828713ce0a741d9837904f619d41fc83f50c9a19cc0b488e681bf051c09080e701f501d6159807480af007c02b83cd0036007408d813301be023e0a881290ad6023c3b841338ee6054440b405780ae14b400d801d026605840a888170162202a0b0c77301621d9a099c3c70266056c0b0815101d6202a0b0c0eb0ecd056e40981510edd015e27e801d00ad04d640b815100361dca02bc13300ae006c06fc763103605e40ca405782a2006c09480df00ae1dc2099c01f0036046e38f81510e5503ae146890c81af0bdc45d40cb812601b205ac2f3134101760a388b880af0404011404b85ea06fc150852f02b6277a01fc14703da048407d81650269007e00f83cd07a20f2400d82570322017201dc359091900e6090803f00ae05da00fc01f04ae006c01e813302a20074437401f803e00e40328131007e01a44dc8057024205dc098812100ca00fc03489b900ae23340b08973079601ac0008151009623541aa81dd045e035c08d80ea8073007c05a818303ae00ec14882970516032c032806b04ae209c00d803d02a2077c17c824b0a5e139c263886705f200040c588f100f6049c05481210072255402588d506aa0b8424d864883bf00743ec418383ae00ec14582570282060c17c824b0a5e06fc00d803d003a05443fb418383ae019400e82570036060c01e413384ae00f40ef813283af075c00d81df84ae00f402e82b3029a00d402841d7824205340394177919a0584098800102ed07160c381c4831f0be40c7404186b2235201dc06504ae0a1c142805d00760d3402081e6816b007405a82570036065401e41cf830a038200fc07302a2007c1a741cd802e1bca05ac257003602d401e40c9802e1ba203ec0c9078e0f3c0a3807c838b13f428689e0819b0d6446a83c106b2033201fc001052e0a1c1b8803e83870d042a5843c837f131c13e4179856627bc0a688d50906104205ac1e5016901ce00d814e804b0004098816f00ce05e40e7802500e6094a0dec2f713d506ee0c282d68357143427e89e2803f007c12b801b00ba0a5408c41998f86018c3fc410b8216051c07f81bb01f5027e04f88d482131f4c0318826803f042400f80a3079e0502084c29f0036007c0cc826703560bcc00e8249064e149c1a085310d5e04240dbc1950ee104261e782b30eea04243bb41ab879e1dcc15988508333007c00d83cb0ede0acc426401f84ae006c00f40cd92be076c204848e803f017401e801f019a00740ca4151932205420cac6ad02a220520c1c69b0fb605460a28219115d033614880b4803f247401e801f019a005c0a8870882e3131c28789e082a31bdc058c2f3030e02c2066c0170566028c37b40b585660332051c2f301ed027e4f7814d0146015203ec0fb01fe06ec08e405d807a0a1415980170de901261798048807b053c3b4403380020a1c142803b059201744b78231013e00ca01dc001016a00f401d81f900f902d60008287013e00ea00fc0b502a2007c4184151816a007c00b86ee825b076409140a59376092a00fc06b003e20cc00f806b012b005c378401f812a0f34052882b014a007c03180e50f95007e05280951076) (ReplayFast.packedGroup 6 0x5dc4074191867e211a0bbc8410d4e09aa084c1090e2500be0038001005d05d60cd8174821319fc13540d582aa04240c6824501aa07f2017c0a50aa600ba0b7c16f00c200643af416f80321d3a0b0c2ab026e23b41e281a907620eec4b3415b8fa201843f8415980321daa099c81f00c61f32098c3c511ba107c4454107835223b206fc0030556037a075c2150961037e47682e5078903361bc829c818f25a4098816e818b00643b640b38006001c05984ff078a0b9447680c385562152059c00700060f142158846811f001c35d82e505ce09841438265048d01f63b4803380261bb2003c01f000e00cc06187cb00c6207405987fb00fa20d41e3883905e6023c0e2407d803e001c059824507aa0f4c219883100fa007c00388368167007c0038831106e037c05940c3906601943e540c180ce1faa047c1af106101b600c87788067007c0038033106e1fac41880cd107500ce019801f000e01ac41982f500da20d41e583c70ff6056441c406d848a0f5404783d30866007c003806d106101f603e80b3813e2034055c0190ed1023e00f8033000e01ac41982f5011e048c4dc8127005e1cba047c1d9107500ce003801f0066207203cc5090a8e11a201fc0190f5100ce003801f006620d41e583c70ff6023c41c403380660f54003801f048a00fc1e9843300db01b4406807d106d01b600f805b80321da404f8836807f001c00f83cf10720be40c480a502661cba019c01f000e20c2012c16100c6019c3e040078166018c00387cd00c6001c01d40218eca004c3744007815600fc019806d004a00840c6800705ea0094122801900261b9c04189fb098e016c15583c71099016e06d83d30dee05dc33e805b0d91001e17a80db0ede0f1c3b9818b014a001c38f402185ea009441f83c71086062c04184e7098e01e426080210ddd00fe0608245004a036c1ea83d300da01ac049803f018a251a060c245004a036c1ea83d300da01ac049803f018a06343b8403980722102019c06d00d600cc0c680c70ed900ce019816480db024c037806d05aa00cc3518165026e0652012c0250166018c060403b8d2e00ea059c0330d46207c09b8824804b0094055c033005a00cc02c804385ea27ec155882500ce1fc2016c7ed00ce207a012c06f006609140498043020e10cc17c80ab05aa01b40d680eb13f6020c0c682ab0552135c061815707961dbc1e582f9012601bc0128731016600b20abc1e90ec102ae0ab83cb104601ac4244043812601bc12283d5036e0b5417a806d13f6020c26b815b08660f4c0d68191031a0aac15480c30ee2024c037802501661ccc016c0ab051a00b402185c683af004c37741b78066055c01981650066091406a8195904a01ac425416582ca207a09cc7f300c21f4a01dc1370fa100ce01d803300c2030634b87d1026e1f32019c0330d3a1fc409b87ec807700ec06081bf0105031e00986f0818300cc0738033026a0aac09b88d50d3a0d5c355403b82b604e40c480c10ac224fc041850f11d605cc0e582f50922066c4fd82d500de05b41e0806d018e03ac155803a818f062449f82f50876119c24883c113ca00ec1558847018e211201dc841007621520adc24502aa0f3c42181b710a105560ef87fc827300cc1228139026a06dc07341358fe201a44254133800204c44dc81cb02e61434272852d00f6075c12540958e2a004c3d9403383ca00fc0c68033032a025409983cb0abe056a099c13302aa04d40f4c0130dc904ce0c6813303d2004c37b41e9878e157a04ac1e9002602543784195807e09141ea819508660f4c0f7c0d5031a07ca0cac03f048a06540fc83cf03dd07e612283d507a6024c0c682d5018a07ca0cac3d503ca00fc019811903f2037c0ca41f9909607d603287d083cb07d40f2803f031a00cc0f6815503f20f2c10041f5848a00fc0f2843307aa0f4c06a81fe83cb00fc0fa818d04020f1c0f2420180321dba0fac03f031a07d410083cf03c9080612283d507a60b5404980c503ff06340fec0190ee107e600c876083eb00fc0c6803303db00640f4c1e90ed900fe01f8191821207b20bac1cb02e900fe1228109101e00fc42041099082006401cc0a10ed500ce08481910066024c037818d048a035401c82f90312029439280130d9900e60988039137100ce17c8189014a10cc037809302da0914047806d07a6063434f872906ba00cc4d44191821206441e7824503df03544284191821206340c881ef03ea04cc00986f7078e0654426413382660f1c3b741f5902e0f1c40941ef831a0f540f7819503e7251c3b841ef8d4204dc40a4109832204240f6c80f01be2102084c191101e1a9c084884081070bd404141e7831a079600c87728323024c00c819103c706340f0c685026e1dc20c8c76b032221020efc69f026e200a050c0a103210776263850f0409075e14582a483a323b44f683c1055227f20ddc0c1037506f61ac828682ab0bcc041818702e100be14680ab005e092a02dc15500b6050c09d8959032d009609889b9024225cc01240a193de053415a80a100a906de1e582ab026e0ef413f418d855a273c4d440d5855604dc14283b7077a035406c88cd0539020e29f852f0105030617a80c08067063401941af8a5a22fc068c24b01a20b6a01fc001021224ec01f40c5855604dc47683bd07620eec0d480c50645))) (q (ReplayFast.packedGroup 6 0x4c61e488bd13b20724484890e823301044af835903b60112089c2c5019d042e11882350325022e161827704a101362108301009901fe11781c100fd013602682ea80a706040be805303d60302026c04d0115018e026806280eb013403a40b7809a02da038c04d00e1023e026808e810b01340424107809a09aa080c04d12d103fe02681d081e701340da40f1809a04da071c04d056d037e026813c817f013405f40bd809a02f206ec04d01e5036e02689a88177013405d40d9809a153206ac04d0975034e02688e4819f013411d40c1809a065a043c04d11da0e444f682eb010e06ca026c0c101b2034c02686a1002a19f2063c42d03b20602060c685002619f205bc303060a08ea05ac373061102b61cb8322814703f40af80fe81431344271409b85ee264c45d4085837204b405688d280ff01fc0428377016d001605080048127005438b40638296018a038c207066201c2045c08b11c5023e4f388ef11a9022e12a899905d901de080825c80eb238c1288331134d01be12184fe80cf15844f5406588321032031c13f032d01760b5841a80af26044654047829a0acc090840f050a05a4166403584821822017c24111b900b61208004804b00bc023802d008600bc03a8035004a0bd406780070006035403383150a860a2c0de833f0fd100d6060881c805f00bc01a8047019e010c00388310006210400d833f0f261afc04d402f819e001c001833f00c6039417a805d005e015c00380470002006c063807680c7017402b8003000e033c46e80470002079418a80c700c60a34045854280bb000c00380cf067e017402b801b000e033c023805700de139c17a81af09fa00d400183c511d2023c18a857105160a341438065090a19c2047c1c5014604c202ec0470006001c067819900ba022e474808a80bb015c0018007019e00d446e804703ca0c540d7854309fa0fec02e81b680af010c023805b05ea001c0008057005e031c3974057819e001c001833f0086011c02d80cf05ea06bc001800710ca028c4748886806b00d402b8003000e033c01a801d067e023c0728035008e006c3c4408f812600d602188310086011c02d82f5000e00d406d802f011d00d60018007019e0cfc021804710d6221400c80350f2101be29f852f00dd024e023809280c71c9c031872c80b7207403187ca808f038c02d80dd00ea03c4227816d019e001c001880f008e20fc05a82f301bd03ee4c8809a81e3016c06e807501c60c5440787fd000e000c1e2813905e607744c740df91d2210a05ac267062a230a03ac0cf000e000c474805b01ba0c5403a81cd02820bcc16c80b50a7101d6078805b01ba0c5400e80fb089e033c003810701be016c06e831505e6007440a801b0a8601d43b141078282016a07dc8050fee0bcc16c853f1006143c0a3898902ea049206ec05b01c6037440c801b0eea264404d885281e3033c003800311d203c201ac14d056604841428051006a25fa078c05b01920502073c991028a19c44fb812103aa044c4ca40e3803a016a068c53f0a5e0bcc068405b808620c4003804301c61fec0678003106e016c4068147125e232c09284810789016e021805a81c7010c41880cf0086001c00180c911d220e206fc003067e011a06ec0cf01ab001c00188dc819f010c41d80170df5032e1f8816b082d032617982be818b006c3c740c380321eaa047c6a5011e1fea059c0130db902c600d8776812700740ef408f92d21cba041c019044101963cb877d019e1c82024c2f30091016617a82ad126223541458341118a277a023c00101e1010e05980470006001c02c833f0086024c064885480b3016403282d502c9019600180070322011e023804280b3016406a8065030a020c0478003000e016427f88a8811f000c003805909fe0354032818501be0f140b882e5084214bc130826504920be4455406f85ea034202cc04302da011e032806f0195010e023804300b1011e06a8065030a030c023808382e214bc04740478186011c0c680430189011e0b680430106011c09a40838186001c35d816d0086000c46e80b11159010e061808300860192061c0c301cd03160628810818700b4041c065010603540df806580ca037403281b70186019409980930215030e0328024816326240a3826b008e117422d80fb081a11bc1304099855a23b2032c09901c6063403281ed0231019604c80e3000e05b4032844f008e07d40b6844f008e212a032c003078a02c4032842701be1f8a058c6ab04d6212a04cc09901260b5406a80070006030c05883c50272079c20f8107055a00643bb41399086107c42340c38132024c0038003078a0654061841f021621440f4881482170b54064c00702c1030e04982d50186041a04cc099019206340b740998132042c0f481388133001c00183c5083e0262023c26b008e262204cc1b1089e042c064815b026e0aac11683b1095a02620d8c1b1108a06c40f780130df10586001816083df06343ba41b181aa001c00183c5083a06c405881e7108506c60038003078a10940f782f30362206a0f7c00700060f1420e842510ad07a617981b181aa01260c3804901220c440d841e59052018c3ea41df9012018c3e241b78fa2018c41240678fea019c41440d581aa06dc0ef41c5867e237443441b781aa09140f741a980261b9a06ac0d5032b) (q (ReplayFast.packedGroup 6 0x29c06d813f04de01d2013c157004e00c4015803501e202ec01b80570aba002c09f826f025a0984188808d02ba048c0e58049061a1edc04881730a7e14243dd82d9116e03840a0803b05ee1b3a024c0f102c203c40c2809102e614fc28488b7039e018448c803b00261c6201dc1050e3500de018803501e2009c01b875b01e200ac3db81bb0f3900de0188035004e00ec0788013022606ec3854035804e1dac01a81850026012201ac0130dbd00c60138031106200d43aa818500ee1e9a01ac04b006a03cc01b80b30aba20e4009870d0dfa035c0d5404b830a02ca01ac013047a22cc3654031804e20c441580f30062012c029403181661d52013c0270062003c11e8035016e15742b38055005a01440cd807d0e8d009e0138031001e00d405b855d00aa00b4028819b012a01f605b818700fa097400981050f5d014607e80a300a2047203ec187009301dc38940358062003c0168830806300c403e823f0ace1c7c00986c88063033c01a8031009203c43b8801301e21bd2024c1d70f5a1b5c02487b3018e034c3d74035905600cc3d187a101921ea401a86d50f4a034e134810501a5033e01580f31061032e1dc847504f2032a02fc2ad0016017a02bc0cf00ad01a60c6813a803f01a41ab801e82170a1c46a89e7136a0aea02dc329021500de01b805a81cf0a1446a83530151015e1e4823f01ce2374063805680c3004c089405580c20152089c02b0de103fe00a86fa80cf03fc09a402b8056019c0c688468057019c0a8802b022503fe0c6806681d7023c4ce402b81e200aa033c1f301e2019c075878b01e20562075c10703e5019e0f9801301e21bba015c355085608fc4808067000e03fc08680eb087e00aa089c0ab101d00ae078802a80ff0bf4089404f800e013a028c1c700fd00c648d86ea800b08fc00282b50bee0534207805102420b440188166814322ec05088b0815702ac09a4169803a1c1a09ac0150ddd046e031811b018104a61e4824e81a704a414688f4811f10ac1aa8001000e25d446a808f05260ba406988e2806f06f409a80370cdd016e1ac81db12be19bc02d8119043e122a067c13f048218240674075800e01d20a2c0190ec904fe0b480a9027d023e147837306aa023a09ec39903e102ae00e81450155033e1dc83b301e204f4067890e815702ac0bc883682d7001c06a40d789ca035a0b4c2a906a223520a2c18d010303d409d402b821a2674215835500560c6c040410f803206343b64081828a0dd4246810f090d017600c877a80af04c44878915058e0e5c08382b88047015c0118989028e098402e8081081901de01180771311031e11f8608810b031c0428003067d021621681d9010a05fa0aac0c7000e0cfa01cc23d007214f2066c28713ce0332047c42b053a0a6c18082fd011e07c2088c6ff00361b4a038c0190ecd007e21382ed00e20442005c01f001600b2004c009005903ae24680eb090d05160f880eb124904f613883c90195033e0538335019e0e5c190891508f1044e05482ff027a044c128410f81e20512077c4d51161017e077805f021e08ac4a140a9852602a209fc285027e0a1a0a2c31f01d5050e17b81890c6d01761f4805c816b238c05a82508207007439740e3803a1d02033c00700cd021e00c801d0e4502064c0821b11d901ae03480f280cf0c7c043405b83f60572029c70d00261e8a01cc1a70146001c1e08053139205f200fc0e3000f00e400383d1003e05543fd4039810200e400f805b010200e400f8143103a05140c58081003e01ac41982f702d620340818067098222fc27d883b0a9e07640b4416b803e02040838836828b02040b641438102001c1e4801f1069020604081070002000c002813b849a00640d440818102005437a408181022052096c26f031d020600383cd07820f4404080bb0276050c0a2812d10a9051601c8824825b04b40ec817b033e069c46c80c1093215ca01cc14b007205bc0a2810302d6061c00f801901c213ec28588b503961da44f788368073051400c81e3007105be0b780070792204a0b7c00707920054379416d800e0f3400f883882d7001c1e6801f10722144078884282d30f040e182da828b052c0a241658eb6058600986e28297041c4a381510ee101de0cd8076828b05140a58877031a1e320a5c01f10e5051600f880d01e2203a003c14b028a001c0adc0130dd5052e003814b031a20b20a5c007003e20aa0a2c0070ecd032e06583ec828304140704139825e04e2099c2f700f104362158132816f0f2405b406789fa019a02ac23d1181013e0008055009e04340a0810e821b04344a84141859e0942075c39901d504fe1c8834b0546033a05fc30b02e502f606c828f052602fc05e88d4827b0d541414075800201d41304111884e0bba085c12309160de42b9408b84e2022a077c04f02220142026c3cd009903b607780ed001a042a054c28f019d029e151826c80f701ec05489d5014d043616282d3009d022e1e4826104be022c1e48074815b0984056825e81f304340d180f881ab10b406a413982560cf40604075872e01d203cc18900f224f2021c0430ad103560ec817f01aa060205bc90f122a09c41cb80b681ab06e40928123135e035209bc9db023102de007825111c60b0c05b413586b226c202bc14700ae2622043c3c1010e0bba099c35505d9) (ReplayFast.packedGroup 6 0xa58001000a04ec04f8003031a005c43940058002004c0048003000205dc3c58005000d002600188770002054400987b0800f005c4384003802a00060048001001603fc43c40018002000c004887b01e2027c00340018012008c05786f51336051c0008125075e0abc08f8026800300044cd8147024a047c006833d027203e4256400380061bd401a8023001e027c382818d1225003e38b80098012002e08386f480130024026870500160022006c0650821002e04f80f1009a0442004c0090212000c4074009801202ac0118876801302ac380800181f60002003c0c510e9000e0338135003a000c00a80830e1e00a415989ef029a02242084003926a000c20e83cf1201000e004800f000e0034001800b0f9203c43f082f3003203dc156875a801f001c00680f10006002c05e809902c9003600580030f99002600580070056000c0254007803a002c3e58003800604d400481008007000c09a81e70019000e0068007001604d407883cb000600e401e801101ea06340178127001e007c0a2818905ee00c400d401f828a0624120807101a2143c3a6893d11ba1d2a003c021003e003c0068135000e0bdc0788031031a00940c481270246072c1fc80be804b062417b801b814201c4012805c800f04d4006800f003e00840c4818d001600ac0d682f701e203d400d80070242048c0e58211017e054c1fa83f902c6193a003c00701d200b200dc135001a003c00d802080630a2c143834107ee050a010c01f001e0034001813500420512017c121024608440a9815f01d90086078805910fd007e0068135017a0264040401b81e21d34017874902661d2a008c3cb00560144098400f826a0034015810e801b000c09a800f001a0f2c00e801100860bdc00f802100360624018803302f2011a019c06d003202943cd40318062010200dc87d0032006c072402185ee22240c480210065007e12087350e72062406887450a1e237449e874280230074388813501ba03641498573024e0a2c00e800d001e0bdc08180370312028400880550fd5004617b813501ba049c06c828b006e062405088630796000c01c82d5026a004401e801f010500de0018706803f037409780d9006e00ec0548117012e09e41f9400d803e00340078135003a00fc021c89301ca006445182b30f5100fe09a80d901ba0a2c09388a3007e217c458801909a61ea4278802905660d0404e403f830600fa00fc00f001a04d40278189003a007c0218045008f0bdc42e80a51121011609a800f001a013c00e801f00860084020c1db00820d644af80cd0216052402240438062062417b8043014a026c00c834100521e6a021c019008e1de2019c863014a2252018c057004322541468024803f062417b813501b2037414581270142007c42e8135003e037406c82930ae60154453401f85ee062406c828b01ba049c05083d10482007c431885b0266010a00fc057030600c200dc88505661e42006c0e3001e04d400680e500360acc043401b803a1cfa006c00f026a00344a2801b003a1cf4099874280370f4412088dd003a1d12008c3cb04820f1400d8430801f0044007889a8023004409a800300920be40298135003e007400c88a7013e1eaa00dc0dd025e0364019801b022e11dc05c80a8803f0f2c0374011803e225c09a800300220be400e873d1106062405288a100d6216a008c135003a223c00880211141007e09a800300920be400f8053803a1cec44c88810312029444f805710b1007e17c81350006014c00e873f110a062403c88a5003e029442e4053826a027c04140498092014c3814057837a01041ac81db12be102402d405380a624e202ac359026d014e09a80dd01b20a4c2b9812b025e049c14583d10482000c00e873b1102227c46e811b113a08a40ce811911d62164077850c804b062401282f904962324297834109ce143c03d400f8056003a010c3d10041014600880cb04e202d2004c0070011013e0018168801b0034001c0ff02d610b41e280030109013607a80691269012e00a86e0809300740158932808723744304021811e0134215808f0042043201ec91f12420a12019c063006500ee06f8033824a00cc090400d803a1cd2005c935001a010c4a980ab001500e6095811501d900de1d682b101cd00d60788082806302c4061400b8032024c112800b1269003e00e87108017003c156802d001600c4027839b013100c611e800f11f200c2019c12b03a60302018c0a700bd008e0a8800080370eb415780e68003006c000802b0079006e00d8001002600ac3764001804600043b5402383ae0006000876d0036008c07880011065008e4258001800201cc078876901e200ca000c8550046000401280d4804701cc0188769006200ec011800103421e7a011c035000200e401b8022807700c43b8403784e202b40458271054e03c41d989bf0c2204a2018c10710aa00040d08030806b0684000403182b615740008039047a10b40ec833f02aa236400381a5093a07dc1ca402791ce274a010c2ff06aa03ac09e807e800300840a780008043006c000c0010ed200cc000c001004207843da40218042000442340218002004c078871c800300840138001020e00cc3d3400180620004021876700620004021815a806300c43b581d70063)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15606 : (runProg 6 (evenMask 217) (s15606,get4 s15606 0) p15606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u54 (R u53 (R u49 Z2682 49) 53) 54)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s15606 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7314 u11 11) u75 75),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1575 32),(R u54 Z2754 54),Z5178⟩,⟨⟨Z507,Z7698,Z507,Z507⟩,Z1899,Z3144,(R (R Z6026 u61 61) u68 68)⟩,⟨Z989,Z2170,Z3510,(R (R Z6810 u37 37) u68 68)⟩,⟨(R Z1306 u81 81),(R u48 Z2404 48),Z3881,(R Z7087 u37 37)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R Z7346 u11 11) u75 75),(R u3 Z149 3),(R u3 Z149 3)⟩,(R u32 Z1628 32),(R u113 Z2927 113),Z5258⟩,⟨⟨Z656,(R Z7786 u61 61),Z656,Z656⟩,(R Z2002 u55 55),(R Z3210 u118 118),(R (R Z6242 u11 11) u75 75)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2232,Z3619,Z6890⟩,⟨Z1390,(R u48 Z2458 48),Z4779,(R Z7137 u37 37)⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z7373 u11 11) u37 37) u55 55) u75 75),Z300,Z300⟩,(R u113 (R u65 Z1704 65) 113),Z2979,Z5304⟩,⟨(R Z749 u11 11),(R u48 Z2050 48),(R u112 (R u96 Z3310 96) 112),Z6590⟩,⟨Z1181,Z2295,Z3708,Z7006⟩,⟨(R u96 Z1450 96),(R u113 Z2508 113),Z5063,(R (R Z7173 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7459,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1815 u67 67) u115 115),(R Z3046 u115 115),Z5658⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2116,Z3412,(R Z6757 u68 68)⟩,⟨(R u96 Z1235 96),(R u48 Z2351 48),Z3848,(R (R Z7054 u11 11) u75 75)⟩,⟨(R u32 Z1522 32),Z2669,Z5122,(R Z7287 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7321 u11 11) u75 75),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1580 32),Z2833,Z5186⟩,⟨⟨(R Z588 u11 11),(R Z7704 u61 61),(R Z588 u11 11),(R Z588 u11 11)⟩,(R (R Z1923 u69 69) u117 117),(R Z3153 u117 117),Z6120⟩,⟨Z1015,Z2185,Z3553,(R (R Z6835 u55 55) u68 68)⟩,⟨Z1317,(R u48 Z2409 48),Z3885,Z7096⟩⟩,⟨⟨⟨Z261,(R (R Z7351 u11 11) u75 75),Z261,Z261⟩,(R u96 Z1644 96),(R u113 Z2934 113),Z5262⟩,⟨⟨Z671,(R (R (R Z7814 u37 37) u55 55) u61 61),Z671,Z671⟩,Z2014,(R Z3236 u55 55),(R (R (R Z6264 u11 11) u37 37) u75 75)⟩,⟨(R u54 Z1114 54),(R u48 Z2254 48),Z3635,(R (R Z6918 u11 11) u75 75)⟩,⟨Z1404,(R u48 Z2471 48),Z4910,Z7142⟩⟩,⟨⟨⟨Z310,(R (R Z7377 u11 11) u75 75),Z310,Z310⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2989,Z5436⟩,⟨Z777,(R u112 Z2065 112),Z3333,(R (R (R Z6715 u11 11) u68 68) u75 75)⟩,⟨(R u85 Z1188 85),Z2328,Z3760,(R Z7023 u55 55)⟩,⟨(R u96 Z1457 96),(R u113 Z2551 113),Z5067,(R (R Z7178 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7520,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1834,Z3054,Z5733⟩,⟨Z928,Z2130,Z3434,(R (R (R Z6768 u11 11) u68 68) u75 75)⟩,⟨(R u96 Z1242 96),(R u48 Z2364 48),Z3860,(R (R Z7059 u11 11) u75 75)⟩,⟨(R u32 Z1535 32),Z2673,Z5140,(R (R Z7296 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7325 u11 11) u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1600 96),(R (R Z2839 u115 115) u117 117),Z5217⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R Z7737 u55 55),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,Z1954,Z3158,Z6158⟩,⟨Z1022,Z2189,Z3566,(R Z6853 u68 68)⟩,⟨Z1355,(R u112 Z2429 112),Z4172,Z7119⟩⟩,⟨⟨⟨Z285,(R (R (R Z7362 u11 11) u37 37) u75 75),Z285,Z285⟩,(R u96 Z1649 96),Z2942,Z5266⟩,⟨Z715,Z2018,Z3262,(R (R (R Z6290 u11 11) u61 61) u75 75)⟩,⟨(R u85 Z1127 85),(R u112 Z2269 112),Z3644,(R (R Z6926 u11 11) u75 75)⟩,⟨(R u32 Z1426 32),(R u112 Z2476 112),Z4984,(R (R Z7148 u37 37) u55 55)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z7392 u11 11) u55 55) u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1761,Z3026,Z5537⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2073 112),Z3375,(R (R (R Z6732 u11 11) u68 68) u75 75)⟩,⟨Z1193,Z2335,Z3794,Z7039⟩,⟨(R u85 Z1501 85),(R u113 Z2558 113),Z5071,(R (R (R Z7184 u11 11) u55 55) u75 75)⟩⟩,⟨⟨⟨Z471,(R Z7597 u37 37),Z471,Z471⟩,Z1847,Z3077,Z5746⟩,⟨(R Z933 u81 81),Z2136,Z3446,(R (R (R Z6772 u11 11) u68 68) u75 75)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2378 112),Z3866,(R (R (R Z7064 u11 11) u55 55) u75 75)⟩,⟨(R u96 Z1549 96),(R Z2678 u115 115),Z5144,(R (R (R Z7303 u11 11) u55 55) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z7330 u11 11) u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u96 Z1604 96),Z2891,Z5240⟩,⟨⟨Z628,(R Z7778 u55 55),Z628,Z628⟩,(R Z1971 u118 118),Z3194,Z6190⟩,⟨Z1037,Z2223,Z3615,(R Z6871 u68 68)⟩,⟨Z1359,(R u112 Z2433 112),Z4751,(R Z7127 u61 61)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7367 u11 11) u75 75),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1655 96),Z2965,Z5287⟩,⟨Z724,Z2027,(R u48 (R u32 Z3284 32) 48),(R Z6334 u55 55)⟩,⟨(R Z1173 u55 55),(R u112 Z2279 112),Z3697,Z6992⟩,⟨(R u96 Z1440 96),(R u112 Z2481 112),Z5059,Z7155⟩⟩,⟨⟨⟨Z378,Z7454,Z378,Z378⟩,(R (R Z1786 u33 33) u51 51),Z3037,Z5634⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3394,(R Z6745 u68 68)⟩,⟨(R u32 Z1218 32),Z2341,Z3831,Z7046⟩,⟨(R u85 Z1510 85),Z2646,Z5097,Z7216⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7611 u37 37) u61 61),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1858,Z3099,Z5887⟩,⟨(R (R Z984 u81 81) u115 115),Z2156,Z3488,(R (R (R Z6777 u11 11) u68 68) u75 75)⟩,⟨Z1292,(R u112 Z2388 112),Z3877,Z7073⟩,⟨(R u96 Z1559 96),(R u54 (R u53 Z2743 53) 54),Z5152,(R (R Z7309 u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7316 u11 11) u55 55) u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1576 32),Z2821,Z5183⟩,⟨⟨Z508,Z7699,Z508,Z508⟩,(R Z1919 u69 69),Z3147,Z6102⟩,⟨Z993,Z2177,Z3512,(R Z6811 u68 68)⟩,⟨Z1307,(R u48 Z2405 48),Z3882,(R Z7091 u55 55)⟩⟩,⟨⟨⟨Z158,(R (R Z7347 u11 11) u75 75),Z158,Z158⟩,(R u32 Z1629 32),(R u113 Z2928 113),Z5259⟩,⟨⟨Z660,(R Z7791 u55 55),Z660,Z660⟩,Z2004,(R (R Z3233 u55 55) u61 61),(R (R Z6250 u11 11) u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z2238 u75 75),Z3620,Z6892⟩,⟨Z1395,(R u48 Z2461 48),Z4831,Z7138⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R Z7374 u11 11) u37 37) u75 75),(R u3 Z305 3),(R u3 Z305 3)⟩,(R u113 (R u65 Z1705 65) 113),Z2984,Z5305⟩,⟨(R Z772 u75 75),(R u112 Z2058 112),Z3318,(R Z6598 u61 61)⟩,⟨(R u85 Z1185 85),Z2308,Z3756,Z7007⟩,⟨(R u96 Z1451 96),(R u113 Z2509 113),Z5064,(R (R Z7174 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z7460 u61 61),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1817 u67 67) u115 115),(R Z3047 u115 115),Z5712⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2122,Z3415,(R (R Z6760 u55 55) u68 68)⟩,⟨(R u96 Z1236 96),(R u48 Z2352 48),Z3854,(R (R Z7055 u11 11) u75 75)⟩,⟨(R u32 Z1523 32),Z2670,Z5127,(R Z7288 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7322 u11 11) u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1581 32),(R (R Z2834 u115 115) u117 117),Z5197⟩,⟨⟨(R Z590 u11 11),Z7730,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1924,(R Z3155 u117 117),Z6136⟩,⟨Z1016,Z2186,Z3559,(R (R Z6844 u55 55) u68 68)⟩,⟨Z1327,(R u48 Z2410 48),Z3886,(R Z7099 u37 37)⟩⟩,⟨⟨⟨Z262,(R (R Z7353 u11 11) u75 75),Z262,Z262⟩,(R u96 Z1645 96),(R u113 Z2936 113),Z5263⟩,⟨⟨Z676,(R (R Z7816 u37 37) u61 61),Z676,Z676⟩,Z2015,Z3248,(R (R Z6266 u11 11) u75 75)⟩,⟨(R u85 Z1122 85),(R u48 Z2255 48),Z3637,(R (R Z6919 u11 11) u75 75)⟩,⟨(R Z1409 u75 75),(R u112 Z2472 112),Z4916,(R Z7144 u61 61)⟩⟩,⟨⟨⟨Z336,(R (R (R Z7379 u11 11) u55 55) u75 75),Z336,Z336⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2990,Z5459⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2067 112),Z3335,(R Z6722 u68 68)⟩,⟨(R u85 Z1189 85),Z2329,Z3762,(R Z7032 u55 55)⟩,⟨Z1466,(R u113 Z2552 113),Z5068,(R (R Z7179 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z7579,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1844,Z3055,Z5743⟩,⟨(R Z930 u81 81),Z2133,Z3436,(R (R (R Z6769 u11 11) u68 68) u75 75)⟩,⟨(R u96 Z1245 96),(R u112 Z2375 112),Z3861,(R (R (R Z7060 u11 11) u37 37) u75 75)⟩,⟨(R u96 Z1546 96),Z2674,Z5141,(R (R Z7298 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z7326 u11 11) u75 75),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,(R u96 Z1601 96),Z2840,Z5224⟩,⟨⟨Z618,Z7738,Z618,Z618⟩,Z1955,(R u54 Z3175 54),Z6162⟩,⟨Z1024,Z2191,Z3589,(R (R (R Z6859 u37 37) u55 55) u68 68)⟩,⟨Z1356,(R u112 Z2430 112),Z4212,(R Z7120 u37 37)⟩⟩,⟨⟨⟨Z288,(R (R Z7363 u11 11) u75 75),Z288,Z288⟩,(R u96 Z1650 96),Z2946,Z5267⟩,⟨Z718,Z2019,(R u48 (R u32 Z3274 32) 48),Z6298⟩,⟨(R u85 Z1129 85),(R u112 Z2273 112),Z3654,(R (R (R Z6928 u11 11) u55 55) u75 75)⟩,⟨(R u32 Z1430 32),(R u112 Z2477 112),Z5007,(R Z7149 u37 37)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z7393 u11 11) u55 55) u75 75),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1762,Z3031,Z5603⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2074 112),Z3376,(R Z6735 u68 68)⟩,⟨Z1199,Z2336,Z3823,Z7042⟩,⟨(R u85 Z1506 85),(R Z2574 u118 118),Z5072,(R (R Z7185 u11 11) u75 75)⟩⟩,⟨⟨⟨Z472,(R Z7601 u55 55),Z472,Z472⟩,Z1850,Z3078,Z5770⟩,⟨(R Z934 u81 81),Z2144,Z3452,(R (R (R Z6773 u11 11) u68 68) u75 75)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2385 112),Z3868,(R (R Z7065 u11 11) u75 75)⟩,⟨(R u96 Z1556 96),(R Z2679 u115 115),Z5145,(R (R Z7304 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R Z7331 u11 11) u61 61) u75 75),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1605 96),(R Z2892 u118 118),Z5242⟩,⟨⟨Z634,Z7779,Z634,Z634⟩,(R Z1974 u118 118),(R Z3205 u118 118),(R Z6218 u55 55)⟩,⟨(R Z1040 u68 68),Z2226,Z3616,(R (R Z6878 u55 55) u68 68)⟩,⟨Z1360,(R u112 Z2434 112),Z4757,Z7128⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R Z7369 u11 11) u61 61) u75 75),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1658 96),(R (R Z2970 u50 50) u57 57),Z5293⟩,⟨Z738,Z2028,(R u112 (R u96 Z3300 96) 112),Z6416⟩,⟨(R u85 Z1175 85),(R u112 Z2280 112),Z3703,Z7002⟩,⟨(R u96 Z1444 96),(R u112 Z2483 112),Z5060,(R Z7159 u55 55)⟩⟩,⟨⟨⟨Z379,Z7455,Z379,Z379⟩,Z1796,Z3038,Z5635⟩,⟨Z883,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3395,(R (R (R Z6748 u11 11) u68 68) u75 75)⟩,⟨(R u32 Z1221 32),Z2344,Z3832,(R Z7049 u55 55)⟩,⟨(R u85 Z1512 85),(R (R Z2651 u50 50) u51 51),Z5104,(R Z7223 u55 55)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7629 u55 55) u61 61),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1865,Z3101,(R Z5951 u61 61)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2159,Z3493,(R (R (R (R Z6778 u11 11) u61 61) u68 68) u75 75)⟩,⟨(R Z1302 u81 81),(R u112 Z2389 112),Z3878,(R Z7078 u55 55)⟩,⟨(R u96 Z1560 96),(R u54 (R u53 Z2744 53) 54),Z5160,(R (R Z7311 u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R Z7317 u11 11) u75 75),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,(R u32 Z1578 32),Z2822,Z5184⟩,⟨⟨Z509,(R Z7701 u55 55),Z509,Z509⟩,(R (R Z1920 u69 69) u117 117),Z3150,(R (R Z6106 u11 11) u75 75)⟩,⟨Z1005,Z2180,Z3514,(R (R Z6814 u55 55) u68 68)⟩,⟨Z1315,(R u48 Z2407 48),Z3883,Z7092⟩⟩,⟨⟨⟨Z159,(R (R (R Z7349 u11 11) u55 55) u75 75),Z159,Z159⟩,(R u32 Z1642 32),(R u113 Z2930 113),Z5260⟩,⟨⟨(R Z668 u69 69),(R Z7792 u55 55),(R Z668 u69 69),(R Z668 u69 69)⟩,Z2006,(R Z3234 u61 61),(R (R Z6258 u11 11) u75 75)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2240 u75 75),Z3632,(R Z6897 u55 55)⟩,⟨Z1397,(R u48 Z2466 48),Z4854,Z7139⟩⟩,⟨⟨⟨Z308,(R (R (R Z7375 u11 11) u37 37) u75 75),Z308,Z308⟩,Z1712,Z2985,Z5306⟩,⟨(R Z773 u75 75),(R u112 Z2061 112),Z3326,(R Z6670 u61 61)⟩,⟨(R u85 Z1186 85),Z2326,Z3758,(R Z7008 u61 61)⟩,⟨(R u96 Z1452 96),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z5065,(R (R Z7175 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z7513,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1818,(R Z3049 u115 115),Z5720⟩,⟨Z920,Z2125,Z3418,(R (R (R Z6765 u11 11) u68 68) u75 75)⟩,⟨(R u96 Z1238 96),(R u48 Z2360 48),Z3858,(R (R Z7057 u11 11) u75 75)⟩,⟨(R u32 Z1531 32),Z2671,Z5133,(R (R Z7293 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z7323 u11 11) u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1582 32),(R (R Z2835 u115 115) u117 117),Z5203⟩,⟨⟨Z591,Z7734,Z591,Z591⟩,(R u54 Z1943 54),(R Z3156 u117 117),(R Z6138 u37 37)⟩,⟨Z1017,Z2187,Z3560,(R Z6849 u68 68)⟩,⟨Z1333,(R u48 Z2411 48),Z4124,(R Z7103 u55 55)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R (R Z7354 u11 11) u37 37) u75 75),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u96 Z1646 96),(R u113 Z2937 113),Z5264⟩,⟨⟨Z678,(R (R Z7829 u55 55) u61 61),Z678,Z678⟩,Z2016,Z3260,(R (R (R Z6278 u11 11) u55 55) u75 75)⟩,⟨(R u85 Z1124 85),(R u48 Z2260 48),Z3639,(R (R Z6921 u11 11) u75 75)⟩,⟨(R u32 Z1419 32),(R u112 Z2473 112),Z4926,(R Z7145 u37 37)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7384 u11 11) u55 55) u75 75),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1749,Z2991,Z5466⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2070 112),Z3337,(R (R Z6727 u55 55) u68 68)⟩,⟨(R u85 Z1190 85),Z2332,Z3763,(R (R Z7033 u55 55) u61 61)⟩,⟨(R (R Z1488 u21 21) u61 61),(R u113 Z2556 113),Z5069,(R (R (R Z7180 u11 11) u37 37) u75 75)⟩⟩,⟨⟨⟨(R Z455 u75 75),(R Z7584 u55 55),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1845,Z3056,Z5744⟩,⟨(R Z931 u81 81),Z2134,Z3437,(R (R (R Z6770 u11 11) u68 68) u75 75)⟩,⟨Z1254,(R u112 Z2376 112),Z3863,(R (R Z7061 u11 11) u75 75)⟩,⟨(R u96 Z1547 96),(R Z2675 u115 115),Z5142,(R (R (R Z7299 u11 11) u37 37) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R Z7328 u11 11) u55 55) u75 75),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u96 Z1602 96),(R Z2865 u55 55),Z5230⟩,⟨⟨Z621,(R Z7740 u61 61),Z621,Z621⟩,Z1957,(R u54 Z3176 54),(R Z6166 u61 61)⟩,⟨Z1028,Z2203,Z3613,(R (R Z6860 u37 37) u68 68)⟩,⟨Z1357,(R u112 Z2431 112),Z4236,(R Z7124 u55 55)⟩⟩,⟨⟨⟨Z289,(R (R Z7364 u11 11) u75 75),Z289,Z289⟩,(R u96 Z1652 96),Z2958,Z5272⟩,⟨Z720,Z2022,(R u48 (R u32 Z3280 32) 48),Z6314⟩,⟨(R Z1147 u118 118),(R u112 Z2274 112),Z3680,Z6983⟩,⟨(R u32 Z1431 32),(R u112 Z2478 112),Z5057,(R (R Z7151 u37 37) u61 61)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (R Z7394 u11 11) u55 55) u61 61) u75 75),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1763,Z3032,Z5610⟩,⟨(R u112 (R u96 Z819 96) 112),Z2083,Z3378,(R Z6739 u68 68)⟩,⟨(R u32 Z1209 32),Z2338,Z3829,Z7044⟩,⟨(R u85 Z1507 85),Z2628,Z5077,(R (R Z7186 u11 11) u75 75)⟩⟩,⟨⟨⟨Z475,(R Z7604 u61 61),Z475,Z475⟩,Z1852,Z3086,Z5772⟩,⟨Z936,Z2145,Z3460,(R (R (R (R Z6775 u11 11) u55 55) u68 68) u75 75)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2386 112),Z3874,(R (R Z7066 u11 11) u75 75)⟩,⟨(R u96 Z1557 96),(R u54 (R u53 Z2736 53) 54),Z5146,(R (R Z7305 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z7344 u11 11) u75 75),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u96 Z1606 96),(R u113 Z2921 113),Z5247⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7780,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z1976 u118 118),(R Z3206 u118 118),(R (R Z6234 u11 11) u75 75)⟩,⟨(R Z1041 u68 68),Z2227,Z3617,(R (R (R Z6880 u55 55) u61 61) u68 68)⟩,⟨Z1375,(R u112 Z2435 112),Z4763,(R Z7133 u55 55)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z7370 u11 11) u37 37) u75 75),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2971 u50 50) u57 57),Z5298⟩,⟨Z739,(R u48 Z2039 48),(R u112 (R u96 Z3306 96) 112),(R Z6446 u61 61)⟩,⟨(R u85 Z1177 85),(R u112 Z2285 112),Z3704,Z7003⟩,⟨(R u96 Z1445 96),(R u112 Z2485 112),Z5061,(R Z7167 u55 55)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z7457 u55 55),(R Z404 u68 68),(R Z404 u68 68)⟩,(R Z1812 u115 115),Z3041,Z5636⟩,⟨Z894,Z2110,Z3397,(R Z6755 u68 68)⟩,⟨(R u96 Z1229 96),(R u48 Z2349 48),Z3842,Z7050⟩,⟨Z1515,Z2667,Z5110,(R Z7261 u55 55)⟩⟩,⟨⟨⟨Z491,Z7688,Z491,Z491⟩,(R Z1869 u68 68),Z3103,(R (R (R Z5966 u11 11) u68 68) u75 75)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2164,Z3495,(R Z6784 u68 68)⟩,⟨(R Z1304 u81 81),(R u48 Z2402 48),Z3879,Z7084⟩,⟨(R u32 Z1573 32),(R u54 Z2748 54),Z5167,(R (R (R Z7312 u11 11) u37 37) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),(R (R (R Z7319 u11 11) u61 61) u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1579 32),Z2823,Z5185⟩,⟨⟨Z511,Z7702,Z511,Z511⟩,(R (R Z1922 u69 69) u117 117),(R Z3152 u117 117),Z6114⟩,⟨Z1010,Z2183,Z3536,(R Z6830 u68 68)⟩,⟨Z1316,(R u48 Z2408 48),Z3884,(R Z7094 u61 61)⟩⟩,⟨⟨⟨Z247,(R (R Z7350 u11 11) u75 75),Z247,Z247⟩,(R u96 Z1643 96),(R u113 Z2933 113),Z5261⟩,⟨⟨(R Z669 u69 69),(R (R Z7793 u55 55) u61 61),(R Z669 u69 69),(R Z669 u69 69)⟩,Z2009,(R (R Z3235 u55 55) u61 61),(R (R (R Z6262 u11 11) u37 37) u75 75)⟩,⟨Z1095,(R u48 Z2249 48),Z3633,(R (R Z6901 u11 11) u75 75)⟩,⟨Z1401,(R u48 Z2467 48),Z4904,(R Z7141 u55 55)⟩⟩,⟨⟨⟨Z309,(R (R (R (R Z7376 u11 11) u37 37) u61 61) u75 75),Z309,Z309⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2988,Z5368⟩,⟨(R Z775 u75 75),(R u112 Z2064 112),Z3328,(R (R Z6698 u55 55) u61 61)⟩,⟨(R u85 Z1187 85),Z2327,Z3759,(R Z7013 u37 37)⟩,⟨(R u96 Z1456 96),(R u113 Z2550 113),Z5066,(R (R Z7177 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z7518 u55 55),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1821,Z3052,Z5727⟩,⟨Z922,Z2128,Z3420,(R (R (R Z6766 u11 11) u68 68) u75 75)⟩,⟨(R u96 Z1241 96),(R u48 Z2361 48),Z3859,(R (R Z7058 u11 11) u75 75)⟩,⟨(R u32 Z1532 32),Z2672,Z5138,(R (R Z7294 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R (R Z7324 u11 11) u37 37) u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1599 96),(R (R Z2836 u115 115) u117 117),Z5211⟩,⟨⟨(R Z614 u75 75),Z7735,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1951,(R Z3157 u117 117),Z6142⟩,⟨Z1019,Z2188,Z3561,(R (R Z6852 u55 55) u68 68)⟩,⟨Z1337,(R u112 Z2428 112),Z4148,(R Z7106 u61 61)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z7358 u11 11) u55 55) u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1648 96),(R u113 Z2939 113),Z5265⟩,⟨Z697,Z2017,Z3261,(R (R (R Z6280 u11 11) u55 55) u75 75)⟩,⟨(R u85 Z1126 85),(R u48 Z2261 48),Z3641,(R (R Z6923 u11 11) u75 75)⟩,⟨(R u32 Z1425 32),(R u112 Z2474 112),Z4932,(R Z7146 u37 37)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7385 u11 11) u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1759,Z2999,Z5490⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2071 112),Z3339,(R Z6731 u68 68)⟩,⟨Z1192,Z2333,Z3764,(R (R Z7037 u11 11) u75 75)⟩,⟨(R u85 Z1497 85),(R u113 Z2557 113),Z5070,(R (R Z7181 u11 11) u75 75)⟩⟩,⟨⟨⟨Z459,(R Z7593 u55 55),Z459,Z459⟩,Z1846,Z3075,Z5745⟩,⟨(R Z932 u81 81),Z2135,Z3439,(R (R (R (R Z6771 u11 11) u37 37) u68 68) u75 75)⟩,⟨Z1255,(R u112 Z2377 112),Z3864,(R (R Z7062 u11 11) u75 75)⟩,⟨(R u96 Z1548 96),(R Z2677 u115 115),Z5143,(R (R Z7300 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R Z7329 u11 11) u75 75),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R u96 Z1603 96),(R Z2890 u118 118),Z5236⟩,⟨⟨Z622,Z7776,Z622,Z622⟩,Z1959,(R Z3181 u61 61),(R (R Z6170 u11 11) u75 75)⟩,⟨Z1030,Z2217,Z3614,(R (R (R Z6862 u37 37) u61 61) u68 68)⟩,⟨Z1358,(R u112 Z2432 112),Z4536,Z7125⟩⟩,⟨⟨⟨Z293,(R (R (R Z7366 u11 11) u55 55) u75 75),Z293,Z293⟩,(R u96 Z1653 96),Z2959,Z5280⟩,⟨Z721,Z2025,(R u48 (R u32 Z3283 32) 48),(R Z6318 u37 37)⟩,⟨(R (R Z1172 u21 21) u55 55),(R u112 Z2275 112),Z3688,(R Z6988 u55 55)⟩,⟨(R u32 Z1432 32),(R u112 Z2480 112),Z5058,(R Z7154 u55 55)⟩⟩,⟨⟨⟨Z377,(R (R (R Z7396 u11 11) u61 61) u75 75),Z377,Z377⟩,Z1765,Z3035,Z5633⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z2105 u9 9) u33 33),Z3380,(R (R Z6740 u37 37) u68 68)⟩,⟨(R u32 Z1215 32),Z2339,Z3830,(R Z7045 u37 37)⟩,⟨(R u85 Z1509 85),Z2645,Z5083,(R (R (R Z7187 u11 11) u61 61) u75 75)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z7608 u37 37) u55 55),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1856,Z3087,Z5883⟩,⟨Z967,Z2146,Z3465,(R (R (R Z6776 u11 11) u68 68) u75 75)⟩,⟨Z1286,(R u112 Z2387 112),Z3875,(R (R (R Z7067 u11 11) u61 61) u75 75)⟩,⟨(R u96 Z1558 96),(R u54 (R u53 Z2742 53) 54),Z5147,(R (R Z7307 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),(R (R (R Z7345 u11 11) u37 37) u75 75),(R u3 Z146 3),(R u3 Z146 3)⟩,(R u96 Z1607 96),(R u113 Z2924 113),Z5253⟩,⟨⟨Z651,(R Z7781 u61 61),Z651,Z651⟩,Z1977,(R Z3208 u118 118),(R (R Z6238 u11 11) u75 75)⟩,⟨(R u85 Z1070 85),Z2229,Z3618,(R (R Z6885 u11 11) u75 75)⟩,⟨Z1388,(R u48 Z2457 48),Z4773,(R Z7136 u61 61)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z7371 u11 11) u37 37) u75 75),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u113 (R u65 Z1701 65) 113),Z2978,Z5303⟩,⟨Z740,(R u48 Z2048 48),(R u112 (R u96 Z3309 96) 112),(R Z6502 u37 37)⟩,⟨(R u85 Z1178 85),(R u112 Z2286 112),Z3706,(R Z7005 u55 55)⟩,⟨(R u96 Z1446 96),(R u112 Z2487 112),Z5062,(R (R Z7169 u55 55) u61 61)⟩⟩,⟨⟨⟨(R Z405 u68 68),Z7458,(R Z405 u68 68),(R Z405 u68 68)⟩,(R (R Z1814 u67 67) u115 115),Z3044,Z5637⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2113,Z3399,(R (R Z6756 u37 37) u68 68)⟩,⟨(R u96 Z1232 96),(R u48 Z2350 48),Z3847,(R (R Z7053 u11 11) u75 75)⟩,⟨(R u32 Z1520 32),Z2668,Z5116,Z7262⟩⟩,⟨⟨⟨Z506,(R Z7693 u55 55),Z506,Z506⟩,(R Z1870 u68 68),Z3104,(R (R Z5998 u37 37) u68 68)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2167,Z3496,(R Z6809 u68 68)⟩,⟨(R Z1305 u81 81),(R u48 Z2403 48),Z3880,Z7086⟩,⟨(R u32 Z1574 32),(R u54 Z2749 54),Z5173,(R (R Z7313 u11 11) u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15606 ok15606)
