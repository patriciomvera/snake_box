import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24987 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6715326497336932417564) (lf 2113540) (lf 2113540)) (node (lf 33538124898317) (lf 16510099498) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197523471) (lf 111060204470286) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445881521099733975230) (lf 1071984262045827114) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 112711552835717) (lf 6715425577628246376478) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 675614713715015688) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1044946171204288532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260709) (lf 137455464185964) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 8043681238323460374586) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 135249325621260) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 90170288537626) (lf 17114587355) (lf 17114587355)) (lf 3539297)) (node (node (lf 270367) (lf 909815644944941070) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 675618010907705358) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371571884) (lf 111061680865316) (lf 138554371571884) (lf 138554371571884)) (lf 7600770206279531741200))) (node (node (node (lf 9463472261) (lf 6862963500321660567580) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1071967772794011722) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 891795194289242132) (lf 131406606491791) (lf 131406606491791)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163))) (node (node (lf 113809185431691) (lf 9150422816960100646942) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825541145) (lf 91268592222216) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 7231817313704694988822) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 1270046982769180699) (lf 88521021857818) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564857) (lf 90169349013516) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 107762474844186) (lf 1827037) (lf 1827037)) (lf 3441009)) (node (node (lf 99517413531813) (lf 127554154201108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290627659) (lf 8559964868217642598414) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1144046262788145326) (lf 1044926379994726438) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7822320286348798918672))) (node (node (node (lf 9740205152083120300036) (lf 7600896313666168111132) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959783715618958) (lf 630578715964833800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 891802890870751252) (lf 14027448465) (lf 14027448465)) (node (lf 3375377) (lf 1108013064970371142) (lf 3375377) (lf 3375377))) (node (node (lf 114908697059469) (lf 7379481348182792060968) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576050203) (lf 7453376393276635529224) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407790235) (lf 1071939182068580374) (lf 138003407790235) (lf 138003407790235)) (lf 3547567)) (node (node (lf 33537051025421) (lf 1062938031873163272) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459208065542299652) (lf 1071933684510441484) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1958055) (lf 1126030759061995546) (lf 1958055) (lf 1958055)) (lf 3416479)) (node (node (lf 12282355879) (lf 909815645750247450) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 7453223274187839537166) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783959) (lf 1126010968657707046) (lf 17114783959) (lf 17114783959)) (lf 7379409281792660979736))) (node (node (node (lf 909811796654784651) (lf 9371927859933582409756) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686377) (lf 7305550239107557474312) (lf 16174686377) (lf 16174686377)) (node (lf 14564368581) (lf 127550328487956) (lf 14564368581) (lf 14564368581)) (node (lf 3244315) (lf 1126030762283221066) (lf 3244315) (lf 3244315))) (node (node (lf 10182981059645553156100) (lf 8043564137036567134252) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107741) (lf 137455463366664) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 8781559988681230073878) (lf 16980353237) (lf 16980353237)) (lf 3342667)) (node (node (lf 52228882915343) (lf 1044923633632083980) (lf 52228882915343) (lf 52228882915343)) (node (lf 13893181639) (lf 8781559983183671934988) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 11006197796) (lf 136904835670185) (lf 136904835670185)) (lf 7526956208386795044880)) (node (node (lf 128104447385737) (lf 882796797234806822) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 1071934784022069262) (lf 130306155323589) (lf 130306155323589)) (node (lf 2072701) (lf 1071964470836232234) (lf 2072701) (lf 2072701)) (lf 7379517368183718068248)))) (node (node (node (node (lf 9799024772) (lf 7600770212876601507868) (lf 9799024772) (lf 9799024772)) (node (lf 90673421238059478307651596) (lf 1044942876494856260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 1108013061212274702) (lf 114912858300615) (lf 114912858300615)) (node (lf 1056893) (lf 1071986461069115434) (lf 1056893) (lf 1056893))) (node (node (lf 7527046286980976582794) (lf 8043591150937750011934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642742935) (lf 1107970179855499272) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1071984262045827092) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 2048246) (lf 3211559) (lf 3211559))) (node (node (lf 84628054252200188107210772) (lf 9150566947541339553850) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 7231799293808627335180) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 7305658335394219212826) (lf 14967038111) (lf 14967038111)) (lf 3309929)) (node (node (lf 1319071) (lf 10805690382) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 882783596853755918) (lf 128107668906181) (lf 128107668906181)) (node (lf 1648386740367253582) (lf 8781713118765142343716) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 6420241635954756255760))) (node (node (node (lf 13221601413) (lf 6862972507520915324956) (lf 13221601413) (lf 13221601413)) (node (lf 34637770743823) (lf 137452510519370) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 1071939182068416532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3482023) (lf 1108015263859441732) (lf 3482023) (lf 3482023))) (node (node (lf 927837190414786698) (lf 7896107270340352737310) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639145) (lf 909801896485928968) (lf 12416639145) (lf 12416639145)) (node (lf 14832853195) (lf 6125057705276382412822) (lf 14832853195) (lf 14832853195)) (lf 3457327)) (node (node (lf 120407060603027) (lf 725156514947497992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548473) (lf 7231871351402665394188) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 108861986488346) (lf 1810649) (lf 1810649)) (lf 3539313)) (node (node (lf 94569275629700) (lf 738678859641421846) (lf 94569275629700) (lf 94569275629700)) (node (lf 120410416455883) (lf 1125982379744346126) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991730552880) (lf 7453367402570055188518) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6346382606463792283672))) (node (node (node (lf 110512261243017) (lf 9150422815860589019164) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 630578717441228808) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1071946878649925652) (lf 16174948553) (lf 16174948553)) (node (lf 3490065) (lf 1126030762014785606) (lf 3490065) (lf 3490065))) (node (node (lf 7674638256168252850312) (lf 8043618178033072422952) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637210) (lf 1107994369111670792) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369947) (lf 7453367393773962166294) (lf 8389369947) (lf 8389369947)) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 135250735857672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 7305793435686459179020) (lf 116561924391109) (lf 116561924391109)) (node (lf 1108016365787725990) (lf 7231871364596804927524) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3539325)) (node (node (lf 31338833174565) (lf 135250736005146) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1107975677816373262) (lf 59928551661581) (lf 59928551661581)) (node (lf 1693423836756377656) (lf 1108013062822887462) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 6715371531134182948888))) (node (node (node (lf 42333143965709) (lf 7895963155152276619294) (lf 42333143965709) (lf 42333143965709)) (node (lf 483383) (lf 675614712372822024) (lf 483383) (lf 483383)) (node (lf 48934106488855) (lf 16777560084) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 8781713156148537688168) (lf 3375389) (lf 3375389))) (node (node (lf 47832447000599) (lf 7600869301964008489006) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 8559928838321111941132) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 1108013061749145622) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 86441664369572614550798358) (lf 135250735890444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 8781695091172493295628) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 7453367401470543560740) (lf 68727060930605) (lf 68727060930605)) (lf 5829873768000938803216)) (node (node (lf 8560118005452542083208) (lf 1071947981584711718) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629901) (lf 7305793436785970806798) (lf 130306960629901) (lf 130306960629901)) (node (lf 139105067180253) (lf 909835981346619434) (lf 139105067180253) (lf 139105067180253)) (lf 8855274908481676066840)))) (node (node (node (node (lf 2483101701) (lf 8855148809891132719132) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 909835987185123398) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1108016359747207182) (lf 131405666967695) (lf 131405666967695)) (node (lf 2105597) (lf 135255903027242) (lf 2105597) (lf 2105597))) (node (node (lf 25840603766799) (lf 8043600158137004769310) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 7305649318299359805448) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 135255768793108) (lf 14564384981) (lf 14564384981)) (lf 3326247)) (node (node (lf 828750302635278472) (lf 9371873840927309676616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325151) (lf 84671790792716) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 91269800181786) (lf 778333) (lf 778333)) (lf 3309933)) (node (node (lf 1351717) (lf 90170758299668) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 1062927584632930318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194287) (lf 1108016361223602212) (lf 16175194287) (lf 16175194287)) (lf 7379481334988652527632))) (node (node (node (lf 40133315338245) (lf 8043564128240474112028) (lf 40133315338245) (lf 40133315338245)) (node (lf 91277957943850287122169870) (lf 137454524047464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 882790193923571732) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 16778821700) (lf 3211529) (lf 3211529))) (node (node (lf 9346855575561) (lf 7896134291938117009438) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 135249057366024) (lf 12416622745) (lf 12416622745)) (node (lf 14967070923) (lf 8781388851895389683734) (lf 14967070923) (lf 14967070923)) (lf 3309875)) (node (node (lf 8043618172539944263826) (lf 725164211529007112) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515697) (lf 8781397853597086302220) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 8781695098869074690074) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 30239724216359) (lf 10805755926) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982156300426) (lf 8559982882616152113166) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9445818464107209818288) (lf 1107993271613292582) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7379400274593406222360))) (node (node (node (lf 900812294652502148) (lf 7600977378459460927516) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702701) (lf 8781280757807751200776) (lf 11879702701) (lf 11879702701)) (node (lf 14698586259) (lf 882796790993436692) (lf 14698586259) (lf 14698586259)) (node (lf 3211543) (lf 8781695125257353756746) (lf 3211543) (lf 3211543))) (node (node (lf 15944596496389) (lf 8043681228427855724584) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094124077) (lf 8781695088973470040072) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1126007669049032726) (lf 8389369933) (lf 8389369933)) (lf 3227975)) (node (node (lf 990895282853224602) (lf 725162012774154252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 116561924366468) (lf 107761535320076) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129453998121) (lf 1107976778804412452) (lf 62129453998121) (lf 62129453998121)) (lf 3473791)) (node (node (lf 57727112224777) (lf 882795697723179044) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 7453232281387094294542) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445854497302006923448) (lf 130853024677926) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7527046284777389129752))) (node (node (node (lf 9887797112474236461060) (lf 7527046288075924013086) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3557072917) (lf 891787497707831304) (lf 3557072917) (lf 3557072917)) (node (lf 14564384919) (lf 1071964470836232212) (lf 14564384919) (lf 14564384919)) (node (lf 3490077) (lf 1108016365787005032) (lf 3490077) (lf 3490077))) (node (node (lf 1252047979033067543) (lf 8855337970971087274030) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12684992669) (lf 693631310173995020) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 16510009366) (lf 6376087583) (lf 6376087583)) (lf 3539291)) (node (node (lf 122606218076303) (lf 725162012908371982) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259986953) (lf 129751768203276) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441399271468) (lf 1107993271479074852) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7600761199080276983824)) (node (node (lf 163830319906859) (lf 107760797122602) (lf 163830319906859) (lf 163830319906859)) (node (lf 8707854109071898083468) (lf 1107993270002679822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153060608667254972) (lf 13288128554) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 7896107267041817853976)))) (node (node (node (node (lf 4630618117) (lf 6862945485923151052828) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 13288874054) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131406606491851) (lf 137455463415822) (lf 131406606491851) (lf 131406606491851)) (node (lf 3195139) (lf 16779231274) (lf 3195139) (lf 3195139))) (node (node (lf 1216014782356914191) (lf 7822257243650597011486) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1107989974220062870) (lf 1107975677413720072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 2015252) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 32437673631771) (lf 9150666041026793046100) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 7305649320498383061004) (lf 499761) (lf 499761)) (node (lf 729169) (lf 135250265325594) (lf 729169) (lf 729169)) (lf 3285391)) (node (node (lf 29140078338053) (lf 10804871188) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560262142083443769480) (lf 675618012249899022) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718415) (lf 137455463596068) (lf 17114718415) (lf 17114718415)) (lf 7896026197850478526480))) (node (node (node (lf 40134926016521) (lf 7896026204447548293148) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780697969049742) (lf 137454926700654) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 137449288450068) (lf 7583965201) (lf 7583965201)) (node (lf 3326221) (lf 111063962566726) (lf 3326221) (lf 3326221))) (node (node (lf 82209907429036952849072140) (lf 8855419026968287068190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 8560172030501967134728) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356763) (lf 7453232285785140805654) (lf 138003676356763) (lf 138003676356763)) (lf 3440961)) (node (node (lf 1286173) (lf 882794046778015752) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 891789696731267084) (lf 1613893) (lf 1613893)) (node (lf 1908935) (lf 129752707727386) (lf 1908935) (lf 1908935)) (lf 3187075)) (node (node (lf 161631833538599) (lf 747686059164614682) (lf 161631833538599) (lf 161631833538599)) (node (lf 1679437) (lf 6125057700878335901710) (lf 1679437) (lf 1679437)) (node (lf 140204444672215) (lf 108862791794726) (lf 140204444672215) (lf 140204444672215)) (lf 6198817661073102192664))) (node (node (node (lf 13624254603) (lf 8043744272225569259548) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 5682236760618164142088) (lf 11879686313) (lf 11879686313)) (node (lf 14631485586) (lf 135251070599188) (lf 14631485586) (lf 14631485586)) (node (lf 3424537) (lf 129755928952906) (lf 3424537) (lf 3424537))) (node (node (lf 46731190509573) (lf 8855392010868080934952) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 1108016359344553992) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 108861718052886) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 17044242358287) (lf 747686058225090572) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 8781541968785162420236) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638012073) (lf 909817289648717860) (lf 15638012073) (lf 15638012073)) (lf 5829855753602429288464)) (node (node (lf 92919941079177) (lf 1071946882073083940) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 891790796242894862) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654890217658) (lf 137455463612454) (lf 139654890217658) (lf 139654890217658)) (lf 8855220865286147522584))) (node (node (node (lf 112711552835723) (lf 6862972508620426952734) (lf 112711552835723) (lf 112711552835723)) (node (lf 12617973941) (lf 9126969352) (lf 12617973941) (lf 12617973941)) (node (lf 14967038103) (lf 909835981346619412) (lf 14967038103) (lf 14967038103)) (node (lf 3522847) (lf 130857722298476) (lf 3522847) (lf 3522847))) (node (node (lf 963857191877664914) (lf 8043618184630142189620) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341807) (lf 891789696731086860) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 738675004102967322) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 8191210140627843104918) (lf 747686058359308302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 1126030758122471436) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127393965) (lf 8781541981979301953572) (lf 139104127393965) (lf 139104127393965)) (lf 6715326490739862650896)) (node (node (lf 26941055131661) (lf 130852689133610) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 1107994369514323982) (lf 61028197556295) (lf 61028197556295)) (node (lf 1720445434923302974) (lf 1071967769371164714) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 6198817663272125448220))))) (node (node (node (node (node (lf 1138821) (lf 6862900449926877265948) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 16778534954) (lf 59926403964941) (lf 59926403964941)) (node (lf 61029271330831) (lf 8707908115977032499214) (lf 61029271330831) (lf 61029271330831)) (node (lf 9445881521099197104318) (lf 15570108458) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6346382602072256233604) (lf 7379508364282998194206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228309031) (lf 7305586267904576503816) (lf 4228309031) (lf 4228309031)) (node (lf 5973401685) (lf 1071967769371164692) (lf 5973401685) (lf 5973401685)) (node (lf 3309861) (lf 16510730350) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 8043699252721969889338) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 137448348876812) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 1107975678621679642) (lf 14967070879) (lf 14967070879)) (lf 3178857)) (node (node (lf 270365) (lf 1044923633766301710) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 738668406630416398) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1107996570014007332) (lf 1957999) (lf 1957999)) (lf 7895918111459421437968))) (node (node (node (lf 11074084997) (lf 7600833263271384809500) (lf 11074084997) (lf 11074084997)) (node (lf 26941189349391) (lf 13557309514) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 909809593067159572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326211) (lf 1107996572161491012) (lf 3326211) (lf 3326211))) (node (node (lf 96217938911371) (lf 9297996769550045495326) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639529) (lf 1107976776925364232) (lf 8120639529) (lf 8120639529)) (node (lf 51133398212635) (lf 7305604289999667413014) (lf 51133398212635) (lf 51133398212635)) (lf 3391789)) (node (node (lf 1270064574955225115) (lf 91270270689318) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564849) (lf 1107975677682155532) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 1107993270807986202) (lf 1827033) (lf 1827033)) (lf 3457393)) (node (node (lf 95119098552453) (lf 130852689133588) (lf 95119098552453) (lf 95119098552453)) (node (lf 181424653697099) (lf 8781325797102559870990) (lf 181424653697099) (lf 181424653697099)) (node (lf 1974385) (lf 1071947978161602598) (lf 1974385) (lf 1974385)) (lf 7600977371862391160848))) (node (node (node (lf 9740205152083657170948) (lf 7822257242551085383708) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176664227982) (lf 5682227753418909384712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 909817289648668692) (lf 14027432137) (lf 14027432137)) (node (lf 3408145) (lf 129755660517446) (lf 3408145) (lf 3408145))) (node (node (lf 114908697043081) (lf 7600842277067709333544) (lf 114908697043081) (lf 114908697043081)) (node (lf 3959775259) (lf 8560181037701221892104) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029609626) (lf 10066673686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178821)) (node (node (lf 51129237069837) (lf 1071945231127920648) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463588810756) (lf 9395585036) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2023623) (lf 16510042138) (lf 2023623) (lf 2023623)) (lf 3441021)) (node (node (lf 100067236446375) (lf 1044923634571608090) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710733) (lf 8560027918612425900046) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114783927) (lf 8707908129171172032550) (lf 17114783927) (lf 17114783927)) (lf 7600770210677578252312))) (node (node (node (lf 1155085) (lf 6715371534432717832222) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8781289765007005958152) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 130849266024468) (lf 14832804037) (lf 14832804037)) (node (lf 3277083) (lf 16510435402) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 639588114242846732) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 111060741341206) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 52231030431771) (lf 1071945231396356108) (lf 52231030431771) (lf 52231030431771)) (node (lf 14430101703) (lf 111060070252556) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664621220008) (lf 135250936414244) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7600743184681767469072)) (node (node (lf 6789194545579406164104) (lf 891803996489564198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724033677) (lf 9529802766) (lf 114912724033677) (lf 114912724033677)) (node (lf 1711438235534327868) (lf 13153894442) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 7600878297068635340824)))) (node (node (node (node (lf 1089541) (lf 7822131141761518780444) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 13154656324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967755) (lf 129751902421006) (lf 131405666967755) (lf 131405666967755)) (node (lf 1056889) (lf 15838576682) (lf 1056889) (lf 1056889))) (node (node (lf 7527046286980775231620) (lf 6863008537417445982238) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322647) (lf 1125984578364981256) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385241) (lf 15570108436) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 84628054252200188107210760) (lf 9298140900131284402234) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 6051225687487578062860) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 8560036932408750424090) (lf 17114587343) (lf 17114587343)) (lf 3342697)) (node (node (lf 1319069) (lf 135250735906830) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 891790796242714638) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648379043718479918) (lf 129753378816036) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7600833256674315042832))) (node (node (node (lf 13221798021) (lf 7379481341585722294300) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1071984265468428392) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 10066509844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 927837191354318991) (lf 8043681222930297585694) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 1044909887320309768) (lf 12416639129) (lf 12416639129)) (node (lf 16846135515) (lf 7231862349700968775702) (lf 16846135515) (lf 16846135515)) (lf 3195187)) (node (node (lf 102815008776331) (lf 725157614459142152) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 7305658327697637818380) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1107994370319630362) (lf 1810593) (lf 1810593)) (lf 3252619)) (node (node (lf 98967322140804) (lf 88520752709654) (lf 98967322140804) (lf 98967322140804)) (node (lf 113813212455051) (lf 6051225688587089690638) (lf 113813212455051) (lf 113813212455051)) (node (lf 111225898279994892218925104) (lf 8560172046994641551398) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6420169582758764707864))) (node (node (node (lf 756688309946753156) (lf 9297996768450533867548) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288670225) (lf 7231754255613330292744) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 11006148628) (lf 14027399313) (lf 14027399313)) (node (lf 3522833) (lf 16510402630) (lf 3522833) (lf 3522833))) (node (node (lf 10403111059) (lf 7527172394363048755240) (lf 10403111059) (lf 10403111059)) (node (lf 137451705696443) (lf 8560199052099731406856) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 8781532967083465801750) (lf 6241869853) (lf 6241869853)) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 137449759113224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 954875284611965060) (lf 7453367388276404027404) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 7453232293481722200100) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 22542605918217) (lf 137449759260698) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1125990076325855246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13872528070709319761976) (lf 8781713119864653971494) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 6862945483724127797272))) (node (node (node (lf 42334217707533) (lf 8043537107742221467678) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171806260) (lf 738665108095533064) (lf 168229171806260) (lf 168229171806260)) (node (lf 1540282755513507862) (lf 891820483057057812) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3391773) (lf 1108015266275360872) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 7600878309163263246382) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8781289767206029213708) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 130851950936086) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 86441664369572614550798350) (lf 137449759145996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 48933166964805) (lf 127552744914956) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 8560172045895129923620) (lf 62129722466349) (lf 62129722466349)) (lf 6420169578360718196752)) (node (node (lf 8560118009301034123400) (lf 135251071606822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898132676) (lf 8560172033800502018062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139105067180221) (lf 1044943972181000234) (lf 139105067180221) (lf 139105067180221)) (lf 9150422813661565763608)))) (node (node (node (node (lf 4630585349) (lf 9150296715071022415900) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1044943976006484038) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 1126030758256689166) (lf 122609439695047) (lf 122609439695047)) (node (lf 2105593) (lf 137454926282794) (lf 2105593) (lf 2105593))) (node (node (lf 43432789811215) (lf 7379535385880762466334) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 7453223270889304653832) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384969) (lf 15972810772) (lf 14564384969) (lf 14564384969)) (lf 3424553)) (node (node (lf 972878685320454294) (lf 8855392028460266979400) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 1125984578633416716) (lf 516153) (lf 516153)) (node (lf 778329) (lf 1107976778133323802) (lf 778329) (lf 778329)) (lf 3342701)) (node (node (lf 29140078370853) (lf 141298250317844) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 1071934784021889038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 1126030759733084196) (lf 140203907735759) (lf 140203907735759)) (lf 7527055287578597376016))) (node (node (node (lf 40133852209157) (lf 6862999529118679597084) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318524477583) (lf 1071986464491683948) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 891797393312530452) (lf 7583965261) (lf 7583965261)) (node (lf 3178765) (lf 137455463858244) (lf 3178765) (lf 3178765))) (node (node (lf 26939175854089) (lf 8043708244528061857822) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 137448080621576) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 90170020102166) (lf 16846151899) (lf 16846151899)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 738678858701897736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515681) (lf 91268860657676) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 127553684439066) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 1324087980348211239) (lf 135250735972374) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113263389532298) (lf 84671925010446) (lf 113263389532298) (lf 113263389532298)) (node (lf 9445818464106941382832) (lf 1126007670122774566) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7526974227183351070744))) (node (node (node (lf 900812294652559497) (lf 8043699236229295472668) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 76974940848136) (lf 11879702697) (lf 11879702697)) (node (lf 14631485652) (lf 1044926379994693652) (lf 14631485652) (lf 14631485652)) (node (lf 3277079) (lf 127556905664586) (lf 3277079) (lf 3277079))) (node (node (lf 29139004497941) (lf 8855337967672552390696) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 1108013060809621512) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7453376400973216923670) (lf 6241755165) (lf 6241755165)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 725164211797442572) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1107993269868462092) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 1125991177313894436) (lf 66527500509225) (lf 66527500509225)) (lf 3506559)) (node (node (lf 89464347826477860678565896) (lf 891802896977936420) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724082829) (lf 91268994875406) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058409375531192) (lf 1108016361357819942) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7895981166252251250712))) (node (node (node (lf 9887797121270329483268) (lf 7600833264370896437278) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 909801896485748744) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 13153894420) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522845) (lf 16510681192) (lf 3522845) (lf 3522845))) (node (node (lf 1252047979033116695) (lf 8855364992568851546158) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091053) (lf 738667307118788620) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 16778444822) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 105014031999119) (lf 675618018088370190) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1108015260101345292) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 1126007669988556836) (lf 139104396091597) (lf 139104396091597)) (lf 7895909104260166680592)) (node (node (lf 163831125213227) (lf 108862456250410) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 8560181040999756775438) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 135253218345002) (lf 2089087) (lf 2089087)) (lf 8043681219631762702360)))) (node (node (node (node (lf 2483200005) (lf 7379454319987958022172) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877965025420) (lf 135253219090502) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609439694991) (lf 738672804676943892) (lf 122609439694991) (lf 122609439694991)) (node (lf 3227907) (lf 8781541999571487998020) (lf 3227907) (lf 3227907))) (node (node (lf 1216014783430656015) (lf 7896044219945569435678) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655833) (lf 1125990075923202056) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 2048020) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 50029859676187) (lf 88519813898248) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 7453223273088327909388) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 137449288581146) (lf 1056857) (lf 1056857)) (lf 3309935)) (node (node (lf 1315075283132653572) (lf 107762944606228) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8560262142083443753096) (lf 7231799294908138962958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718383) (lf 882796790993469478) (lf 17114718383) (lf 17114718383)) (lf 8043618164838932889616))) (node (node (node (lf 40134926082057) (lf 8043600157037493141532) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 2015393) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448525) (lf 747687700647411732) (lf 14027448525) (lf 14027448525)) (node (lf 3211535) (lf 1107996572295708742) (lf 3211535) (lf 3211535))) (node (node (lf 82209907429036952849072136) (lf 9150566932148176764958) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 8781532959386884407304) (lf 1531963) (lf 1531963)) (node (lf 16846119115) (lf 91269531746326) (lf 16846119115) (lf 16846119115)) (lf 3473729)) (node (node (lf 15944730714125) (lf 891801246032773128) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 909804095509184524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908903) (lf 1108015261040869402) (lf 1908903) (lf 1908903)) (lf 3219847)) (node (node (lf 100617059377319) (lf 88521021145114) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 738668407033200654) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204444672183) (lf 8781559997477323096102) (lf 140204444672183) (lf 140204444672183)) (lf 6420178589958019465240))) (node (node (node (lf 10403045515) (lf 8855419025868775440412) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 6051171642093026263048) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 107756703268884) (lf 1744981) (lf 1744981)) (node (lf 3473689) (lf 1126029662771576906) (lf 3473689) (lf 3473689))) (node (node (lf 46732801187861) (lf 9150539916047970631720) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1126030757854035976) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 1107994370051194902) (lf 16980353243) (lf 16980353243)) (lf 3195211)) (node (node (lf 34636696870935) (lf 88520081621004) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167279687) (lf 108861046964236) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803273) (lf 1044925280483098660) (lf 136905372803273) (lf 136905372803273)) (lf 6346364587667236257808)) (node (node (lf 128104447402121) (lf 135250937389092) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629963) (lf 909805195020812302) (lf 130306960629963) (lf 130306960629963)) (node (lf 1144052860663316666) (lf 891820483057057834) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 6715425574329711493144))) (node (node (node (lf 86321394720901) (lf 7379481342685233922078) (lf 86321394720901) (lf 86321394720901)) (node (lf 12349513892) (lf 135249057185800) (lf 12349513892) (lf 12349513892)) (node (lf 16577650887) (lf 1044943972181000212) (lf 16577650887) (lf 16577650887)) (node (lf 3178789) (lf 1108016366055440492) (lf 3178789) (lf 3178789))) (node (node (lf 963870386017198226) (lf 8043618185729653817398) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341791) (lf 909804095509004300) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 7231862351899992031258) (lf 8523603999) (lf 8523603999)) (lf 3473761)) (node (node (lf 8191210140627843104910) (lf 88520215838734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 16509927436) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554573168844) (lf 108862657576996) (lf 138554573168844) (lf 138554573168844)) (lf 6862900443329807499280)) (node (node (lf 33538124898341) (lf 130850541649962) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 1126008768023805966) (lf 43435743043599) (lf 43435743043599)) (node (lf 14093889002892771967038) (lf 13556596778) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 1204357) (lf 7379409283991684235292) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 891820489163980868) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 8781695092272004923406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445881518900173848766) (lf 135255500324906) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7526974222789667537028) (lf 7600869293167915466782) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691307031) (lf 7231817306008113594376) (lf 3691307031) (lf 3691307031)) (node (lf 5973401673) (lf 13556596756) (lf 5973401673) (lf 5973401673)) (node (lf 3326245) (lf 16779165806) (lf 3326245) (lf 3326245))) (node (node (lf 31337759301653) (lf 8043708259921224646714) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 6051207673089068548108) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 1125990077131161626) (lf 14967038159) (lf 14967038159)) (lf 3211625)) (node (node (lf 270361) (lf 1062938032275816462) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 747675606019375118) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 1126010968523489316) (lf 69826572574767) (lf 69826572574767)) (lf 8043492064049366286352))) (node (node (node (lf 13221568645) (lf 8043555121041219354652) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 135253487525962) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 1044917583901540372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3350935) (lf 1108013064836153412) (lf 3350935) (lf 3350935))) (node (node (lf 783713206245908618) (lf 9371783745845017919518) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639513) (lf 882780298319052808) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 8559982887014198624278) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 1270064576834273307) (lf 108862456733766) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564833) (lf 1125990076191637516) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 1126007669317468186) (lf 1827025) (lf 1827025)) (lf 3482023)) (node (node (lf 810742502202318980) (lf 16510099476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 181425459003467) (lf 82472901722126) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129856946281) (lf 11140415526) (lf 62129856946281) (lf 62129856946281)) (lf 7896125277042280857616))) (node (node (node (lf 84122371432581) (lf 8043618171436002656284) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719377) (lf 6051162634893771505672) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1044925280483049492) (lf 16174948557) (lf 16174948557)) (node (lf 3440913) (lf 130855172161606) (lf 3440913) (lf 3440913))) (node (node (lf 7674566190327676371080) (lf 7379508369780556333096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 8781541966586139164680) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 135249996890134) (lf 6241869909) (lf 6241869909)) (lf 3195205)) (node (node (lf 85837127537679366701088780) (lf 1071931486762811400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459212463857246212) (lf 135249325801484) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2023591) (lf 16778477594) (lf 2023591) (lf 2023591)) (lf 3473789)) (node (node (lf 1384489) (lf 1071945232335880218) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8781388847497343172622) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310192311) (lf 8781695105466144456742) (lf 140204310192311) (lf 140204310192311)) (lf 7895918115857467949080))) (node (node (node (lf 15944059559941) (lf 6862945487022662680606) (lf 15944059559941) (lf 15944059559941)) (node (lf 450613) (lf 78074452492296) (lf 450613) (lf 450613)) (node (lf 120960776315076) (lf 344084) (lf 120960776315076) (lf 120960776315076)) (node (lf 3293467) (lf 16778870858) (lf 3293467) (lf 3293467))) (node (node (lf 30238650343447) (lf 7600977387255553949740) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 6051171644292049518604) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 1107996569074483222) (lf 16980353229) (lf 16980353229)) (lf 3490125)) (node (node (lf 34636696838159) (lf 1071933685786066956) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661570236615) (lf 1107996568403394572) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941613) (lf 137449959669796) (lf 1941613) (lf 1941613)) (lf 7895891089861657165840)) (node (node (lf 8560118009301034123428) (lf 909818394999078950) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 135249460019214) (lf 121509793800333) (lf 121509793800333)) (node (lf 14020102025498287898684) (lf 135253084110890) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 7379535382582227583000)))) (node (node (node (node (lf 872488965) (lf 7895918118056491204636) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 135253084872772) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 1126029658745045006) (lf 114912858300559) (lf 114912858300559)) (node (lf 1056881) (lf 137454792048682) (lf 1056881) (lf 1056881))) (node (node (lf 7527046286980976582788) (lf 7379517371482252951582) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968320663) (lf 6125057697579801018376) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973286937) (lf 135255500324884) (lf 5973286937) (lf 5973286937)) (lf 3260711)) (node (node (lf 84628054252200188107194376) (lf 9371927876426256826426) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 7231817308207136849932) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 8707610884998695272474) (lf 14966972575) (lf 14966972575)) (lf 3178861)) (node (node (lf 1319065) (lf 137449759162382) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 909805195020632078) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648386740299874350) (lf 1108015261711958052) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7895981161854204739600))) (node (node (node (lf 1122313) (lf 7527055294175667142684) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 15570575464) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 135249996726292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3547567) (lf 1108016363371085892) (lf 3547567) (lf 3547567))) (node (node (lf 927837191354310794) (lf 7600977379558972555294) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622839) (lf 1071931485487185928) (lf 16711622839) (lf 16711622839)) (node (lf 14832853147) (lf 7305649325995941199894) (lf 14832853147) (lf 14832853147)) (lf 3227955)) (node (node (lf 6862900449933387776138) (lf 88519813005320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548449) (lf 8560036924712169029644) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 111061009776666) (lf 1777873) (lf 1777873)) (lf 3375481)) (node (node (lf 98967590576260) (lf 882794047717539862) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410282221707) (lf 7231817309306648477710) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507192107241) (lf 8781532975879558823974) (lf 132507192107241) (lf 132507192107241)) (lf 6715317487938654404632))) (node (node (node (lf 900803498022609028) (lf 9371783744745506291740) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703081) (lf 7305541231908302716936) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 135250936365076) (lf 16174948497) (lf 16174948497)) (node (lf 3178773) (lf 16778838086) (lf 3178773) (lf 3178773))) (node (node (lf 1237139) (lf 7600959370658021179432) (lf 1237139) (lf 1237139)) (node (lf 1126004373065261210) (lf 111059801817096) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369941) (lf 107762206408726) (lf 8389369941) (lf 8389369941)) (lf 3162439)) (node (node (lf 121506572230797) (lf 725157614727577612) (lf 121506572230797) (lf 121506572230797)) (node (lf 112163609419908) (lf 8560172032700990390284) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642313) (lf 8781397866791225835556) (lf 66528037642313) (lf 66528037642313)) (lf 3383707)) (node (node (lf 57727112241189) (lf 747687708901818404) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 7231871352502177021966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13872528070709319761976) (lf 129753513033766) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 7379454317788934766616))) (node (node (node (lf 42333143932933) (lf 6420241643651337650206) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 747672307484491784) (lf 1482805) (lf 1482805)) (node (lf 14564384967) (lf 909834881834975252) (lf 14564384967) (lf 14564384967)) (node (lf 3440925) (lf 1126029664784842856) (lf 3440925) (lf 3440925))) (node (node (lf 1252030385236410391) (lf 8043618181331607306286) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058205) (lf 1107963583054069772) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 1108016360284078102) (lf 6376087631) (lf 6376087631)) (lf 3539285)) (node (node (lf 86441664369572614550765582) (lf 88520215658510) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 1108013061078056972) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868428) (lf 8781532974780047196196) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 6862891436130552741904)) (node (node (lf 8560118009301034107016) (lf 137450094862374) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117504253868195217548) (lf 8781532962685419290638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153060609606779068) (lf 1062958370958917674) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7527172385566955733016)))) (node (node (node (node (lf 1409392645) (lf 9297870667660967264284) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580074636) (lf 1062958374515998790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717255) (lf 16509943822) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105585) (lf 2015274) (lf 2105585) (lf 2105585))) (node (node (lf 43433863553039) (lf 7527109338470707314718) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107986675685179542) (lf 8781388844198808289288) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384921) (lf 135255903027220) (lf 14564384921) (lf 14564384921)) (lf 3457321)) (node (node (lf 972878685320454280) (lf 9150539933640156676168) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516145) (lf 738667307521572876) (lf 516145) (lf 516145)) (node (lf 778321) (lf 882790193923702810) (lf 778321) (lf 778321)) (lf 3211631)) (node (node (lf 24741763391493) (lf 91270269943828) (lf 24741763391493) (lf 24741763391493)) (node (lf 8560226109437932765320) (lf 9529622542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735727) (lf 16510124068) (lf 140203907735727) (lf 140203907735727)) (lf 7600842263873569800208))) (node (node (node (lf 22541666230281) (lf 8043591149838238384156) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105872015) (lf 137454792482924) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 10334978068) (lf 5436448785) (lf 5436448785)) (node (lf 3244301) (lf 8560199086184591867974) (lf 3244301) (lf 3244301))) (node (node (lf 26939175837705) (lf 8043735266125826129950) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416524441) (lf 7305793433487435923464) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 1125990076862726166) (lf 14967070875) (lf 14967070875)) (lf 3375425)) (node (node (lf 8043618171440365453450) (lf 747686057956655112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1450145) (lf 1107976777193799692) (lf 1450145) (lf 1450145)) (node (lf 1958121) (lf 1108013062017581082) (lf 1958121) (lf 1958121)) (lf 3506553)) (node (node (lf 161631296618535) (lf 137449759227926) (lf 161631296618535) (lf 161631296618535)) (node (lf 119860459298954) (lf 1107970180258152462) (lf 119860459298954) (lf 119860459298954)) (node (lf 9445818463007429755056) (lf 8707755006783841157158) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 7895909108658213191704))) (node (node (node (lf 9597722763) (lf 8043708243428550230044) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 1107962483273990152) (lf 11879702673) (lf 11879702673)) (node (lf 14363033746) (lf 1062940778772611092) (lf 14363033746) (lf 14363033746)) (node (lf 3293463) (lf 1108013065238806602) (lf 3293463) (lf 3293463))) (node (node (lf 46731190542357) (lf 9150485872852442087464) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 129751499767816) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 8560181045397803286550) (lf 8389369885) (lf 8389369885)) (lf 3342663)) (node (node (lf 990895282853224588) (lf 738678858970333196) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757857351) (lf 1126007668377944076) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 882795691481841700) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539327)) (node (node (lf 97318121824421) (lf 909817295487451172) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849541) (lf 1125991175837499406) (lf 121509793849541) (lf 121509793849541)) (node (lf 139105067032763) (lf 16510140454) (lf 139105067032763) (lf 139105067032763)) (lf 8043555118842196099096))) (node (node (node (lf 9887797121271134789636) (lf 8043555122140730982430) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103366442524836) (lf 1044909887320129544) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967038151) (lf 135253084110868) (lf 14967038151) (lf 14967038151)) (node (lf 3359007) (lf 16779116648) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879251) (lf 9150512897748741242926) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 76968632680460) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 137455463481366) (lf 8523604055) (lf 8523604055)) (lf 3375457)) (node (node (lf 7010483411371519295630) (lf 725164211931660302) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 130851279847436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091565) (lf 7453376408669798318116) (lf 139104396091565) (lf 139104396091565)) (lf 8043483056850111528976)) (node (node (lf 163831125229611) (lf 111061479538730) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535523139599) (lf 8781541969884674048014) (lf 44535523139599) (lf 44535523139599)) (node (lf 1720445434923434078) (lf 137452241600554) (lf 1720445434923434078) (lf 1720445434923434078)) (lf 9298059816646293913624)))) (node (node (node (node (lf 4630683653) (lf 8043537106642709839900) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 137452242346054) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405532717199) (lf 82466190835732) (lf 131405532717199) (lf 131405532717199)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 1216014783430770703) (lf 8043618172535514284062) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 7231871349203642138632) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 16779231252) (lf 14564270233) (lf 14564270233)) (lf 3260715)) (node (node (lf 50031738724379) (lf 88520082333708) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 8560027917512914272268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 7305793443383040573466) (lf 1056849) (lf 1056849)) (lf 3342703)) (node (node (lf 1315079681179164676) (lf 108862456250388) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1663051) (lf 7305586271203111387150) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 891803990382428198) (lf 16040714415) (lf 16040714415)) (lf 7527172381168909221904))) (node (node (node (lf 9740061028098951421956) (lf 7379535384781250838556) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071953480082833550) (lf 2048161) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448521) (lf 90162772344852) (lf 14027448521) (lf 14027448521)) (node (lf 3244303) (lf 8781695123058330501190) (lf 3244303) (lf 3244303))) (node (node (lf 82209907429036952849055752) (lf 9298140884738121613342) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124059) (lf 107761266884616) (lf 4094124059) (lf 4094124059)) (node (lf 14698504347) (lf 882787994900447254) (lf 14698504347) (lf 14698504347)) (lf 3506497)) (node (node (lf 33537051025429) (lf 909815644542287880) (lf 33537051025429) (lf 33537051025429)) (node (lf 42336097181701) (lf 1044912086343565324) (lf 42336097181701) (lf 42336097181701)) (node (lf 2023663) (lf 130852219371546) (lf 2023663) (lf 2023663)) (lf 3375485)) (node (node (lf 11745435815) (lf 882794047985975322) (lf 11745435815) (lf 11745435815)) (node (lf 51132458688581) (lf 7231862345302922264590) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130743) (lf 111061815083046) (lf 16712130743) (lf 16712130743)) (lf 6641539518842936737816))) (node (node (node (lf 13624270987) (lf 9150566931048665137180) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 6124958618387998687240) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 108856349114388) (lf 51132995510293) (lf 51132995510293)) (node (lf 3490073) (lf 130855440597066) (lf 3490073) (lf 3490073))) (node (node (lf 10182836931263069331460) (lf 9150566937645734903848) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094009373) (lf 16509894664) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1126008768560676886) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 52228882915351) (lf 891801246301208588) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 1107994369380106252) (lf 179226167328839) (lf 179226167328839)) (node (lf 136905372803241) (lf 1062939679261016100) (lf 136905372803241) (lf 136905372803241)) (lf 6420151563962208682000)) (node (node (lf 97318121808009) (lf 91270269976614) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849485) (lf 1044913185855193102) (lf 121509793849485) (lf 121509793849485)) (node (lf 138555311210682) (lf 909834881834975274) (lf 138555311210682) (lf 138555311210682)) (lf 7379508360984463310872))) (node (node (node (lf 112711552868493) (lf 7600842271570151194654) (lf 112711552868493) (lf 112711552868493)) (node (lf 12617949348) (lf 137448080441352) (lf 12617949348) (lf 12617949348)) (node (lf 14430036119) (lf 1071965570347876372) (lf 14430036119) (lf 14430036119)) (node (lf 3195173) (lf 16510713964) (lf 3195173) (lf 3195173))) (node (node (lf 963870386419859607) (lf 7896107283534492270646) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 1071933684510261260) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 7305649328194964455450) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 8191210140627843072142) (lf 882794047180668942) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 16778362892) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554573168812) (lf 1107994370990719012) (lf 138554573168812) (lf 138554573168812)) (lf 7379409277394614468624)) (node (node (lf 24741897609229) (lf 344097) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534031) (lf 8560199055398266290190) (lf 52232104534031) (lf 52232104534031)) (node (lf 140204578889967) (lf 135253486813226) (lf 140204578889967) (lf 140204578889967)) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 1204363) (lf 7526983236581629083676) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 909834887673495620) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 127552879132686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1056895) (lf 137454523580458) (lf 1056895) (lf 1056895))) (node (node (lf 7527046280383705464964) (lf 7896017198347805163550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 84671522357256) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 135253486813204) (lf 5973401625) (lf 5973401625)) (node (lf 3162407) (lf 137455464202350) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346069) (lf 8855419042361449857082) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 675616912738271244) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 7231871359099246788634) (lf 17114587351) (lf 17114587351)) (lf 3228009)) (node (node (lf 270353) (lf 1071945231530573838) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 78068144308238) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 127554355527716) (lf 69826438094895) (lf 69826438094895)) (lf 7379454313390888255504))) (node (node (node (lf 11074117765) (lf 9297933718055750565916) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 137452510068769) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781587041621250719886) (lf 1062931982679457812) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3449251) (lf 129755526299716) (lf 3449251) (lf 3449251))) (node (node (lf 927828394321764490) (lf 7600959365160463040542) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639157) (lf 891787497708011528) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154291458074) (lf 1107970180795023382) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3506477)) (node (node (lf 1270064576834289691) (lf 1319041) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105535) (lf 747674506776330252) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 8560181047596826542106) (lf 1826977) (lf 1826977)) (lf 3506545)) (node (node (lf 98967590600869) (lf 16778534932) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459019851) (lf 1107967981234864142) (lf 181425459019851) (lf 181425459019851)) (node (lf 111225898279995991998988336) (lf 135251070631974) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 5829873772398985314328))) (node (node (node (lf 110512261177481) (lf 8855274910680699322396) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 6124949611188743929864) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1062939679260966932) (lf 14027432081) (lf 14027432081)) (node (lf 3457297) (lf 1108016363505303622) (lf 3457297) (lf 3457297))) (node (node (lf 7674638256168252850316) (lf 7896026211044618059816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 108860778528776) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869901) (lf 7305793441184017317910) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 10805641224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 137448349057036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630375) (lf 137455463514138) (lf 1630375) (lf 1630375)) (lf 3506557)) (node (node (lf 26940786663461) (lf 10805788698) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458639373) (lf 90169483231246) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 127554489745446) (lf 16577650871) (lf 16577650871)) (lf 8043492068447412797464))) (node (node (node (lf 24740957921293) (lf 7379454321087469649950) (lf 24740957921293) (lf 24740957921293)) (node (lf 483381) (lf 1107963582785634312) (lf 483381) (lf 483381)) (node (lf 1761367) (lf 16509124628) (lf 1761367) (lf 1761367)) (node (lf 3326235) (lf 137455463907402) (lf 3326235) (lf 3326235))) (node (node (lf 47830836387863) (lf 7379508373079091216430) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 7231763265011608305676) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 8781695096670051434518) (lf 14832738461) (lf 14832738461)) (lf 3359055)) (node (node (lf 52228882882575) (lf 10805673996) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 8707908114877520871436) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 7305793448880598712356) (lf 68727060930637) (lf 68727060930637)) (lf 8043465042451602014224)) (node (node (lf 8560081976655523119240) (lf 1044926383820439590) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886822541) (lf 137448483274766) (lf 130305886822541) (lf 130305886822541)) (node (lf 14020102025498287898684) (lf 137452107366442) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 8043618169236979400728)))) (node (node (node (node (lf 1409359877) (lf 8043492070646436053020) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 137452108128324) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 130851414065166) (lf 114912858267791) (lf 114912858267791)) (node (lf 2105599) (lf 15972810794) (lf 2105599) (lf 2105599))) (node (node (lf 1171471) (lf 7600878300367170224158) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 7231862342004387381256) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901657) (lf 15838576660) (lf 8120901657) (lf 8120901657)) (lf 3309863)) (node (node (lf 119307280507017) (lf 8855365006862502707272) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 8559982881516640485388) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 8781397861293667696666) (lf 17114587295) (lf 17114587295)) (lf 3244397)) (node (node (lf 1319057) (lf 88521021014036) (lf 1319057) (lf 1319057)) (node (lf 128107132035209) (lf 1044913185855012878) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114734831) (lf 130852890460196) (lf 17114734831) (lf 17114734831)) (lf 6715398548333900709904))) (node (node (node (lf 13745036271621) (lf 7600842270470639566876) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049777679) (lf 135255500791912) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 738675003700232212) (lf 5436465169) (lf 5436465169)) (node (lf 3178761) (lf 16510386244) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 8043699237328807100446) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 9127149576) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 7453223278585886048278) (lf 138003542139083) (lf 138003542139083)) (lf 3277107)) (node (node (lf 8043492070650799079562) (lf 725162012505718792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105533) (lf 8707610877302113878028) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 8707908122574102265882) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 1368103) (lf 909815645481811990) (lf 1368103) (lf 1368103)) (node (lf 119860593524939) (lf 7305604285601620901902) (lf 119860593524939) (lf 119860593524939)) (node (lf 9445818464107210014896) (lf 107763280150566) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 6862891440528599253016))) (node (node (node (lf 900812294115631236) (lf 8043681221830785957916) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703057) (lf 8559919828922833928200) (lf 7583703057) (lf 7583703057)) (node (lf 14698602709) (lf 137449959620628) (lf 14698602709) (lf 14698602709)) (node (lf 3277077) (lf 137455463874630) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 7822320299542938452008) (lf 1269907) (lf 1269907)) (node (lf 4094124085) (lf 1107996568134959112) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1107993270539550742) (lf 6241820701) (lf 6241820701)) (lf 3211591)) (node (node (lf 990879889489084556) (lf 88520081440780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561655931012) (lf 8781532961585907662860) (lf 116561655931012) (lf 116561655931012)) (node (lf 66528037642281) (lf 91270471270436) (lf 66528037642281) (lf 66528037642281)) (lf 3441023)) (node (node (lf 57727112241161) (lf 90170758348836) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 7305658328797149446158) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058410315055288) (lf 1108015261846175782) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7895963151853741735960))) (node (node (node (lf 42334217805837) (lf 6862963501421172195358) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074917) (lf 882780298318872584) (lf 4094074917) (lf 4094074917)) (node (lf 16577667287) (lf 1044942872669356052) (lf 16577667287) (lf 16577667287)) (node (lf 3473693) (lf 130857453863016) (lf 3473693) (lf 3473693))) (node (node (lf 1252047977422454807) (lf 7600959373956556062766) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091061) (lf 675616911396077580) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1126030758793560086) (lf 8523604059) (lf 8523604059)) (lf 3424599)) (node (node (lf 87421577519247) (lf 675618011645919246) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 1126027459587538956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 107763145932836) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 7379400270195359711248)) (node (node (lf 1342104577880981547) (lf 107762944606250) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8707854109071898132620) (lf 107761669537806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445872513899808129212) (lf 1071965570347876394) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 7822320290746845429784)))) (node (node (node (node (lf 2483134469) (lf 9371657643955939688476) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877965025444) (lf 1071965573770756166) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813078204559) (lf 16778379278) (lf 113813078204559) (lf 113813078204559)) (node (lf 3162371) (lf 2048042) (lf 3162371) (lf 3162371))) (node (node (lf 43433863667727) (lf 7600896314765679738910) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651826838) (lf 90169080578056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 137454926282772) (lf 14564368585) (lf 14564368585)) (lf 3162411)) (node (node (lf 1269787) (lf 9372026963314640552008) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 7231862344203410636812) (lf 499769) (lf 499769)) (node (lf 761937) (lf 10335109146) (lf 761937) (lf 761937)) (lf 3244399)) (node (node (lf 29139809902597) (lf 141298384551956) (lf 29139809902597) (lf 29139809902597)) (node (lf 8560262138234951729288) (lf 135249459838990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507191861423) (lf 16778559524) (lf 132507191861423) (lf 132507191861423)) (lf 7379508356586416799760))) (node (node (node (lf 40133852274697) (lf 6863008536317934354460) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 135255903445102) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 135250265194516) (lf 5436416017) (lf 5436416017)) (node (lf 3293453) (lf 8781560015069509140550) (lf 3293453) (lf 3293453))) (node (node (lf 82208726765350394861289480) (lf 8043744273325080887326) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 7453367386077380771848) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 7231871356900223533078) (lf 138003676356811) (lf 138003676356811)) (lf 3408193)) (node (node (lf 8043618172539877081226) (lf 88519813185544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445588753034933305504) (lf 882782497342308364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2023657) (lf 1126027460527063066) (lf 2023657) (lf 2023657)) (lf 3539321)) (node (node (lf 161631833489447) (lf 738678859909857306) (lf 161631833489447) (lf 161631833489447)) (node (lf 119860593516682) (lf 1125984578767634446) (lf 119860593516682) (lf 119860593516682)) (node (lf 17114800375) (lf 8781541983078813581350) (lf 17114800375) (lf 17114800375)) (lf 8043483061248158040088))) (node (node (node (lf 10403029131) (lf 8043735265026314502172) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 639585915219591176) (lf 16174686383) (lf 16174686383)) (node (lf 14631469202) (lf 11140382740) (lf 14631469202) (lf 14631469202)) (node (lf 3408153) (lf 8781713139655863271498) (lf 3408153) (lf 3408153))) (node (node (lf 46732801155093) (lf 9298059825442386935848) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 130851011411976) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 8781541974282720559126) (lf 14832853205) (lf 14832853205)) (lf 3424585)) (node (node (lf 1302559) (lf 1157515273583230988) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 8707754992490189996044) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175145129) (lf 891802890870800420) (lf 16175145129) (lf 16175145129)) (lf 5756068777307456864272)) (node (node (lf 101716168335525) (lf 1044925284308811812) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 882783596853936142) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654890217690) (lf 16778575910) (lf 139654890217690) (lf 139654890217690)) (lf 7600842268271616311320))) (node (node (node (lf 95117487743115) (lf 6715398556030482104350) (lf 95117487743115) (lf 95117487743115)) (node (lf 103366442524836) (lf 1071931485487005704) (lf 103366442524836) (lf 103366442524836)) (node (lf 16577716439) (lf 137452107366420) (lf 16577716439) (lf 16577716439)) (node (lf 3490079) (lf 137455464153192) (lf 3490079) (lf 3490079))) (node (node (lf 819742003801809042) (lf 7896026217641687826484) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341815) (lf 882782497342128140) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 6125057707475405668378) (lf 8523604047) (lf 8523604047)) (lf 3408225)) (node (node (lf 8191075032088930599054) (lf 738678859104550926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 1108016359612989452) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057627309) (lf 8707755005684329529380) (lf 132507057627309) (lf 132507057627309)) (lf 6346391609265000529936)) (node (node (lf 1417261) (lf 129753177489450) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 108861181181966) (lf 52232104534087) (lf 52232104534087)) (node (lf 1720445434923434046) (lf 1044946171204288554) (lf 1720445434923434046) (lf 1720445434923434046)) (lf 7896134288639582126104)))) (node (node (node (node (lf 4630814725) (lf 6420241642551826022428) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 1044946175029739594) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 882787994900283412) (lf 131405532684431) (lf 131405532684431)) (node (lf 3293443) (lf 1107994373138202692) (lf 3293443) (lf 3293443))) (node (node (lf 96216999387275) (lf 8855274911780210950174) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639541) (lf 8781397851398063046664) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 6051225692985136201750) (lf 16711884953) (lf 16711884953)) (lf 3309867)) (node (node (lf 50031738740763) (lf 88520216551438) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 8781388846397831544844) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 8560172040397571784730) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408241)) (node (node (lf 1315079681447600132) (lf 111061479538708) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 50033081294923) (lf 7453160223793056235534) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773255855) (lf 909818389160345638) (lf 140203773255855) (lf 140203773255855)) (lf 7600959357463881646096))) (node (node (node (lf 9740205143287027277828) (lf 7527109337371195686940) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071961176731410574) (lf 2105594) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 882795691481792532) (lf 16174948559) (lf 16174948559)) (node (lf 3293455) (lf 127556637229126) (lf 3293455) (lf 3293455))) (node (node (lf 79724190736521) (lf 9371927861033094037534) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341803) (lf 1107993269600026632) (lf 4228341803) (lf 4228341803)) (node (lf 16846119067) (lf 1044917583901704214) (lf 16846119067) (lf 16846119067)) (lf 3522881)) (node (node (lf 51129237069845) (lf 1044923633363648520) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953868503918762827780) (lf 1062926485121482764) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1958087) (lf 1108016360552513562) (lf 1958087) (lf 1958087)) (lf 3391869)) (node (node (lf 12282306727) (lf 891801247240732698) (lf 12282306727) (lf 12282306727)) (node (lf 59928551710789) (lf 7305649321597894688782) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905775308983) (lf 1107996570148225062) (lf 136905775308983) (lf 136905775308983)) (lf 6862900447727854010392))) (node (node (node (lf 13624369291) (lf 9298140883638609985564) (lf 13624369291) (lf 13624369291)) (node (lf 11879653521) (lf 639585916695986184) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122708) (lf 111055640805396) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 3522841) (lf 1108016363773739082) (lf 3522841) (lf 3522841))) (node (node (lf 10182981059645284720644) (lf 7527055302971760164908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107757) (lf 16778330120) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 8560199059796312801302) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 34636696870927) (lf 909815644810723340) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 8560199054298754662412) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 1071946878649974820) (lf 132506789159081) (lf 132506789159081)) (lf 7379382255796850196496)) (node (node (lf 101716168319113) (lf 141298384584742) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 1062927584633110542) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654822838458) (lf 1044942872669356074) (lf 139654822838458) (lf 139654822838458)) (lf 7896017195049270280216))) (node (node (node (lf 112710479093893) (lf 8043564129339985739806) (lf 112710479093893) (lf 112710479093893)) (node (lf 103366442524836) (lf 5682272789415183171592) (lf 103366442524836) (lf 103366442524836)) (node (lf 16577650839) (lf 13288128532) (lf 16577650839) (lf 16577650839)) (node (lf 3227941) (lf 16779149420) (lf 3227941) (lf 3227941))) (node (node (lf 963870386419851410) (lf 7896134305132256542774) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 9395404812) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 8781388854094412939290) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 1318945) (lf 891801246435426318) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 137455463399436) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957301805228) (lf 8781559996377811468324) (lf 131957301805228) (lf 131957301805228)) (lf 7526983229984559317008)) (node (node (lf 59926403964965) (lf 1318954) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 8781559984283183562766) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204578824415) (lf 1062977062656868394) (lf 140204578824415) (lf 140204578824415)) (lf 6641539521041959993372))))))
set_option maxRecDepth 524288 in
private def p24987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16be30a85ae822b063408a4113831a044a2f8c6110be1174e30985d28c0b183c30245d18c2617422e7c6130b9d05de0c4817682f706240bd46038c1e180a300c60f0c0117be30885ee8bdb18442f6412989ba04a2349c7330d253c5e2f085dc8d7f0c7428f8f170d7d3e7618e86c10d7d3ce602a80bf010d10b6065816f1e71109e117822b1b39090e2168525084d08f611e832304853e6e74b867c8c3b18740004f99803e0d0a35cc0210d7118fe379863e9ea7007c7a94f83819e3e0a7cbc3d907653e560e781b691bb007c1a248d191ba15344684f9386ba3e4674b86989f1f0d742c58f8d8e2e1b42776ceed03713e1e7c386d08e2f1cac38b4f8b8d121b127c4c1b90c3f000430f868e9f0f1cac38b858c9f0b0b242ec4f83897a11627c0c4bd076d3dfe065816f01fd3df61ae86cf80021b3c39d86188e2b1cec38a4f7b9db606e2488c3c3040624427bcc28103713dde1b683409de707640d449119de607ca3c9c7930f46025c3bf490f8126025443f48ef86c20d322c2c8ef12221614487479f90f61e7a7bac1591d6f027431ec0011d6e18f2280c25b018d0e5e2808604872b0e5429683969ee7110c26c85328b5318342d44f718896031a7b7c4e10bd905560c581549edb096c10d4f5585c21792378c0251ea919e62498505087a14ca253c169094e1bc433c4f6b83060b74033814a9dcb000477281208c8f0a94247851f0c8e04227b4c05907613d9e24a81128d231a440db4f658a8e0792151c2a303a53d8e1ec8059010919ae06a84cf0cd5243639386498dfe192245fc24f087202e2452c47d01f12186012837d069919c637f8670909b0df40284817914a2184426811f102d229645f88a50236243274ac0cd1d2918b631686789deb3bd42d548bf823a046445f4f6186fa0132397c2e109aa178c39785c89e93016c7a44741830a13540698f568d2b1c9434a466b830a19aa35cc0cb1e41196639986588d471ae418e46438d461d043214f5f830a043405e8f5d8cb21ccc3224f5b8306046c2788f159e2a052232ec6ff0cb93d6602e80089eaf0b840a5474d8a3e191e32c87330df118a631486468de318b437846758e9a19d2335c10d0cd6052a7aac38d06993d4e1a28f3b9e760672325c62d0c953d461a08f3b033519ae33587410cad1c8e31487229e9f008410f4f4d832209fa7a5c1e103513d2606580089e8f01640044f4580be00227a1c35b06863d0636186cc9e7f093c21c85aa8bcf0b6c2f345cd85c213542e685e70e5f1cbc39fc7410e7d1a1600f83450d961a140cf4f3d9dce06da79dc6830d931bcc3644a3f83d6151c1cc4327864e28fa32fc62d0cbd3ce602d81369e6f05bc0974ed98d0e18be39c862e864f184430785d7097e0c9a348c6911db20d6a79ac0cf00b60022799c60f0a1614ca095c309025605ea413c55d0ba50b7e16f82d505a2209a16fc82105be212a793c4431e4d3cc602b80869e5f0bb413c4f2d8a3e17e43a586f482530bb40c5812902a13cae02b80cf00113c363098f0c8f77025404987ba9e53094410d4f27868e0e4a790c057001104ce0d08274826304cc0038130914f10f427f8f21114e14cc1d48f25892e0d42791c34709be0fb22dac6150b693c8626b84d906a1264e4c98991066d3c7e3e180910fad1ade35b831c9e3716942c548a7887a3c6c299487b914e0254049887a914f229c04888ee9e3b125424d84548d6b1ad418e4f1b86f2109278cc28518b13c5e31687008e6308e42a0823e8c4f189c3984f158a3e19ac3a086f68dfb1d04351462b8c561bf428f4f13868e1192372c6ff0dc91ad635a874b8e9a1d2a328c73b0ca13c462ac81ec8cc31cac3304f0f863e09e2786c5610ba5255e4ab8955066d09de0d082eb04ed04460c681109e170d1c1cd4f0980f20022783c3fb06b1265e4ca8997066d3c1615a81aa9e0706240c687b893bf27744ef83369e03177430884e50be13abe1d18eaf03e505d60c4830902e918ee31d873b0db53bfe29e8b409dfb02743458efb8e5618f277cc53f0a86384277bc7410cd53bd618e87230e4a1aea373c74d0dcd1c3639c870c9de73abc1d24ef1844a3ad434c81f08ca71c643294eef80420fc2776ced306b11b4e37986d29dd73ae41d3461b8c360002774c22503e93b9e33d86869d8b005476280011dcb3adc33046a180aa3af2312c6250d413b8e34f86218002187e310861e9dc30e9c76fceaf03e93aa675483589dbb18943484edb8d220d7476cc6250da93b5e39d863a9dab11f407f4ed38da61bcc3474ed1804a002236ec72b0db93b3e00f819e8d0b18943424ecd80520f641a84ecb833e3b2633d86969d8f04ec00a80749d3f000474f819e8c9b1ce43264ec582760492761c22703e13b0611781b89d7f0db41ac4ebd80520022193c6110c1e0c9c2ec4ebb82760054070467b8e7219ea319c7390c651abe38c86ae9d73000436e8eb78e56186a75ac68903693ace00f819a9d631b7c1d34eaf8d3e1b7e37986de9d5b0e9c755c35d1d533a5c36d4ea7874a0d1436c86c38e721b0a752c055017e02a2751c19d1d43000474fc67b0e72185a74ec01b040e0f0c09d8074865f01540044327865e0c9c1644e9b83723a6674781f49d2f1cec367469b8e561a6a74ac47d08b13a4e1138e8b1d2306e4747c6990d131cec3444e8d87f20d72745c22703e9) (q (ReplayFast.packedGroup 6 0x422e09d892ca1130764025508786ce014a842c2cb02591fde0c7818901491f160c78189031a1fdc3b280930f89420e2be857f05de13942f64257887e165c12b85b2a1030db42aa83590da61c22222c5810afa11142d9507f892241f62828336a0f712ec1da5079877e0e8a817c285205d41de02a80bf00423ce404282f185e2054283ac05d076916f62de8fe49e1b033423f8454856f0adc786507389aa41c639f85e4853f0a7c2e4506f87ae0eca24fc49f02253f4e25d83b5000e115a7e8c3e71fa13f1626c84df08ad096e045808504b603227d6c5ad0afd0c9e1938fac9ee70c9c7e24f3f864e3f4a162c3270589229e1938f728cf30c9c33c4533864e229a19bc3270a6509f6193833684f709f4194827a81eb03d479f506d87720fcc1d9506ba09a22f2834c11b10953cee79d8342a0cf15547d1856ea0cb105c1db506389f60c147965061860a17ea82fc53b0475417640680e50f691eb640080e70f59416e42988af0232240a43ac0cf097e04ba437c7fb10ea04744375059812602447df5057817e013282ac0211e55414e013832ea0a3218c46380e70f91413e0e281b4a09b242c08c885ea097009c79550498e1a1b6279cc0211e71411e0fb856ea08b007c1a050438c4e1af2820c1cb0d213f067e0809c9f2f01647cb503f842e020a81ec3fb1d533aa41d14f15804607640284ef380463bca0c1c18305ba01bc78a503b8342085a76fcedf074540e60e681b49ea3007c7a849138a9e244a7dfcfbf074540b681685a6a06f056404e5035838a3aca819c1cd036d40c611781b48d771cfc35d4eb19d621a7a817c61f036d3e467c881f0a05b1c8c3a8502b80b20f7c1d9502986da0d04813cf4106b1409617084d50e8e17920a9c4e305ce054a811c02b06994086178821a8093012415a8114a03f12fc06784568d9f1b3c1ac501d87f20e8a80dc73f0d6d3fce38b86dd0d360ffc1158ff303e140661df8345074a116c80bc4a108ad405677181f2a02704ec03a90118c6a186a807c45b08a9403622d8452a017119c804c4bf019e11627d1c1f71f45048e30e86630245401e15882a702f603da802c5df0bb2136c7f350039dc607c20d2c1c50349400624d81129fff09742d84ffd83ee3e8c0db4ffb82ae03ca35ac6b50bf53fe61b98f5a9fef0abc0f54501888e14027fac20300e53efe7df86e09fe70e8c2b5858a9fe3189438e4fb7871a3eda7f7c45b08ad3fb6009861a9fd71abc30e408d811a004c0078c3e811b2a3c00e8a6a811302340018088861f17742ec830f072d3fa62ef85d705d217c27f3c2ef0be13f9615685ce9fc70fec397429988ae114c0028467069e0d9c1ad429585320c8414a472f8e5e0d627f0c4a30d7d3f7e2f085f30bad060627881809fbb116c7edcfa706893f662508fd788ce11627eac0cd08b13f367e684569fa712ac259853298a3006c6284fd180520d327e7c5dd0be20c7c3024fcd800a0d427e5cfa706813f26007861c9f8f16942aa4fc5825e062c0a685329f87173c2b14fc18c7e1a7a31cc6390d953efe31281f09f7b00941be834e9f770a9435f4f1f83963c7a7dcc22b03e13ede012834e86ab0fe41aa4fb5802218827d9c67706393ec60ab80ac9f5f08940dc4e919d2207c27d6c029069e0d3424884df0a653eae76481f09f53007c0088a9c9f4f1b0c0004fa5844a07c27d0c02b03ee3e847d1c1c503513e861dc856b069a0d9c2aa4eab87f63aac1d14f9f8206003c078c0f10ca618727c0c00f0c310b1616282c7066d3dc627482f502a90f961f28350834b09b40d24f6f801e18827adc3bf00260d027abc1ff1eab074478fc01103353af617985f0909b02c4006861b0c6a01ca413c0571d791eee172821a8e7718ac3a946a98d52185a39cc02b06a11cce01581ac8e5f0e8c395c36707720d32392c60f1d2e0d6a38cc3c307451c3e1fd835c8e0b169c253c7230de906060c084a68e0718243974647830a191a2e6c6090b9919ae2658f5a8917122c33547018f763c7a37fc05f1f011bce012884c8d8318247aa45e78c16179a359c1831ead184e30988268b97182c2e54149830605220a3c183028d05160c181448297060c0a545f98c0e17e22fdc6070bf517d630385f48bef181c2fb40b7830e02da2e4c60b0b9102f60c380bc8173061c05c45ab8c1a16aa086c185021904260c281088217061408545e38c12178a2f2c6090bc9169e30685a68ce71b0433946778dfe19da30cc6b30c31199e35986668c731acc31c46658de6199232ac6f30ca918de37986368dd31c9437446e38e4a1b8a354c7250d511a9639286a48ddf1ccc37746eb8e661baa36bc7330dad198e38c86628c9f1c6432746fb8e561c3a31ac72b0c691be639d87048c631cec31846f78e721c0a28fc7010a3d1bd637d851e8d7b1be428f46bb8dee147a311c6f50a3d0c7635e831c8c2f1aec18e40018c2e000230cc6230001183e30c800082d306040b4416b830205aa05dc187017505b60c0816c872f183c1cb46118c223dba280c18f0a013d9e0c78f709ec700a47b14f3f831a3d9a793c02b069d22fe0c388be9e47183479f4615892e3c9a095c1890255110e2218f2284ef0abc13b40c5831e0312064c18f019105460c58150818f063c063414f8316053a0a9c18b02a505f60c4817c82f306240bc45b38c2a16ca2d8c6150b61) (ReplayFast.packedGroup 6 0x10dc396c10d0d7b04ec05e45f78312183430588b921a222ea13bc18b065a14ac13b85f110bd09d601a824b04ea04322f0c02d073109de0c4818b101e0bec3e382d50bc22174152848f1e2e09da14fc6270b9509de304818b031e1dd40c4817f0a6209dc2a585cb0e5a1cdc3a58f9d0492091412788251062216c7ff85950b0617dc40b4277946a18240c5818f0eea05fc29883350b6a28c442d824f0a9e15a47ce881d104a1cdc14f8277106917862f087c70a5e0ccc35e85db0ba628d40c5818f0eea062486e885b0ace15a482d88251dde252c01b8035109e158440e4eef831e14c4295818d1e9e15841c68eef00953d3e0c7832d066a0634029804d03c23d3a86ec18b031e1dd40c690d10ab62074377c053006a252a35ec5e10a4e0c9435e86018bba180235ec1890316203c3e3818d0b7616e441d80fd01ca0b0c4d5446b8d7a1bbc23550db831e06243bd824f113d21260c4818b1142046c42450698312062c83447bf831e06243bd8439085e227c2c988968f5f06240c5818d0f5e046c3df50d9917e04ec08450d790ba046445d50d58232135445e47c78312062c0c687c702321eda869c60b20870a9424790430b95434629883350aba16d2867c0bb0c52185a7d9c0e505363ecc0b65069a0d2228a06dc01d01b60d1281fc335065a062c0c7903e89bb1374178419b83fa066a866c49b0229432e115858aa193005c00f83cca18f0acc2e950c587ae0ed2861c409076d18ee1ff822f0c753b2e76581f2a18305640764fc19f8207d27aac3b508760eda37cc37303a23d542aa867d8df219f285fc43f0b6542560099094a0ff0ffc7754f37800a000c79b43e580520f921d8c3d907613b9e21d8fc508b241fc22b468188c20d3a0cfc1fd1d76067c3278680941b008419749a9a0de13fc1da499b831e062c19685310a560cd41f58089118a085a473c005010923160c7818b004e0212452c04d00460792441c18f031a0084026482b831206343e180e911611fd636983588fe7063c0c480a68fdf14bc0c78531031a012c029802507211f960c78189082e029a3d8c36700991e8625d89ca8f2f3b9c0cd476f83963d42375c18f0312062c00286eb01091d7e4df836f12611bae1d480a68ceb06240c5832d064a19d2359c36f028919d60678875210919a60c4818d019a22922eac28513c505ae4f9836f126d0516297818f031614ac0c68797028a1dbc3af816b01aa1e8213ac6590d4505ae1998967065a0c9419a802713260084496800b0f2e266c0b581cb132e074429d89a082d70cb41998335064a05ac4c9414592ce008413a892d028a00d41968333004e0cd419289930f2e266c005816b831e062c0008fcb0cf60ee4415819a828b1e5c13a800b031606343d8816b099e09d40a2818d03121f040c587b1023604643f287f30cd217543f787f50e8e19c43594669831a062c3d881890f82051408b81190fca0cb419282cc8a331d2c2fc4145831a062c3d882750f2e002c0b584cf028905ae85d899a828b09d40c6818b0f62051433786290cda1bac3348675131e06243e080050006002c22f85130a32220c0b583150171220e0c4818b025e12f44cf84a1031a1f040498eea8fdf17543fa827f85c2178a13ac2750f2e259c013818d03161ec4297852b04fe036c23287ee8fbb18bc000427f86660cb40c6827f0fb920ae0fb8088851b14bc29385450a8e120213ac96700421e5c0028189031a09d449c8103006a26b407c80f705020a342338939020626b44f0869108fa2812146c18d031203dc1468a0c84eb259c0018005004e008413a800b031e062c30c80011f961b2c33d83b90686022406b81f7033d09d6199818f0312062c19a818d1266040c01a89a901ee09d4402881b03c606ec05290bf105509d60c681891266040c4d480f7006a0ccc0c7833501a609d4462888303c606ec05288e7217f02444bb427586660cb413a50bd831e06340e2803500a624a279dc0d501a63cea85dcfa706851e8623287a08f2f00140018333031e06240c58335031a00ac0128029129e24a43cb876f100a1ec4081803512a2206c07b81e30376029485f882a8f2f009401489290f2e071485d4797804a00a4494894f005600140018333031e06241968335031a42f408180d312a203dc13a8797110623140f181bb014a239c85fc091129942f6014802b217d42ee014802b217642f485fc94f064a0cd4199832d12ae063413a82710fb942f64a78333031e0cb4069803504ea1e5a85dc94f06660cb40c687cd01a609d446250b986e60db449d4783804e084c0d6412d80b605bc21680cb025a13740aa421d8f0603943b2421984320cac10e50b787f63df285ac0510096124c22583369d7f100475f4f5d849e10e42d442a9854a123c0858f5d0175094e1548253037607aa859c50f02f942c6108820d04f942be02e8417076542b684e85b3089a013a855c10301b942a63688358a14f008c85382b10355429e0258f671e2942960158351076a408c24b84ff09ae10f419b48a789fa229a851c5a50add42861e08340a13f06b415781a88ccf199c370509d889216ca84dc2ef0889426601181d9212f06a417581aaa12b0dbc1a045f38be6177a849c1030085424625d8458914f124c453508f87fe0e9a156c2ad0ba518ee1d3863b013942364d4892f2113063c0c680232111))) (q (q (ReplayFast.packedGroup 6 0x58c08f811d031614c419a85b110be205416a86090b06063c3b4818d0f4e05fc28a842f086e202440282770b2e087c40b87fd10260bf412282a50d6903f60b1818f031205fc0c5832d0a6214ac19a87af01fa200c3bd81b303a6212415283150a2a10e4217889f112e16c413b85970be2160c40b887920d20c0c12282e10d690c560b187af03a6212424782a5036606240c580fd1006132c0c7877b02fe14c419a85b5102e13bc315851f0ea6192c32f85c90b62160c2fd8315106a17f4449803510ba21922e4c1630f5e074c424848f02fe06240c580fd1006132c0d985b5102e13bc31587350ea60a942e585c90b0617d22e4c18901fa058c3d7818b1006074c424848f0366132c0bf85b5102e13bc44f862b065a14ac2f890690bb640942d28a388b6b058c3d781d31092123c15281b30312062c07e8803099605fc2da862b0e6a17222fec65f0c961cb22dac163031203f427688970b32159a20ac18906be1054449854d143d15a6196852b05b5159e293832d0a560c942b0c60305b717c42ee42778a620cd42c985b08367062407e832d0a5618240d9421f8a620cd42ad85b483a714bc19985d30a6e173a0d9c5f1114503f6196852b0be206cc0c7818b02c6046c3b681d3108e10e40c480fd102e181c27887af02fe41a42ed84c9146a28e42b485670b4a208441f8a31043e410c424421f831e062c3b68eef129600dc01a883d0ac220620d9c18f0316058c08d876d03a6211c21c824f031203f440b8607036613c43d7852f066605fc196852b0b0617ec3a887530e4616a42a585df0bde41a4264862b091e174c42441d38312062c07e88170366063c0b1811b0eda13c43d78531066a06342d885b50b06152c42f85fb0bb61d3c31381d3109243442ad86ef1031074e152848f0b9503f60c7818b02c6046c3b681890a620cd407e88470b621cec2c98829015602444c685fd131503f60b1811b03160cb429580fd1092074c0b187af091e0a940c7818b02361db421c824f0c1a06cc278817f065a14ac19a90d30d7e153c40c85f120d20b7c16d903b106503f60c5811b0f5e06240c685bb0b7220dc07e80e51361074e26485f1109506ce0c7818b02c6046c3b687af03120c54182815f02b60c0417f8817105220dc39d85bb108e212421c82a9006a00bc31088190d1e217c0dd81b31e2e27b42fe860082c706240c58277113a058c48381d3060a0c0440b873b11d9074e0c58277108a062444e8531066a058c48385b110be413417084d50b0606343f381d31212123c152821f031e1e6c0bf865b102e13ec2fd87530eaa18ac7ce842f048a24142cb88ec8cb714c419a85b1031e1e6c0c4889d02fe1cec2c988ed120a091427c842f0d7d191e27d906082c7063413b87e703a6242410f818b108a063c3cd8189113a05fc196852b05461a52084c1630872093c35f831d027e050c324865d117e05640844163849e058a151c24f091e0a9417082a302c7058c0b0815d063a192432e90d885470b8426a8439049e123c15286bf0a3e057c0ad864b117e04ec32341d3843e09dc0c687e7031621140c7879b03122274297817f065a14ac0e982a10536232447d90d10b76241c40b84390be20adc826890109aa1234831421f84ee062444e818b065a14ac304869483a709dc44486bd054606343f3818b108a063c3cd8189113a14bc199817f065a14ac19a831d0d6e1a8c324851b0e7e1a4c480865b119200d42f885d3209a152c2ad84d50d82074c4838191087215a405e88e300c6087a32dc27711121af4151865a9113062444e818b060a0bfc40b85bb11f51af60c58277108a062444e832d0a560b8434ac5f12099196e0c687e7031621140c7879b0a5e05fc18e851b056e240228dc65d0c92123441a42a3831e1e6c125824f119243444834277831e06240bf818b0f8e09dc08c82d30f0a0a8c289851b090e123424788b7115622ec27b85b9102e17dc3228f9d0496093c435885d11711916297818905420adc43545f78eaa17e22dcc52f066616e42e744f78312062c17b82fd112216ec40b42a3831209dc08c818f0f0a0b4c3e3833302fe062c19684f710d600d412582a10bee205c48788b90c1a10e413a82f7112216ec45d854f0cb63d7c05e80d30c8a22243498f4d0545196e150824b006a06240c5832d066a018c033813b10de043410f865b03221a5415142758542092c01a831d04ea192435e490f831e06243c2817f0a620cd42d885930e7622cc055887f085e243c17c891f219d17de3e382a1031e062408c8785049600d4169817f0a620cd430382fd04ea3e7418e813b0eaa192405e8515087217ec45c85830b6113de0c482770232063c3c287c702fe062c196852b0bee13dc189829b054a224445d90d1117210e42dd88170e0616fc45b84f50bf21d4c31585f121a91c0e2978fe48b7714bc2dd8fe489ef09dc08c8189031613dc17b82fd1122205c42f88bd0e06180629383250c011c0e0c485bb0e0622ea78bc335064a08ea42fc32d0a5617c239dc531066a16542d844f784ee04642fb818f03121e140bf818b065a14c4295833510be0914127887f117216c442e85830b2e165445588b3102e177c21b84f70bde17ec86a873a90bf09dc08c817f0bee0b4c7ce8749065a14ac2f8827705a604640c490d50bc622f242ec531066a157c2da4835806e) (ReplayFast.packedGroup 6 0x435436087430e8a1d2432c862904a604342fe810b027603442178f75016d094e2f880d3023206240c787850f8e052c0af8109062603f42b2820921aa196c36087470a3622ac3a2872305f221fc17b8891005a00d443582530a96157c7918694841317c406987c70232052c0af810909ee189c247818903160bf440b82f910fe0bdc44882c1031e1e1416980fd0aca149c0bf853104ea1a5421c820910de15e4457806909a60a8c39386490dca18ac05c83cb07fa023c1ce88b30b3e10a2151c18f03121e1421c8335064a16ac2da854f0b0621ac0dd823a841310e403382090d4e1bf4324871f017a16ac01680350a96094c43542758312063c3c2818b0ae615d4457808900d2256a0afc18f031217c406981190f0a03f40c5860d0c121a5445e85730aea22bc04480691239052e0c781890be2034c08c8785049e1a54122859110fd04260c485f101a6046416987c702fe062c0848513090e123c24688b70c4e22ac2dc8645102e050e7ce85f6821306242f880d302321f1c07e85650316042414d82a51122189c2dd8817027e196c86a86c10e7a1d2c2fc84f5116e16fc381413f865a14ac09ec5df0bd904260c781890be2034c08c878505a61f1c07e85650a5e05fc0c585310c2e3e7435b831d0d4a1b8c39187491dee197428d88ab027a09d408481430d7e4354269813f099e416c08688b50ae600b41a386950736152c35a41438be2034c08c818911560b4c07e85650a22052c2d386950286063c0c485f101a604643c282d30f8e03f42b2818b0aea15cc43788af00ce082c7b583cd21923cea0a5c08f031217c406981190a4e14c42c1840311660d84215410982fe034c16986b7027a3e743a486170c52063c0c485f102321e1407e85650316042405c851100ce01a4437905b0af2050e2f2865a827b063c0c485f101a604643c282d301fa15940c584350872416c34a857320e6196a084c6170d7e18a40a180b881a706343f382a30c4e123c305814b027a063c3cd8189113a17c40bf80d3120e093c21c810902be056c18082ff055223b4303802d006a00dc46489010ab2094a069c189113a17c4293818b0a620cd419280d3060a0c0440b88ed0b2a16cc0a0c5370c09034e0c687e70546189c247860b029604f40c7879b01fa15940bf818b0a620cd415b854b0b66034c7ce81410e92238c0338967011215cc32d84d50bc9034e0c687e70546189c247860b027a063c3cd8189113a17c407e856502fe062c124824511c623b406985770b2a196c481881709aa179421a84fb0d750ade30585650b9a172c48587370aea3e7412488e28547052c09e818f0f3606343f385f101fa1594297833302fe222449385d30a961ad448386130ab623240298035128d052e0c687e7054a189c14d86070a5e16f20a0c0d30cb613540c7879b0312227407e85650a4e14c40a089070aee240c21a8069029618a437180b90796023c0488093073a23b448285970851052e0c7879b01fa034c32d8141120e15dc4818069031a1f9c199832d0cde1d0413c88f882831354304813d031e1e6c0c687e7031222742f880fd0aca14bc199817f03160a8c21c86270ba622242a58f230e4e1ca439186491f3a1a4c14d88c90c0e0adc2dd8901102e123427d86f481a704f40c7879b031a1f9c07e85750af2241c481806909a60504337814b05b2034c47c42d986660cb413c4141831e1e6c21c824f01fa159429385310c521b8c39188bf0796169c04783ff073a160c2148904827b17c407e831706320b740a082d9027a0b8447188f9121615d448386bd031e1e6c21c818d0fce03f42b2852f017a3d7c324848f0e4e189c2d5854b218d1af647188f9031e1e6c0c687e706660cd40168035006e232448081a11e211ad612784391de91a8e0c5818f0eea21142f880fd0492093c41285750d29129e21c84a71e451a560c4818b10b6046445c4693806a0a8405e81411f39189e2f886271211196e2f88189031641aa313c1890316435a303c5f10312062c47d888b023620da300c059076917ee2ef85f58a4e0c942a285410c0917c60c4818b0262271a2f7c47b08b1107620e83b68b930cd419287308b2314c419a83250b22417c2d945b5849e169a2d8c24f08721c122b4c48f1f75159e02c83df076903f62b480fd0312062c09889ca8ac3062c0c78f630a5e14c40c687e520ae012c0f08390862b26f429785310ebe0e4c0a2421f9d720e8a0d9c3fb044a3efa0b1c3ff04563efa07ec52f0666063c0c4817f03160cb4295818d02c603f408f811d0f4e1da40d988110c1a093c21c821f062a160c2b088170bbe0bf42f785fb102a1d443a584c90e46188c2d4848f0a96174c409456182c603f408f811d062a062c0c781890ed214f42cd85990ffa02ac404809513150c5610f818b02c603f408f818f031204743b481b3102210e4306818d0f4e14bc199832d0a5617c42b388150bba205c2648a3514720bf42d282771462123c29b85cf102509de0bf8f2c843f058c0c581890a4e0cb4295832509de205c2b080fd02c6047c08e8189031613bc40b84ed0b3220220d9c16301fa047408f8189031614c419a85b1036613bc27688170b2620220d9c16301fa047c08e821f036606240c5885f102a0b54264860902fe18ac3a385e2843f06240c6818b0f4e12342478805043e204a0d9c0fd0312)) (q (ReplayFast.packedGroup 6 0x11941a3883c8267063c0c5876d0a5e14c401680371e1620f205ac18f031602cc2f8811902361db408588470872093c27880b70f5e0a94247860b01fa1594297833302fe14c419a8141094e147c40c854b0a9a192c41e80b5005a28fa05ac0b50175042e0c580b30be2046408d84f1016e1ebc247860b01fa15940bf815f0216206409e851f0dea18ac32586e30e8e04cc410815b027e20fa099c15f03161594199832d0aea41a42f381331065056e0c7818b0eda14bc298824900d602f41e6802d006e0ce441e855f073504fe0af8565031615dc2b982df0bca41a209ec0b30be2046408d818b021620640c7876d016e1ebc152860b01fa062421a842f086e20fc420883d0aee157c410813f0492205c182813c821703f42f880b3016e1ebc152848f0c16046c0c5818f0eda05fc3d784f102be050421a883f0ae641a42bb82df006a092c2b2813d0bca056c3a186590215057e0c584c9098e41a42b9883e828300d412580b50a3e192c05d413d831e062c3b6856502fe145c21a883f0aee15cc16f90691f3a1d242f24119816e17c405987af054a03f4297818f0312062c295877b100604644328035028204f421a8439112a227c2bb857310de176c16e806712d6122c1f38465113105060c4811910ca063c3bd80b7016617c407e8527064a050421a84390f7e225444f86030ae617720a0c7af0312063c3bd80350496062c40184cb054a123c30585650a4e05fc19285fd0e52147c27688970296227c09f85930281052e2a78f22823306240c7877b0be203f40c58531066a046486d8249048a21bc43c8577112a10d409e85570b2a16ca08cc0b30312062c40184cb031e1dec05b85f10f5e0a94247860b01fa15940bf8119102e13bc0a5889302be04f421a8439085e225444f88970aee15cc12b886f20d221e416e85e50606406a09ec5f1016606240c5881709de200c26580b70f5e123c30580fd0aca05fc196852b0c561d1c360813d20d1057e0c4818f0ef605fc2a5855f02bd052e01b84370bfa147a08cc0b30312062c40184cb031e1dec05b85f10f5e0a94247860b01fa15940bf81190296152c2ab815f894e227a0a5c1890316200c0c7877b0a5e05fc29883350296227c2d9813f0b061efc2ca88970c46147c43c86e70c96197c2fe8095080e20d401683530732224a0a5c5650a4e0ccc0bf8335064a10e42d8851f0b0617f4302802d0a8a07aa08cc1890be202cc3d780b701fa159429383250a2a129427684eb112e226c08c813f113e052c0aec5c10c09052e0c4818b1006063c3bd82a5091e14bc2988583082a16d439387290a3617f42f08892827f14c419a85930b6504660c485150aca152c08c85ab0aae227a08cc54b0f5e0a94247829f0e41042629a8604816f17c405980b7023a062408d81d3114102de05985f103a602da069c0191fb502de0c4818b1092047c40940b38be214bc199818f031602dc422877501a6092c127881d0d2a02cc3098626816703f405b80d30be2062c422818f0eea093c34a80b304962074122883106360624407818d0f6e0ccc192848f0212042c07180e501ce20ec42c81bb0b8e0a5a084c0b701a61a8c32d818b031e1dd4124882501fa17c4422824f0d2a15dc42984d1063215948388656816b05640b0874d021502ce0c5818f0eea092c40e824510620924412818d0f6e0ccc2988335005a00dc05a80b3109e157c0f681eb0b66084c11b894c81a7062c05b810901a6023c0c4880f031e1dd404888310126215409f810d866a0c942cf823e81a706340c580b70f6e063c3ba80d3006a207401b884f005a14bc1998531066a156451f40d38a5e0ccc086814b0316063c05b877501a60624407818d0f6e0ccc19282a901c60394149883a821b062c0c780b70eea034c05d86410e9621140c4880f05f606343db85f1021a189c15480e501ce057441d88590bf2171440b410d821216dc09f410981a6062c05b88450be2062440782fb031e1dd432d81090a221344266905b10ae043440b85db0232057c05d85190c81057e0c6818b0f6e063c3ba8037005e213c7e58347141d052e2e78626823304342ed8189031617c405b880f031e1dd42938531011e056404989b510aa0464334842a823302dc0c58189101e063c3ba809310aa024441885f1021a205c069884501fa15942c185970c8e40b434a410d8316062405b880f031e1dd42938325021a215408c80911062167c78b85fb0c05046605b818b021a215432d8109099a215c0c485f109a2416c288884505aa1824069880f05f606343db818f0eea05fc7d9883b0b76189c1528617063a18a433b80bb02da00b401b80e7109e21641af8614821b062c05b865b0212133442b81890be2134482d8511108a0b5430480d3101e0bec0c687b7031e1dd40bf80931f6620ec2dd8627054a185c31486e9017602e4016803700c6213c2218615073a0d4c20241098cb6062c05b884505aa18240c4880f05f606343db85f101fa15940bf85e50e7a1d243a58f9d05360a9441d86270b76205c27d85f881a7062c05b88450312203c17d818d0f6e063c3ba85f101fa1594297817f0a3a145c21a843920b61a542bb85730cb60b7c2f287491f3a0a8414d82a5103a20ec313855d055902de2f880fd0aca063c0c480d30f8e04643c2814b02be042418982f909ee189c24782090cb6) (ReplayFast.packedGroup 6 0x8ac0fa46678ce61bb232fc61f2061105632081ff082a1a5a32ecfb503a21a0c28a465b8a12029a32cc3a50cce049a269c62109a5105636190450e1a19ec20a43178c56074a189c313096e12bc18b46578456400a325c663024d191e1618e8a86270edc18983b48c8b0a14760464183fe122a31cc3710206073c021462b8a5214b41f590768c4f073c0da462387f63baa30bc7171e3518561fd8eac8c27119c387460b819e033464f40d981b20492304c0cd1839181e0668c1e8c07033461245fd819a330a167c0cd197905d60668ca082870b3c0ba81430bbd17ee06780cd194917de0668ce28be3033c69645e7819a308a2f2c0cd183517860668c268b9b18641fd86e10745172e370901c8b8f0a1461145c5803e006458d45bf803216f61b68fca8b77164458b456d803215b22dcc20303e516de31c80748b6b005c0fe8e9e8b6307f431082679d3e1a7c13381f28b4f0334577450d8a1a05e22cfc49f039a166e343867b0a29165e1038e9e8b2b033c61a4593839a066a2c8c017002a30fa2c4c1cd0f2e40e22b6c01d15e515ae1e48fda89df188416184ee8ad32c5400c8d5482670134028825f026515862b08019002a307a2b0cb09003a2bba2aec55d0032005463b455d96aa0074581455b84e22bfa27ac36709e9147e1388c648a3b100428dc22f1ee9146600f801d1875145e200822b02b23f0228ac01b04e20672289c1ff05863b2a221c36f088514461108eec89ef0ee47e544e7a0f612ec27344f5815e013a277c69f03e5139e1dc83b71fb60fcc26dc45b1efa119c22944d786da1b54365835920da0462269c69f1f4913462008f7c899f08ac2008f8e899307fc7d244a787e63df208ec11d01c1127e1429032891f02fc041448b858607ca243c10101bd110e8139094886b0714025442f809a012c1b381c51ea110562b785511d65101e003903e83a702fc00281d2880b0c7c1918403842e0c620e9c1d3027b04f402743fd8222012a1e9c36d204e04621e6c011003629ba1e5c22720050ec67d3813e86370d1436286c70e2a1bec2c48fdf0ad9044e1b6867b0d861bdc75981190ad61552088c1110226127402743198106021c2738150862f016413f833708120eca189c41304fd0c0e0c5818f01050bf62488464825304a4045427f87a609fa17dc36f06b50bc6178808685ef0edc7aa907c85bf1484291846485a323dc44080e70fb50b3e281817685830b0444380e50fbd0b0607580e90f790ade22a82b708b10ae61388b94856f135c23242b5858607d2156cf1d02250aa626b84df07690a8e0668b8085430db41ad429f897641ec14dcee7076d09fe1ee833684ef016425d907b0ace0f747f4427587720d9c7e54185830a15a20c3c1870d69067e00a819e8307134c0c1425780ae3dca129c0230ac1092e0ec90a6841342941d940b9849e02e20cdc017033507a61eb89a883cf001c37541d38042415a0ddc4d504fd05b60f4833103cd05861c4868082bf01641d8415d840607c20adc499218d052e02e87e482870c4485941418572127a024c49d009104fe0098373068504f615a811282671104063411986da4112086c401045e3dea05cc439017224342da410b89b617b2084c251047103f60138213035102de5f98c0507f22ff205ac527064a14dc08440b38312062c2f8810d102e02cc05a811f023a02dc276880909d6203429383250b32057205bc5f1016602d408e811f0312062c05b810d102e0bdc40082f90ffa166c29383250b86181205bc189031617c40868817016e02cc05a811d031a047c3d382a5091e063c3b4860b01fa1594297852702fe14c419281190e5204cc43782d10492042c28b84c9098e131440a8807101615cc40886b50b4e152c2a68583100a18141a385430721042e3a48565031205fc0c5851f0bca042c40a41338316063c0c4876902fe04cc28f84350872201c2bb8810826706240c5813c823302dc2f880b3016a04740c4818d0316047c3d382a5031e1da430580fd02fe04cc4378119027b132426388150af2201a08cc5f10316062405980b5023e05fc05b860b023a063c3b4818d0f4e0a94099886f021a205c24780fd0aca149c1998335064a046440a810b0dea1c8c2ba8811049e16c4253814b0d7e160c2a587f9059e18143ff81a10a8a0792099c2d104923e7208cc0b70be202cc05a811d031206340c5811f0f4e0a94247818f0ed2182c07e856502fe0b542f28f9d0e8e093c124862b102221bc21a8577100d043605b85f1016602d408e8189031a062c08f87a7054a123c0c787690c1603f42b2817f09de0bf4086881509920b542f287470e9218ac7ce84350872092440388110aee21ba086c0b505fa02cc27780b70be204740c4818d0316047c3d382a5031e1da430580fd02fe043426388070ae615e4408886f049e0b440a1410d81fa17c405980b5023a047c08582fd09de02dc0c4818d03161e9c247860b04ed042e0c5818f03121da421a8439100e15cc40840b5831e062c05985f10232046c3b687af016a131c2628843021600d40998818821703f42f880b3016a132483481190236062c263883f065a14ac2f684c51086063c3b6810b108e02dc2b2813d011e02440498829108204342ef4133831620fc0c7876d006e04cc2ac883c827b063c0c5876d0872093c297852b017619243938f230a9a)))) (q (q (ReplayFast.packedGroup 6 0x79c059832d064a3cd4164441f8b92151c20f458580260074496441f8a6206cc109841f0a821f9a20fc531067214bc84483930a4e0c942a0842b104a14ec2a28605083e16144c1893f1426161e200836f0f3d161629883390a5e0e4c85c85a50b0a23c42c38916904b14c4293842b067214bc1c9818f0312285c4a1898706de1e4643d879f0f22025c3be479f831e06243cf441f8a62149c21583390a5e0e4c4c28941142a28cc1b784010b0906ce04081b307720cb419a821707be20920d9c3390a6214ac1ce83eb07da084c0408079083e06ca11bc527031e062429880a5014e08dc211483b874a07cc3b7c4a1057602ca20fc547073a0ce42978527066614c419a853b0a8a15041c8842311061fcc0f685c900120ccc19281c3019a0a4a0d9c52b0a620ce41ce83ed00f202041f5821303ee0ee441d841f067214bc29885350a7e0e4444181b3003e1dbc41f81f3057602cc25083a50db21b0c41e483f803e1a7c364883d868210be85c8a2c836727344e789770366274a20fc52b0a620ce41ce83ed00f2063c0c480a7077214c42958339073a0fac1f68213010201e441d81f707e6107c3fb82211f7e273c217876e9077063c0c48335064a08ec05281f706660cd441e842f03c620ea41ec9cf13b2058c4bb483b8a4e14c41ce8429066a0c9411d8333065a20ec4fc893713be25ec1ff822f0396230a41dc83702c6250c4f48f1f1d923e9241bc987125625e41138fab1e3d1dbe199832d066a0c9449b89df02d61dba217c1f7085d20d641a8a1712fe058c4f94835866606241968335064a063441989f913be25ec4d583ff045e3aac3eb80e710f920ce414898712f220c611383f91f7d20a61fd81631f7e08944f4482583ee275421789d5104a151c49e8a1106de3d440e8853b143d10be0c7818d085d209649e89d513ca1dbc1b9836f143e14e4508482184b207aa40ec36d1e8520661e08ea6902f13842eb481587220e6401283509027124427083369023015c02c84c2861b0c3407d8176901f0964810480d88fe4022405c46708a92016176815490070db436747ff802a183a33bc22703690b467ca81cf1db219da160c2c105a11fe601581aa8fcf15dc7ff450d856203da054c0a50a1a02a2226c44d0b651f9627181508fbf040c00780de8c2315fc2bd82f30c210a6e14d83b48fb70dc436747c787f202e23cdc79b069d1efe1e083a48f7b3d5479983b68f5f229c1ea8679076d1e6e1a888a708ad13fe27f83368f2f0f641a6477b9bc208bc6cd477583fa134a3b6c05900be2c2a3afc5390a8638123aac05f19f11d4e1b790408c73003c31c41878c1a061a3a7c00f212505d6067817484a70164129424b8662092a2c8c0190b211d360128f608e97008405f804e826f0aec0ab81368e93089c60742e585ca0b223a3c03900e51d0e0f08741804606aa39ec6e517cd1cee78d8f8d06b104a6002800702511cde1e08fda8e6b14ec2a28e768e63006430c472d83c203f2394c68f2061190e75a860e8417190c10541298ace0f7c10981290f051c9e12f80c88e43116c75d4677803a19da382c3110c091bb60fb857e8c3f187c76046eb8c3e3eba20ac0130c410c6e1098f38834b1bac29c8543082a069400f800706361bb464e859f1ced1bb600f8fa70dd90c6e29c85430a8e14fc6e48dd306363762375c0cd082a069400f80070a72150c29f8cf519da33a418dc5a5063510560d280cd082a1bac2a1853919ca321c2cf8e548dd71054289c5470a8636fa20ac713035e0efc0d2801f000a14fc2a18539082a144c375902f1f96186c30781c5039a072c1b386350d1239c46468ad31d3a19140278b6d017e3022375c0cd1989144e06680cf194e1c142cf8d34882b0efc00f86eb0a2610541388c8c8e27151c2a18dd48ddb12ec83d83b707721bb2386c0cf18711c160678c368e07033461646fd82b21bee37d861c8c970564325861c8df7194c07946f78b4a419a316c62d0ea915ae00c856a8deb089c0f88fa3036906960d285390a8639ca377c30b0c09139627283f08ddb0d141b1900c8d47329c1428d12834b0694351853f0a863252351c0cd019e06942a3854318ce30dc61686e518b10c6e83d83b9063506960d2853f0a863a0c2a180cd0a8e033c00e80070b4a1a8c1dc831b1bb233d46a386e51c310c6e25d83b707e60d8c229845b06351a8e83d90af0766376467a8d470d4630620d2c1a5019e033429f85470a8631646168c37192a319c372c2c3050a3a4a18bc0cf062d17c611383cb0c1e07dc344904f0351069600e86e50be214fc2a38543034a1bae06780cd1a3234fc6898ca70dd3089c373c2851f11069606685430a8e14fc1df801d000a1b9c3748ced1ba60a1431081a48dd30b0c00e86d71ba91b9e2a18547198a3be46d385a5205e18640e28713208e06a22f8c5f1003a14fc2a385431cbe36fc3718dfc8dcb1b942a180cf1a051b9600e86e50a8e150c6a846e58a7e150c6b18d910dc70b0c36bcee31d151b060668c208d7b073432f46bb819a330235bc2c31dc63ba235ac0cd18511a9e76b809c8d4b0b8c13c46178c8a08bc30b868a8d470fcc28d41a58d621a7c34780050586122c13581f7034a06da34bc2251ee91a5600983731f951a4e0ac82c31f811a060ff81f08cdb1b5c336467d84563dd233bc373212519ce33e8fc68cdf) (q (ReplayFast.packedGroup 6 0xee42938531028a108c3f98325047607dc18089f5019a20d2180c301142e288441489868603149c29884230522058c419897e8523062c0c68a1113ca2604200822f09a620bc3eb80d1133d05160a285430a7e28da10bc8eb0f1e024c43b4145828a0cd419285830476063c0c48669042e19d405281ec842f19a419285830a8614e40a28335047607dc0c78189065a0634001821700b602ac16483f306c202cc02684a113fe160c20f89eb044e07c434c869f0d121b7c33b83a7039e287a10bc97b12f225c411382851d2107b64bd897912ea1b944b841e3844e07c434c86890d3e063c0c68f6f079619dc495800b086905162a18669064a149c2c180b50a62023c214833504760ccc0c4818d052e13043eb887d11d603944d940b586660cb419a832509e101e60fb8333031e062c1968531066a0c9410b821500f2051405a80291fa2021402b80550b9207b41cb81e305220dec2a1853f06c216cc180838309e214bc19985d10982135447988c311ea153c49f44c187fe28921c1c9f913b2250c51589e90022076a148c33506660e5c0f185c90a5e149c2988399084a14dc29a8301052228844fc8943142e27a41fd822509a90a4618085270a6210941c189c906660624192818d09820a4407b44f1845608bc4ef44d5831e06343eb8795006a230a260c52f0a4e0ccc1928481052e26c40ac839b831220ac44743978a5e14c42a384c083db063c0c58029010a01547e8836706660cd40c6837d071a012c0f285410a8a28dc2a2898b03da0e0e20084f9142107b60f68359143107b6368869b03da3ee44fa41ed8da21b7434d8545074e128405982bb03e628020a2c18f0316001c47340b5941601e419a832d042a018c10b81f70a5e0ccc0c7818b0a6206340a2808500aa02d40f6804d00963d941c841ed8b92159429785270666063c298833503da0e6c1c1842f084a0a944bb892b1302260c4bf86f903a21e1c3e388cc8707172429385310a8e150c29f842906020a941c18a2e860325ec41b8976816b0cd4196821500f2063c0c58145010a015410b80570102172450581f70666130c29a84f10a7602d425081e309aa17642bd82bb0b4614e429785270a6210941c98397104a210427c83a70db61b8438a86250b1608bc18044f987f20ffc4bf44c3831e0634026855900950e5e50889810a4e14c4212852f072624f41b785c9054905165058335065a0854031852f0a6200842618947028a14e41c986b3142105ae75881f0828b130c29b8335065a08540108003098613c425089470a6a149c0c4818b064a18140a290850101051619a832d042e14d410a80210006282c031852f0a4e0ccc0c781890a620c9429d853903c608ec1c98423072e029441281450aea21041b7816b0bb2089c4bf82bb07fe3b82278c335065a085c19987e70a7602d40f185d709ab15d41cb44c3866a0cb410a80211416018c297853107360514516838386e6251a0edc2250b110206293852b09861f9a03cc185066a0cb410b821507ce01e404083b90a5e063c298818d09aa24e41c1804d0096076c2a383908707281c199818f066a0634026804b06ce07941c18a05207a3aa44be83f30fe513560c28335065a085c10a83e713a200440c281f707720cb419a8217042a0f9c50389ef0c321884370869f10750eb606683ac898314ec1cc43ad81023c22170c01f031e06347e5800106ce19ec81a8052859b10041ae425383a2073c4e64185867206240c5832d0a6214ac19281a507da06141d483ab107d068e059832d064a0b220c2c253034a14ac298833907da07dc1dc818f0312061400383b7014e033c25d84a1019a16144c681a3109a252a0d1c95b12a2254c161864a830b063c0c482cd0006029c19a832d034a08540d18253043615dc29883390a5e06142e483970a8e0e6c21782a5131106160c78189059a000c053832502120cb419a81a5043614ac298833907da08540d182530aee15e42b2852f06660b841cb839b0ba60614217854312960dcc51743978a5e0ccc298883c85c30cb42958531067206941f6833504360b3400183b709820c942bc818f0312029c1708f84860307cc4bd42e1864a0424129832d066a069410d85770af21594295853106720fb42978333016a0e6c2e98185085e14fc2a18396859b094c2958531067206941f68335065a086c2bb85790aca14bc2938333064a00247a283ad00ba02cc16685d70b9202d41cd85d30bea0614217853f0a8618120c2c333066a07ac0c2832502120a944bc8983039e24aa152c18f03121e420c2c18f0312062c0c688d30f9a219c40d88d711aa1e1c460860d049e0a9426a82e108720c040c2818709e213e446883a9119921064f189350b0e25e241ec5390a6e0e4c7e14253834a0ee40d98335065a094c10a479f831e063402642538046063c0c687b11f95079e11281b48367007400c894e834b07dc04080790366084c0f3879f107a0ce44cd84bb04a614bc0c78531031a0024026804b03c20e440d289f7134e0074310869f13da3e944c6483d8fce02cc0c4818b065a0c9441e479f836601e40c4818b065a0c943cf883f81661f9c41ec87505911f9e059832d064a0b2a3cfc21303ee0ce44cd84bb097a280c3cf869f134e3dbc4a5479f8916272a20fc935128624bc372893083cf01e419c81b30426266c040841f1eb2) (ReplayFast.packedGroup 6 0x3f2a3beca0b0ed60ee44c8801d1f951de6142880100ca1de23bbc7610ee601a4037c06f0eb51dce0c7818b031a1d843d4806b0ead048e2c4861d0cc6048a3b5ca0b0ed600643bb877285a7063c0c582d28eef1ddc51e476b947a1dac3bbc4bb054b02cc15283b48ed71dcc3be832d064a1ddc30c86e10f1227043b583a48f131ddc51e877f9fba407a38ac77f0e291d860c5818d0ec21eca3c3c05b10e91d860c7818d0fa2019c3b0476f8b12267c4c0813b02470564090876f02451dfe0c7818903161e1c40380670efd1e1e0c78189031601bc03587688efb1dcc51187310dc2045c19683250ed61efa3bbc3c114451dce0c7818b006a02244b3476b89420b240594715831e06240c588710ff601a43bb46f9812e19a2368c18f03161e8c472806710a11ace1b786ce8d2308ac334cee303e9192e0c78189031a025c04a87588247056409146499376089c4e245d38b12254c4ad8963129a257428bc2c30a2d172606785c889e300842e984f08c7b00ac01a81a881a3149c199818f031214c419a8325031a07ac3a680d08c2b18f404d460d80ce20ba2fac0171d3d17260c4818b0b91174e0c283028ba300a40c5818f1ec600d40d645c9897a017c097459d86ce3c9a0f7c2c303dd00ce0c78189031a1df401987588b1302d44d845798666063c19a818d114a07aa2bac18f031a00941c6804c8ab31f7402044f1831e062c010808489ab267409d895c84a7135412989e689ab072c0e789d68983003430c4217831e062410b44358ee61e3403787a480f3063c0c4818b00f21e4c21a88df00ce20b221ac091012a22b2111c2231dd1107e00f819c872f14bc2988353072d06960c7818b06060694042439787261aca1c1c32d064a12ec05982c9054a19d21bdc05b0ce90d864bf89e30a4e063c0c48531066a0c9450b8241085608bc10b42d3806a0222152c32d064a017c16441c1838224b211bc3d706990706006894e837b00440e58ea2821b0fe47544109831e0634025804d038a0d9c348406d831e0634012804b009a0e3403640b5947603340c4818d08fe03e2040c00f002a24a203cc18f031201e404080b500de1ddc04b8788816b063c0c4818b0ed6025c3b440818312062c035809300d21fea03cc03700d20d8201bc18f03161e2c0378770806b00dc2a2810d006a020402d8108806b00dc086807921120644293818f03120cb42988335064a063411b800700b601542a382c90436150421186050a760e5c2ec80ab0af207040de902301ee0a3405a82a5211a25444d68035078226ba152c189031a0a943f087c101d61fc2152c2a511fa039c44642a581d203944544237806e04342a38236806b063c0c688cb0fda00d43ce4291927a040c4cf41e38a4e14c42128189053a1f1447f80e5116102d605a842f140905164bf907f142d043601b85470b9201e401b90890a7628644c58949145e14bc293853106a60dc4212839905490346211823b015500de01b853d147502d62178a0906e224e2036c333031e0cd40c681c503d61ec4348403780da05140fb81e3000e06240c6803701f2043423389e513ba27a44f1870f016a3e4201bc18f0312149c2988423066a0c9411d80ab03c60a7414880d1006e089411589e8806f000c0c78189031a07c43eb879510fa1a6474b835906ba0d9c01b80e7009a24ba068c335064a08ec0c5818d142e109c4ce882f0fae034432b429d853a284427c8a16853b0fec2008a2085230cd4192823b0a4e14c42118189031606344fa89f913e626ac4cc83fb016a20bc3eb887d01a2039c7be410d8312063407b80f90502119c14889f9021a27ca148cfa504473a3c7d741e3831e0624293853108460cd4192823b015625e44c3897b03c625b20d0c615074e13e44c341098cea0202036c06d031e062405282910b3a029a036c06d13020e0c4f2822503ee07c403689810706279411280790d321a7c34481b5038a042449e8f6f133d04260c7818d0046012a036c383028a149c2988425064a042403c898903ee063c0c5818d00da0fec4f1822504461dac0d0875c844708941fd81890316063438080930ffa068626980d1133901b60fb806d06c20dec7578fbf0746416416982f9044a088c36d86dd13c63a5c0d080650c3506860c4818d0e020d64491818f031205fc0c68367006e10dc49a80bd00a619240d0831d053a22121bdc361031a062438081f707722314034895912ba3e9411286991d2e1a241bd43618312062c4178091101101b60c7818b031a1e543b18771044a278c20f83b9118a25641e0806d06c2278220fc333065a0cd419283a30dba186c068899687070c04148436180560d341b386ce860314f45004291828a01e42938333031e062c1968531066a0c940c6842304761fcc1808213052227d44fc89df13e625ec4ad84f9045e20bc3ca80b100d224dc81e80230f610a4603c83010426149c298814508461fcc19a8325047607dc0c7818b05220d841c18a1713d2261c4b183fb044a107a1c1c361066a0c9411d818f031613e41c18979129a089c20fc82f00d21e521c1c335064a08ec0c7818b031a02d40f8882f0fae1e5434c80691d2e1a244ac895d06f706d485e836706b10a46293853108460a445104301866a01e4196821b004e0c040044361906625fc0b18a16860301e419683350436009c0c7818b010a))) (q (q (ReplayFast.packedGroup 6 0x2d41998325051e16242ea836081a302d406a4081866a0c9411d80b506660a3c2c4897513721924142821680db151401c80d100da0d441a783b906ce150c1968325059202cc250802f0c321b54370808108ce0d6c1d28a10810302d41998325051e149c0c781890a620cd429e823b084602ac04080d583da261a036c32d064a0b2405985450a4e063c0c48531066a14f411d8543084602ac03640d1865a0c9416480b30a8a00e419a8003000a00a429e823b0fee034422a854300d903461968325059202cc250802f08ce11ec2e9861b0cc203443b789c081a300bc30c86e103420512036c0b506660c94147844f01022622019c00508a20d42017c18f005e002c019803903163d8c16983e7080e01b2040c29d0a4e14c42148589031a0e6c0f180eb01a101b6040800b005e00e40c5818f1ec60b4c05a818d00da01341a3828d08a9034607387e2810301b4019800b00720ccc0c78335031a012c2ba81e480db00cc0368933003624b2036c03306660cb419a83250022003c4c94065933e0ffc4d14033805e00e416c85d0805f00bc01c803300ca005c00685751265019601980d712a900ce0198081038100ce01c818f031a0e340f08052805f002c06a802f00660054006892d211201942338995031a00e40c7874d133a1624142810880cb0054006892d211226540c68039031e1d344ce800b0b120624036806501ce269429e80f3009a03441b38007014e02941f9851081a3063401c818f0e9a1fbc7ac80d081e7268c4ce8527031e06242988335064a06344b6824108561004380876280cb0054006892d211202d41998325051e063c0c5883900ca1e62036c589031e06240c5818d01d64174032821c806700cc4ae818d0072063c3a68929001e253a019c94f12c200bc06a81910b1214c419a800f125242244b4803301ce03ac29e85b300d903be36f901c80db258c4ac818f03160cd4192818d12b608ec11387d90eba1eac7488439049e169416e820b017900ce06a800f125242244ac803900da03540078929211225641428588805f002c0c7818d01de00bc0198015009a24a2019c02f125a002c3cf402f83120634019802f00621f02077c0d512ce1624297818f0312062c2988015001a03cc077839921121de44ca40ef8072063c0c680ee81e702d41998325051e422449640ef8e9a24b206dc28501e5035606a801701af006c4a740d586660cb419a832512ae00544c84039834a17240cd853901aa06943b5803907be066c0a58a0b01ae25844c18019024604ec4d040d781aa06943b5803907be066c0a58a0b07721a5406b836701b61e7c494892b003203ba06dc0d514161dac1dc8695034a00e41ef819b0296002c06d8929125603be845812281b7035c1b3819b031e063402985470af1035e0d2876b00720f7c50583b903663f2a06aca0b034a1dac01c83df12a600642c4819b029625d449083b9031e06240bf818b031a186431086cb0d06035449880ef00a601340e28023136e263c82288dd033a0b84244845d05ae09cc06b80db040a1e9c3ab816702ca10dc35f40ef941606943b5803907be254c00c827481ab282c0cd876b07721a5429c89c28073271c50581a50a5614c43b583f100b213c42c2819b07723f2c06a8695007214e44d040398b12040c01c815901dd00e61b3818f031206343ac80390a8e3c0c29c857881df06940a58539130503563b583b9034a282c0c285310a560fc402c84f10b0a066c0a58fdb08b6183c3288303000a1624496892b02b2048c06a880b01dd066e0d2876b14160614298852b03360fc4031805909e20c0c0d18397128d068e1f5893a833716240d181a50ed6282c0c283df062a257400c819b072606a40d3802304da24ec4ce84d501bb040c7e4864f01b90e4e0cd81a50ed60f7c18a8a0b077207141c9893b0d2a284c29b8a1a8727282c4ae80190b12422481789e283370c540d189d3141606943b583df12ba00641dc818f031a066c0e283ed13c63f2c0e5839287db06943b583df03360714505895d00320ee44f981fd07da24ec7f68fcb0c6a1d1a1f6c53b0fdd0e4e843893a8337282c4ae80190ed60ee44f9819b03fa1a0c31b84d500e90c560d2876b07be282c0c28315072610bc1f685370986063c0c686190d9613dc1b38053038a188434189db0336280227bca0b0ed60ee482289da8987008c7a543ed834a1dac1ef8315072614dc50583ed06de2522217c1a50ed60f7c4b343938ed6282c0c2800b003e006400989551e9624a218ac1a50ed60f7c50581b30ed6282c1dc86190d963ddc7e58a0b0ed60ee42178fdb08b614c42978391062a069422b84bb14610c560c7818d000a01320d1ca0b0ed60ee44df831512a6068c00c85bd13850c560d280590629068e0d189bf034a282c2978531066a0c9427b800300ba25d429a84c3138a08fc49883930b0d13de0d281a3076e1e840d243ed941613dc3b543158ed6282c0c2806309e20c5418141a38ed606941d481a287d7282c1cb8a18834b069429585310ed60fb41f58a0b00c60ee44a383970d2a286429c8a2c834b14ac298876b07da0fac505858507720694003861b0dba1e2422d90170ef91e261f58a0b0b0a1dac1dc8fda8efb0e9451143eb865a14ac298876b07da063c010818d009a0fac1b383330efa09e43c1477d94161dac1dc877d003e) (ReplayFast.packedGroup 6 0x9c4680428d88c63f3213fcc33194633f4693859f1a1109f61a5800508ad0986130855f213909ce002834c82f7140c0bd417d861205f20bcc50f02f1039e79b8f4881cb09cc07287cf01d61f22072c0e501ce231a139c8690f7203a4431425784e6095c6f68207167109ce6bb8b190406355a12bc1ff03fa2d5a129c47708b1093e83790c5012608da124c46100f109060e886731ead08a621e839881ab0f6406a421d802600645224217887a01e2105cdc503a23532104cc3b039e3112102c1cd14d905a615f84fb058605a431685f88403166c0db41f98396004432141ed83fa005c80140b9844a089c05c41e5861a05ea0f1c4af0769049634f86650249070669c81ff1a2d06ce195833104f106960ac8efc806f03e407f849b006d068e0b780f8834313a417a8150833709c453c418f870a0d32068c34d07c603420c6c2251f8100be017845483173b6c0da402f805e1e6a0c4c02f1025061601787bc82ff00bc17b4167805e0a6a0a5c02f0f5d04560178312820f00bc14f4105805e09fa081c02f216103ce01790b481ab00bc10440d1805e0c9a05ac02f1e7d02ce01782c4812b00bc33c4093805e14ca048c02f1e6501e6017833680df00bc13e406d879e01b400183b280db0ddc1e7834c80d7006440e406980ba1072033c02b03521fe4811834f0aee158c29b84990566173a032c20d04c206a201fc7170d36100411590cb03e2168c376403d80423c8201cc16f1efe03e401bc2ab022900d601780cd004a0df423e836511de0d3c74a8fc50876118427f402f8072062c0c7802f1ec601b402b8029006a020a017c06d030a016c02f803512ce00bc01c8589031e0634032803713ea260401f8a110e9a24f414880b10eb6183c0fe863113aa00f40e2863c807f01b40c2805f00b6019401b898113ea14c44b3802f0a4e062c19a832506a6186c2128efb007e14f411f8a21053a08ac32b860d013500fe036818500be01945128037807e01b40c2805b12f600bc30c86e1006e0ee41d183ff07f627e429f89f2807f00bc036818500b6186437086210d3e00e401b805f006a259c1dc818f0312062c0c683a50746128409882bb03e607d410081fd03f201a44bb87330c7a09b40e2806712561d3427c803f130d019e017860f0c62187432789670b12040c0688067007901a627680390b12063c0c4817f031606341fa83fb0452025c04a864b0ed20414081810709961afc492874d1235019601b806d030a017c02d83b9005e267c4b686190dc20e8c1fd80650a7e267201bc14b006e262201fc53d131500de01f814b006e01ac4ae895b123a01b401785890a4e063c0c4818b0a6206342e4842512be253c1fd80b30c421864250869f0dc204c41d182bb0cd207cc04887630ee201a408382dd086219aa035c03f006e25744ad891d029601b408b802f0b12149c0c7818902fe062c298818d0b9200d4212895f129e0fec456887301661e04404861b04920b742638efb029202743e186710452041418e4037807e052c03685c9006d01a6017858901ce186436a8356806f02d429785270a6200d42128715006e0a7404981670b121c5403780e7031e062c21a403f80d20d4c01f84a10312062c0368131057600bc035895b0cd208ac29f896280d701a41a9803f094206240c5806d02620aec0c68039031e1d34017806b126e19a41128547126901ae1a9803f09420a9401a80690312062c0368131057600bc2c480b100de040c4cc806b0cd101be0c7818d0ec201bc3b9406b80d20d4c01f84a1054a00d41108079007206240c58353007e128403680cf025e000c4774069831a00e40c7874d02962534495806d0b12063c0c685c9006a25b40818776806f062c368803700d601a4411403f807e0354233806d20122872059c02f1d7202ca06ac54700da061402f80350072119c29c8003031a063c3a680b506660cd419281eb035203cc06a8543052d061633a806c81670e9c4af403f80da172401f806d0312062c3c3803f00da00bc05a852f0a4e02cc508897f0c321b841d39009053a059e29e8480816701b4059898b02cb11ec80440b3805e02cc4fa907f060227e2059c18d0072063c3a6803502ca0aec0594165805e1864370806d031e062406784bf02ce05941d38669012a1e120b3c5890522059a0b2c6190dc21be41d340b380da12fc059403f829628744d38035031a00e40c7874d00da033c2c485270a5605944c0829113ea059c01f895f00522044181403f831a00e40c7874d127a1624148802f01621d943ad860f089e07f431889d50b3a00fa0b3c06d0a5e149c0c78189031614c40c682570f6e1d9c3ea806712bd05962c4802f0c321b840b28103006a00bc0c786190dc2062c1d283a707720fcc044816708f614fc51b907f1315059e0c7818b031a1ed43b287d30f8a019c4a64165831a00e40c7874d12560e9c1ff853f1285052e1bd806c828b417441c412387ae41bc001834c8213001c84840d787f60e8a036c06d1475035606b80d50b1103ce129893f1266073449a40d78b1206240c6905081ab035407580e91e0503562c48189031a1f3c072886881a300bc855858881030f5c2bd406d8a7a01b41928545066a150c040823b01ad020606a85310a4e0d4c21580390316063c7b1802f070603442e98081024604ec4d340d7831e062402e80a481ab)) (q (ReplayFast.packedGroup 6 0x19de06682948ceb07fc418467386ce1d2a069c3c101a519c600e90ba8cd70dbc7cc465b88b63d0a20fc2fb1f36107a09fc13f1f16189a272ce8d07f23e1a1c5c22f06050e1e1c58386892f0074401443b876a3d54272413d827a01321f7c49b092e01320c2c3f107de11840c28fe8862710ec18940b7816e196c72883fb1c79196e20083ff1c6918b61428ce4893312645c945ab83fa005c80a41e5850a0792297cdfd044e397a0f2cedb036d03e60f280f88a23084c7d6408984f20bb4044444980520212206c0590109102e1d7840b0a21048e21f84490245042e04090c5021615fa179c40d0a5d042e179810a86f30de4117822b1b3d0de65e8822717b501b61bc806c884f42fc09185ae8843017421384208953033476a424f80520164127428d89520a3203cc46309da01e41da84fd000e11621bcc46106f20d22036c06d0c5a13b420985aa8caf033401b424989be0922325c0251e69192606680fa8753118427642eb83660bac10d4133882e104c1d583a907be16dc1c0816708a6001424d81328c7b1ccc84f86a485b70c7c18582da810f1244043435f8c7a11d4236832708120d7c18e84ed04f918f623a846d064e18b603684ed075d096612c87ba8c1b025426c45f9804e3d1a207c0cf081d17ce282865a888f111c43045d587ca01e22e9c46308ad0f9623183e48ba33fa41268fce870f0e1c03c441d800a0d3a10bc32708c60fd410b834c87b714fc2e8432787aa0c9a1e8c3db07a210740bf45d188f6093227ec4fd0a0a0eba18ac05d062916ae146807887c30f841c38025069911e603c80b508f21162155cf0d08fe116c15584588a031b84280440f80be12f40b34337881e0cdc2d581d11b55173e00a8017001a29aa2e4c203091513b625884ec8b6f0f6c1e88078868300642db83408b7b080c0fe8d8a8b6716cc00b800d151d16ce58b8011149516ae0e58336883f072c20f459d84e216d22cdc1d503ae01ba2c4cb43164207fc5b84587804606a22c2c4672121095613281b6813f000c028804b013e09547b344c788023e4c3374181898e06022bdc05f019e041a0d2c22f034a19122bcc4bf0bdd15de1e086191fb61b8422d845709421efa14fc29f05f515d62508ec48ae300847a34563803a007c623455f8c36186436e85018d96406203ec07d0a01156e14286ea8a670894321435d87fe08ac77040978df6186436a835d012e3e22298c0071d9a13647cb82a9092e14be20d80788a57365429b8d868297052c229452788de114a28cc1cf0ced144620c80788a1f08ac3494503839a006c750851489ff005430e44fb802e2b9a0cfc271033d13e61428db089ef3f2432787de89e30aec2f9442f89e210bc5e644f18ef608941158dac89db12a403c419d8022072c0ce44e984a2095418c43eb858a0faa105c19104150a4e153829285b3004c16c4039819600e226ec4971e25101e012840685cb0c1c172430589f60c1210ec01f0439068e06581a280cb00ac03244d980521e5a26ac50f0e090ec600983b084c33f441f3821301fa09842bf44cb858609aa023c44b008e1c9a257c2851a1512661388bc4824b0b0c09281f488bb0cac0a8445188020fec72b444d858619a221cc01b003a16ea217c42f17d910de1428222886b31c41138c5a885f089c5eb4421979e089c5ec434b814e10841a540c580f2125406380c504be03ca131c263089910b61388d8e88530cac11d442587f61b3a211cd7b04e231fa208c0b508b108e6183823905910d2e2088078849b141c3774209849a16aa102c2050696082212ec25d0b65107626c84fd00f105160a287ad01d603a43d3440f866e2ae40e68a9c880f0e2c793849b00990fd625d83ae87db0f5c792823687d73f441f38783042603f41c3838b102a011c04482ed0fc9014e3788fb7071a130c3a181e100fa014c1d2c2b120010e6e0fb84c2873302d4229412980b2009c0948008872f0dbc1fc86ce872714646288d488153015405f80a887070db47e342d1850a0b4206ec00f01b9019e0f0838d00cd0dee2009031045e1a2c38b858a86ef1694479403f8802000c11b83d706ce00fc8544361a0f612ec1dc83b707e640a21abc22b1f723fc478d434b839607446294337951e35ac0e78d48840b29d41028a6a866b29145278a4b039a0db452385471499082e19a820b153d0cd60e581cd15a10cce2ad8b20860b0c142fc408b81fa1e0c10982af1e5e022a068c02901a10cb6207837706c90c9e1e7807880db1024036432580ba041a18ec475010f118c03c4085810a13740434315881a0eca173c29f06b50556073842d05ce055206ac05901a90c4e26f807886230a141618e9a861b004c184c54515b90c0e200873a834302242c08f3103410c06009801d14f10bde17b801d0032004c52042f785ee29bc0068af685ef00540078a4a85273c3c14942f5880219f2170c6d30dbe18840058fe281ff055c23380fe85bb017483242d986de3f2a16bc06f0206426c0d6411580b20452169c059020d0b161f386f084730c7c1958238857f0f241018570856700ac39981a904da07143ef874f08b616720cecf3d033905f6097817d02690aae2508ea6854b402c6c2429f88ce403c1a1429d877e40f214dc1cd083d0a5e14b8ce508fa38ea14bc47b08fe334a148c4bb08ad05e618881788453124c1af8228851f) (ReplayFast.packedGroup 6 0x119c1e784a707e901fe7a4807f01cd0bfe269840103fe061e11384d309ae1864299860f0d7a187c0fd82ff0e3a072476b90cb030e026a273c2851ef5136e00b877517650c2e1858fe889af089475b44b78ada16ea0c6c401098e03fc0c64495977a006457244939ae200645914473817214fc6b686210d3e191c6aa4337866e14fc2a18d90866f35f429e8d78862b173c522800f15e50ba658a80151879031658c8015188102e605c82e9020a12ec0348059020e031416d81af000a0d4c2a4846f08a61084296853108e60f3419b825485b712ec2b38529062a0b6c13b4421817e0fba18ac5230a6e181413b41e38c32135a082c05903c60ecc1db84b70209078e02c841b05e604140f142e98172031402c8493020e41ec06683d905d2007c00d83151712085460f42e9820e033417484e717d62e6c2cf8b8885d31084273853d05d1124e02c80930926007c00d8c5b17120b0c1118107050a181a249c09300b214dc29a842109ce2fc2210c4bb076e0d4c7aa842b0a16177c15d862109ce1a7c774842088e7007c273446d80b2139a22ec0cd0ae110fe1f98221031510ee5068a6e886f006c62d40c984b61174064431598b6140c6ef42e99c4a37940a58bf082132e1c63086bd18c502e608482e9018a02e402e8aff003607ba174c0c5021202e400b805d03dd0a6629e8c8c8173042402e82e901722cdc25d810700d203345a786e5161102e608480c5003e0a62020c55501720102174c109018a005c310869f05d2378c0fe848a85d3005c14cc05d09cd07be30c86d5097641ec1e7829882130c5408481ef15d2140c57141ef97c6005c31086830b26301a084c31505d203140f78437044a04245b590390d161a6c1618ee8886f10dc59e850315e910de00b8e030d7a186436a84370a7a140c631443786a606bc25d82990a920f3c230832283df10dc0f782c309762d4c111815308b20a1423f8b08886f095c20cc6791bbd07be112801703fa188434f81ee862b0c5429b8aed062a10640fe82b90be9106629b8be4862b0c5421b81090a6e08940fc841914a910de1748b5102120c5617480c5086e106429a831488331bc47db83cf879e137c1eb84bb0832001c0c2443784ae14d4210c1af085e37843738401059e16147be44198976424404383d18a0e3fa217dc2fb1e8219aa19ac4db1fb50ba600f8339018a0ba41ed815389760d4c0038f55076e14f40a9842a85d30cd4174801f018a12ec1ed8007019a0d841db841918110cd6174801f018a0f4431083db0d1e001c06683610a7a2f7465f828506690f4600f83db000e0d8470242e98a6e007c17484210c421a7c29a83d088430ba400f80c509760f6c00380cd076e10661f9869719e10ba6062801f0a6a12ec1ed8007019a0edc1f982e887b74244148846708b63df47ed83f307720fd21e8c64718210cd630f8faf1c01043e239810f01f10c565578be30e52383a174cbe31c1e146c66142c9803e005c5a6425387b20c542984215858610da049c02907b23e5c30080930699076e29b85351c8d052e0e685328213005c3ba40c5818a052c1fa907b06c604220a5c53f097605dc00383b71eaa052c1b184130492114a0bbd09107b611d423685b682970ee42a1853f022a12ec74a81af052a0b7429c8117076e3d541b1841308a605dc22d82a908ca126c0c2813302da0bdc7ed8ccd02370cdc07241158976045413b85670c02148c18540c5897606bc3b080c505a609dc02c8601000a0edc1ec84230b32142c70e8549042a0b22062c4bb0236001c83d8f55018a43141ea818502961072062c11b000e41ec1dc842309763d541db80cd000a1d840d78e1d04a6007c2a48069083208543b184530a52124c24a80c5009a37c42da8fcb037a0cd4751411b82361d8425d83252122041c14880030922076c1918fc505d20f5c3ae8216864712ec1fa840b0b32205a174d09105223f1417e42398bbe175c2b982390b41046e3b084bb035e160c2a4811b000e001483d8f550846094c86283d5030a3fa4164c5c108a5094e25d83b720f6054c70e821508a6170423785d707a210ea10ac3b908b60aa426e831309363d4c0e281cd03960144561415388ee0b7c229411b8b0612ec08b83252122041c14882530b8211fc2378421047a05dc2ef85d702a60ba4164818902360c8c2db821507ea10fc2bf4761897614dc29a876104ee01642b38601076e142c185c605063e0c2c78047618a6a1d847224763862612041cc47618a6e37cc29b822703da2d723aec5ff1fd1076e0ed8e3c8237086408d472983963ed439443db8522424425d85ef08ea0f6a3adc1cd205d095e00f8017166d046e12b881f11c2046c43643db8ba213842ee83db0bad076e5fa8b591bde005c0fe81da8e8f1d1c69f85411a251d6667f853f19f91d5e68385451a451d3668585411a611d1e2a2853d1a1d1c9e2508e9482eb30c42cf81748e2b1c046808d330e2a350c2a28d108e2f0ee41b382728e2b140c61a4705819a1a8223cc0cd08f11c0629b8d428c273a5c30946fb83fe099a363c3bf1dbd046608c86c70dba407237cc3f90ddf3df47ec8eea8ddb0fe474686d19fb20e9a35fc021001119f60ff867c8d4b0f8c1a64695976e1a5454545cb8c32172a34aca0d162519f61138ec30d321a2481c4679839a09563108ea30d1e095206bc3bf01ad))))) (q (q (q (ReplayFast.packedGroup 6 0x18843478337064e14f41eecba30b3e301214dc6210d060ae414d8c06869f02e41248345069d0f6e0468c0083cf02e40f3837580362e520f3c0b9011a09240f383750df20f6c29e8c0e87b72e5c2818c0887a7118423c4375971a140c5fe41e7849202e408b808d069e0d1400f801b14ae079c5c443458df214d4607424981720d14124434f811a02e4600434597ee00440e5802d022e0bfc01b86210d061a3c28a83379702127c5c7417b971a2e7c2cf8bfc806f3a5423e84b308aa03e401b90cd064205ea124c249003602e419b801b1715092605c824914c2150c53342498172092417f8bf7006a150c193cc09039a40bc5d24249817209245f4854317e1092605c832704910cde2a18b968493045c19b8543172e0924604859f174d0cde5c58bf317b209c414d867f17f21a6c29e864717e90c9e05c82ff8a7214dc5fc427f8a722f62124ce9508fa12ac2598455021e119207fc22505863a6481c40b9817203fc10ac01b002229e2084cac50a7a2b22082c03708a903fe07f81090172061c08281f183960952082c1050a0629c42a18a7a820b2b0c2a18ad281ff042405c808d020a03fc16d41058c42041434181f1039614542a18c7883e32b2c2818a7282971ca435e8aca821302e40468109030e14d429b8214821302e404681f10a7214d430c86e102960424233847f04fe2a0c3948cd6842b2b3c3948e5e82972b243948e4682131164250908f1c8902e605c81090492085417f82250586052c0fa84a10d32184c22c42ff82120b7e00d8c64842b006c00f832705be085417f854318b90c9e1938225058607d434c8689207231bc01a8c7a864f316c01a8c5c8493042400d801f0172045c0468249064e006c112831118550c9e60e81a50a6a318a124c1e7049231d216fcc2d0a8630820d2c3ff0349042605c82df030e183c3448109064e150c71f849f0a063082193c60f0d120c9c19b849f0a0630b219bce410a7e39c2193c60f0d121af43228ce882131adc30e864f022e0bfc23f8f0d0a7a116422d8109096609c424380f885ff38142818c6685bf061c16ec5370a72392a168cce1093e3942082ce550a06321a05cc08d0172041400d8c84820b0b4408282db823614f430786891bfa089481c8e5485a3045c73182491bf6156c671424983ce11fc78682b705be3c7407c40b9811a02e400f801b18f2317c63682c3006a171c11140b9811a09240628543017214fc08d4249811a07c629c8e3883cf1bc47e2802502c23b4423c83e300c1061e1fd86ee823f089426b8669023e3baa0bcc3ff030d05ae347869f03ce06540f8414b87f608940a54153880206920a5c16b074e065436d868903cd03fe3078ed7080208bc28e86bd0c3e3df404e80ff19bd046e6fc814b1ca1041617f86bd1bed03fe14080fe818b38d40e685331bd102e635e8e54812f06f414d8374811b025c25d80b9022a0b4c30080cf07b202340628cfd185e33ec00e8174811b02e416980970a56152c25d860107b2033c0668005022a06bc08280690a9211bc22982770842126c0bc85c302da02340a98175023632aa0a9ccad1882359c1688a90818b02e416984bb00b20edc1f9860107b2033404b8153012e02e416984bb018a14ac02c83b707e6159c00e85630bca2e0c30b8c490a7a3132062c4bb017201641db83f30c020f6416980cd012e03140ba8153977a32ac0d28d6d0a7a35c2062c0b905a612ec02c83b707e6033408a8097177e32b40d28336817312ec05c8325012a0b7404b84b71af605d46b740b9812e02e4062817f02a6041a0bfc05f0eda005461740c58172025c06280cf0c1602545d58cfb050a05d430f8758818b02e404b810700be2eac083805f012e1d5411284bb08b21b9c64f847f1a0502e604b80b9018a054e04a84b6818b02e400581530976025c22c84570922031423183cf062a0fd403c84fd081610f422083e1027a11fc2e840c5858612541118493050a11fc5828019195502e605c84bb02fe054c05c8097018a12ec04b845907b62ef46b8822508fe1b9c6554153812e3582062c15302ea35c205cc0970976092404a845908ae02e41af846108c60f3c1618bbf018a102c3488d788173092405c80958976001c002907b076e0f3c1ea8453012a0d3a124c097096e092404b86210d3e191c19b4249812e12ec2b480010d8602e400380cd20f60edc1dc8249068a116c229846706c62efc656827f850a1bf2124c09708e6359a0f7c50506c610aa05cc0970172355a0bfc1ef000e1164253845682eb001c1b0852a817312ec04b85ef1ac5025e2bd8097064a017425d83b708360b740348f5520f602e40d7817f0e0215240ba82490a4e0c9a0bac1751a3d05fe04b84bb05ba02e419280cd00ba06bc00f870104fe0d8469940978172136c02c84bb05a641ec1db80cf07720f641f98115012e2ebc5d683d3176214dc5da409789b60b4c05c80cf00b241ec1ec809702ea347c29b8d22812f136c08a851b05a602e425d80cf00b241ec1db83f3077206bc00f902902fe17ec257809708ce34d4229853d08b634c446e8f8b0c8905fe26d82d300b241ec1ee83b9019e033425d80b9035e14d416d853702fe1a8c229845b11ba1b143448ec11a7d045629f85430229146e26d82d30172033c06681af04fe14dc69544db8af602e428d84db1621146e05c8d16894f) (q (ReplayFast.packedGroup 6 0x5ac04bc271012e07f41e0868482d71cdc57c4153a012407c22d8467097e054c0b5819d04e206f455b81cb040201ec1428cc8837b119c20f8acc833b31b417d8a7282d705ac1389009052e0a140ce8ac10af22b3a0b5cc790af2321a0a9ca0d1e6a002c0a9859d16c5054e57d81fd0796054a053c1472012119c80f84bf007a016c046820b014e3b4429a8dfb155e072c03d8cc3050a079410083f918c5029e10581472012407c23384bf007a05ac55781cb00f6029c14287530402316a053ccbd183a09c420f407b80b605bc7a480e702aa01ec052843f014d05ae105808d1bf600f4506825702d5055607384e302a9060666d853d19ad05ee00d853914e105e629b8cce82e307e421a853d18e9052e0f88a7082930fe41138f7a825f016c25c8171025d037e751814b0d9d025e30c861d1d3e3f6c31086cb0c9e07ec1de83bb0d063e6406f80e1091a05243368096828f051c00d8017007a05e43508afe82f3051c008801f157a00f40a3801f002e006c5068af682d714d437c8e0e828f0b7438a81470df2059607f85350a6e38420a3c08d0e2a188434f81470c8e14d429b8e5e8297071433940ff8c421ac434f844d04aa122c0d88193099503162eb824d0bb901363208e58807b013438a80cf0172006c5ca80b9011a013438a803d018a209c00d801715ea006c00b814b15f5031601e80b9009a1c54413801b002e2be42bc8b00807b02e4008801b003e02340268715007a089407f80c482970894170816a81ff03fc6368a6f07f6402435c846709ce307a07fc017003e2d42062c0b90036007c026871518d615e463a403d8172013438a8011003e095c01e8aa4817302e40628255039a301a062c0b90a6e305205cc08d009a1c5406280b902f603fc11286e70eea14cc0b281cd16bd03fe11286e70eea07e429b8ce516ca1ae456740b9809a1c5406280b9011a37ea062c0ff011a013438a81810296031411287750c421a3c81c8579104e2db2062c2250c421a3c81c80c51c8205e429e8e3c8297023429c814b03b605e6310869f099205e20c0c20b030209540e6875e830337ac2818c5c81ff03fc5f78181011a03fc6008345053503b62ce86190c42000437086cb0d0618cc0764181809a1c5407f81bd049206042818579181109265f98503171506f607f82fe830315e45cb417b844a0fec37386eb05063bac26b8181043d03fe08f80fe82cb07e432181cd19be1ae45654153990e14f4641414b8a6e38ea07fc08d009a1c5407f8ddd1bca402423d8467216e376a07fc08d009a1c5407f814b02a605941388503037a40241378467216e37aa0a9c17b18bd052e07f804d0e2a054c30c86d502ca09c40de826f02960922137c0570d7e15e455842498a6e37ca105c5391be1059630c86d50296319c0b28c5c82a70234026871501fe054c0bdc2712012119c01e8aa9083e37a42bc8dfc82a7023462f414ba0161c3a0a3c5371bf903fe07f811f844a19a413486ea8237331c23f8e1e81ff023407f8b3b023619e459e411b8a6a14e45a086f9167103fe046804d1bf6046c20c80ff0e29046e08d85371bc9046e046804d0e2a37ec07fc3c10efd03b60fe83c10f7e3b3c03a88dd208a131413781470912199c22f40bd8a7231aa05cd00b216d026623384c709e21392026c08d0172047c06680ff017a006c0768b950022006c00f800507f6046c0e682b9050a05640d2849f0d1e1b4c31f86551e0e02648608367015e04040268a7b0a7a29da08dc603034a0a6464440ed803605ec6118c870a7a054a05ec0050236188434786b1017a0cdc33c827117420a142658bdc817b188434786b7060a10941b3860f0ca206bc05e814b050a056481780ed038a072c0808051041614f4569414b99ce14f4674411b829605ea07fc0b9023e023408d801b190a2e5412481a5041203fc632420998f614fc644411b819a046c10481cd205e0a8c5ce85150cfe1a6c13f853f07b909fe3238b9884132e8413f86e517b9046e066811b0d6e18843478209060b140c24f8c1c84131adc05e82091c010ae630382b905b71ad429e8702857340c4170868e84ff301429e8c088493180c07f8608841314f429f8e408297001416d861b1df6052c32f8401045e071436784f50135046e104811b0a7a14fc71d42098c421a7c35e86471bed047e05c80cd0a6a0c9c104811f003e005c00d8011192609fc5718b8914ae09245c3427f834a0ae460f411f84120c9c05c8535019a1884358811f04fe2e8c24c828509962f8213fc0cd0a6a047c000864d0c421ac430c86d507f2172c74686cf1dd610c4233848509421294251845308b609fc1428b9504e20474135427f92e625bc235411f8c1e19442a58005084a0fec08f80bd06ce33041428159205e03b40e281cb020201445564209864e02e429a8209003609fc18281a50a722e2a182c53918f909fe29c86c0841314d41048c0f0c421a7c323827e841314d42a586b7017a14e46f740bd8c363bec30c86e10c421c6c11783ff0e52197c0f3809d0136162c2c681c7060a10cc3a886290e4602f438c820882a7054c6414327811a14dc73142b985c21a7c323860883cf0ffc1d140b98172079c15c81bc858b0dbc00886190e4a1b2c233900f0cd5079e05c837503cd092637882c50a6a0ee45c886751725079e05c81e7049202341a7817b0df2) (ReplayFast.packedGroup 6 0x694551407d87ca00d41be8fbd10c23f4423083e3027a05e403e83650e6618f404890048363015c08780350a8e0a540e4800b0a7e3cac13d81430e2a06c41428f19003635420d8c1b1046200f45e34231970a006c5dc41b182b22204118803d034a06c2118cc570036353a087c1c9021e08c400e8019160108c60e4810f043b2d4c00a8c74821f07240058f2b0a8e043c11881c9003a2e5c0e4801d185a3164633821d186d08c60e4810f0016151c795853f003a2e5c0dacc9518b2069461b410f8a7e072400580570462151c795824d199e0724005842f1e5611f40668e95021e128405a837f01860d9402783f3038a0e9c36d8689036a36c2126c0e30a8e0a5411e842f028609345f8426f84de007c00e8c1a84af095c00f801d189909fe6b6801d189109be655801b183d095e6b8801b18e9095621b8d54849b348c27c815910ed09261ff850e846338bc0e4801315b908b61808aa5001e316a0f8c1f1153a0034594421d844a0b0c74d81f505021a7c254866502ae1c9c09341498b2210e40a48af6842f007c00e8c3c8417082c57380151711082e00e801915c5082624a801f09f508061008a5b0036295a100c011001e2e0a0fdca850032290a0fcc1f914aa005453d41f9801a003c58041f1802600641868a468393150c0e441e58d1e1a7c37a41c9982a150c389853f03ca3a0c0e48cf083cb0a14373861f044a38420edc03519e1074e0d5882103590726393822f211e18ec36d81570d123de425441c789a63e8c29941bd8356203c0d641b1885a312202bc5431d1100de02b82fc806b11f40668035201200da0bbc53f02ed0676230821680f3118403c418b86463f4a087c523021d060e1eb861082170f5c085417d865613a20bdc3d9079d05e6230831c829742742134149803e15b20a3c3d70b0104e61ea828c825f08742d9411d89be137201ec191007903fe009839680af015c0678521029a12b40be40fb86da1cea020c1cf06e63fe4020862681430fbc0508364812f09a4774407b800a051a01ec03d00f6025c00d8c8a807b01ec005803d1e6a03ec03d80110036005c00f803d02ca03fc5068afe81ff1a8452040fb8e2a01ec01e80cd0022006c00b801f01f6307c30485a714d20f9483b83e705b619f42f040fb80363194142849f0d161a3434d86af0916066426540df88fe3c3407d845b090d01ee03d8679012e380a03dc097011a19e403d803d190205e480480cf01be337c23f8e5481bf0a1410081cb0b3a037a070cfeb099501ee0a580ff0e2a19e404b803d01c2032c25f9009203e119c23f815500f6018c0e5814881c30d4c31080010d62193425f9009203e033c248845b0df2322c02d827101c204e4097813509020aec13582850239052e0a58679012e05ec38a84bf20123a5423f8e4082f711340bd822704e208220a5c0970cf200f40c1871500b6052c61286e90411052e30e86530002193480f845b2012119c13880e10296033c66a857919d1060e16186210d3e07cc0bd8271032640bc612417b8c421ac422684cb036209520bcc0ff0e2905c6161871482d702fc054831f0631059621d8af6815702bc0554161897e055480f41539d2a12ac23e832d07a505265698a0d16d9047629e8ce681db14f45b640df96be283456540a78da61b7c0734097812e029c07680db0036037c37285370e0503b616f80a681bf14d464940a781da029c04b80df01b6186436a86e101ce059206fc0ed014e025c01e80db0a6a03fc4fe86210d62186436a808f01be0a14373902f0392071c08e89f118b6378413883f90b963a34116826b1dd61b3c21884eb08d20af47f0411da05e071c0e486210d621b9c14289fd18ca09c413582f9057a04744fd86a904610476000864d07f2172c77586cf0676047206fc2cf0c121aec1cb827107f2172c0668a810782037c58341478842074a076c09701b6025c002803d019a14d40a4853902c2051c00b801b002205ec0768af8828f051c6f841498a6a052400f801b0c0e316c3728c708293082c29c8535028f11341138e4481db0e340e940e787f2407438b8358814f025c05380db819e1c52053c08d012e14d46fd8e5d019a1b946714097828e402480f849108b6119c25f803d00b6023405380970a723b4429a80bd01b603b4073801b04e2000432680e1027204bc29b848081cf05240e5801101ce40bc614414994d229dc142814881db108c63f8ac709ee3362073c22707f2062a06dcc85159a072c100828519c502f63508154812f029c0a3901f08b6402423384bf007a016c0468153012e02f407683cd02d609c430780010ca21934070813910ea039c0ab80db02f105ae0b88a6e81db407c22d900908ce045c00f82fb01da09c43388f7d0df200047ed8e9f06d60da41fb864d01c214d44a2818281db4024233901f08b60bec53c40bda03e116c8048467097e016c08b8a0d1e6a055400580bd01da09c430780010ca219340708179029704e41428ffb10e903b660f86e70a6a10d205ec0bd04e219c42ce8f7d0df200047ed8e9f06d60da41fb864d01c214d44b28182817b03b457f4097814e023401e814702a6407c22d900902d6025c0a580bd04e2333427b8ab50af22afa0a5c0e30a72046a04bc147203e116c08b801f012e007c29c814a82d7407c22d8117141a14e479a800b02d631ac2ce8b4882d7))) (q (q (ReplayFast.packedGroup 6 0x9246a5822715260dbc226871504523612124c03100fd08a6804901f03eb119c32d407f8a8a360a018c1f500fe00c425e809b1b2900c610f808d151a33dc0188bb880ff01741928009045201fc10f4229864a053410fcd530dc63412100c107179507d60c681f50a8a2a646818031179107d602f810702a901fe25e807f1e6d06362a283251b3105562a28e88829b12f40aa8456816300cc6b480b1029a05ae2b88148829b35cc1929091177a039e23384d0816335cc19282d3016101fe03f814d1f063da423882f2806308ac2008145058619bc34c8e971dae00c205ec00b1e8902c658b8a8f177a100411580b0810f0e1404340338066363a04dc47f08b100c61ac80310135024630c86d50dc2039a019cd610066063438a824d0122009416183f9017a001c05382050d3e122c33781f503ee0884625821f02d62f1a05ec3f90df2312c10f8a0d1966143c5e3409181220fe40028205017a312a048c71501221be410082491965063612680cf04a902f60078a9681231a840484033819a08a40198715017a1a8406682c31a9e089c74d818d178d02f662582c3043e1b5c6a740338066093411483f906a602f432586b9048608f412f8d4f18962f1c00a811e84bf09ec5728333045623a205ec24d045202f46a78a9718962f1c007811e84ab312c41386f9043f0054590409181221be205ecf3500160fe4066821f1dd61b3c1dc84a106ce02f413e418d85020632126c0331b0108c61528f7c816300340588614845315146ca4205843e00fe39586ce8067363c118820504620f5c03c803f0066000c02e805905d20d345dd836703dd01e61eb907b1fa601e40018525033900fe102803300ba00fc5e3403387ae41bc862810b0066048c27683a906920e241148454846308c402c83d920f6365a118c231012a365a118c2311b2e039425d829102f6118c27e85450ba108c66a7808d1b2d06e611381b8842f1184208420587ae00941f0807906a107ee250812683df100436741e786e21c920eec45b1fa504de0088fb504cd027609b809c826707dc099415384d219a20a8c21301fa0774222413f9aba00f4706411583ce1b7c0f240b9800e008c05f82130f063ce404183e905da0542050c0192141015e00e801915e100d602b8035022a033423e845502a6116c05c85390a8614fc0f78e2303f600f46c180a11caa2b3c297813e83f702e428981ef806a0454066847d08aa054c22c84a10a8e40242a1853f03de414c050820502ae085c389824d04aa08c400981fa84ab0b0c09386590cc60f0434e8e8b16ed093601a811508fa14fc06685432012151c22c84a108aa054c0f79053014208140ab8217045a08c608a80cd08fa115422d84590942150c40c8b7a842f37546f28d430586049c331869d1d1638b20f7c7130a8607ba102c115019a11f408240a1806a0454066847d08aa054c0118009056e0e0405041158a86045206ec13b01b907be01e8d9483b700642bb41158a7e04520d8c1f7056506967ca84150d1d05de80484bf203e0bf42f480c4822b04546784133838a161a08ace830a8e00d408a8f35001638543748dd4822b151c70a8dd50dca350a05cc03500ba105c25d83b680db006440c40358a86305401a80b90a860d7c03683d901ca3a2205cc5431d1200d429f80b90a8e045425d8e950a8604cc0bb8007000a0ed41db856107720d8c229845b1fb632f466585f1196d04ce01a84bb022a14fc2a3840f02ee001c1da83b71eaa0ee41f9836308a6116c15483f102660bdc7ed842f1eea348a0bbc4bb212205dc1b183ae831315ac5b041858dd23982087c01d00322bea05cc0b9021e150c0468e88821f043c05c803d00ad05e601e8e88817302e401a835f00da0f642a380e50a86376201ac0350a86398a072c095212102e629f80e501720014001810f0a86041c6cc410f806a150c6c140b9821e039400580050172015a087c0e50a86001400180350a8e36fc0838dd881cb039408785431b31043e0728e850a8e03940878179019a033c5ea8bb70e7a2ea20bcc10f0a8e039406680cf02f2007c0c241799b66334463b822f00361b9a087c0e5021e150c60c410f821e03940bc801f1e8a06162a18e19028a351a0bcc5431c6505161618690821f00d407285431ccd03960bc810f011a12ec29c8e950a8e062400380cf076e430c83d85430286104c0f7867708a609ec1548313030a053c24d8133197605b407282c1028a0814199813b051d062608784bb052242442f78475018a06240bb8409075d043e087803502f2151c2a18d830a8600d40d281b08393138406241a58b8a2d2c00b8d68821f151c2a180350392033408781a483930f6c5e841a5995e00f465c410f806a033406787150392050c310868f0d3e14e40ac810f034a19bc6ac8d9f0eb637da0e4c393007a06d6621801d1ad105e62a18178836302e46df4179822a00d42a38178821f08f414a81a506f2043c43b41a59b760b446bf41799b7e00f46c1410f858618b46cf40c7842e095201ac543006901f66b68013152900d602b810f03b6072402b810f00fa07e401a81c900160df47de8461027a111c01a80c70662097c80086f281230c542e780110036290203ec10f00ae07240058547036201f429f81c900163cac0488179001e2e5a0bcca6314ba29643728a5e812306d40078a8915b2) (ReplayFast.packedGroup 6 0x1362a086190dc2035c310869f009a1c5482a9009203e119c22d84d103110636310869f031a15142078d470c8238620c6c57b0c421a7c0d785451c2a07fc3208fb90e8d052e0128e2703ea01f4012818d0c421a7c0a590550e2a19046f1414b8c321b84710814b16a10636012807d0a8206340cecc5b18e231dc0a2857b186106360d782710b2e060c82a85450eae38b40a28de483072d3c59b8b55028a15ec586414b87f61c62072c463097603941e8819c804b09040fa80250b9a188c85b842507721284233836704e61162012c541004901360268dfa8103033c7a2402583ea01f429d802506a606341f0808103821c5482a8b631bf61674642408180f208dc1f683d70102205427085ed03060cac0a5418d83ea01f429d8025031a033c82a8f4516c637ec7298e5903a239741038356831b063438a81c19bf6051472e418d831a070468b418d849a383c0c68e78849b051410ac5451c2901f610a807c82e3168c840407d848207d403e817107f6033c377407d80fa07ee2a28e6283c72d9429e8b6083a310041fd8e5c80fb05c40fa807d0af6186456f86cb1c6212f40678fef0cd5066e2bd8e16826f0ee416c407d82e207d41a9805f0af601f42bd8e7f045207440cd81ff026d074628f8b430b2e382a0cdc19b14a6165c56a407d8a8201f20b8c21502e1032606482f104b505c60b88bb302e207d40f18be30586186430d8c0114ca1c2c34d86410b56074429d8c0683a30dc40e887db0ab21f1c2aa41e382e207d40f181fb0c32299436582d90cd60ee422d8fd3182d07ee30d8bef0d3619046058079182d078e5f1817183ea07ec38a81e3028a09341fd854115ae14ec0b8424d8a8239720f1c1e31bf62abc07f82528123024437c41e39bf6378c55783fb0fb6380c29a8e0f0122078a0eec3b903b907ee12681fb03ea093c30c86cb150e0b6433583b908b63f4c6a2424f9a4215040e0c61b0d3634f47dc8d4500f20702126cd1703f707d430c86cb049e0954126866b08b60b641dc8fd306720b1400381fa849b188434f8641028a15041618e2b0b56093212ac1450a822b5a127caaf03ea093c129c5411c1d093e20087db0491093673c824f16e9092629d8e028483151460a41a198021be4607403788b200dc22b4047808e06820fdc54503f508c601a8e4c845312f40678f830ba618340af421fa01200dc80f41f5806a151472541e99ad6006458e40318a8a00c20cfc01b0df106360ff84ee829312f404e41198c421bea018c0351c9600c42a080330292063412b8149006215040198119031a033c38a853b1d0603341fc8f7d0d9e3bac23383670942114c03d845b03d205fc0cf880316d907a66338de5092e38120c6c18d003632620c6c54101223a0a08cc541006614ec7398add0cba3262018c0351c9615040a4803103d238540a4818d141a14ec7398e8316f60464717419f98ea067c5a9418d867205fc0c641e980623a0c56e81e387f200443774119878204620a4c1e91cc601740fa8e890976031c29d8567029200d47258e7303c638ba104c0351be2378c1b08e02840300d47158e4506c239ba0fdc03504ae38cc39a81e31c9d07d62a08035006635f20f4ce63006a01742a081e9019a3a2425d907b076e3d5420d87630a520c2a0f4c3251d1106d60198d74831f0dbc114418d9c5e1a845bd417f802e16c20bad0a3209240720a3c3bf05b102060a3825d010105c63ed8e6e82cf0f247e5412f817e00841fe4123817e0084025410b86e2090204dc0cd0135036e01980d1806a35ea063c32504a6025205ec36d05cd02c60668f5880ff033c506847f1e1a05bc32b40298052033c017846100fe116425a85d5010f0f8c0c7407f88ee021c068407da0de07a40858123085500ce019803100fa01fc6c780b1018e05d46ac83f91006358c29b8d5a816303346ca80b101b61b942a28d4e8163182c13786e30a8a32a203ec0310066364c6b78d65017a36640678545043d00c605880330062357c6c8807d178a04bc6a6827f044a1adc3738715101a32c2097c0310a8a364203ec07d1ada0c945068d7f03b62c7a03ecd6d00fa2a541b786190daa1b2c14f40b19b2600c60188d6081330f042e54031806204bc0588bc70456059c04c845882cf128425f817106b904be01880331ae61be405ec01d189d02c60188033016228346b7856d0df102c637c800b065e04ba056c45908ae031427082fc80ff00cc6b74031806600c40568caf036a1ba403f40ad806202c401980ad02ce006405e82d3020e05fc1048517160902f60b380bd179632d428b8d0482cf002c7ac40ad816202b40b3818d011a424423384d10e4a2ee41b6853b1785059e25e81671fae13420b3c05f040102b6058840f015a017450683251a0a2c9462782c31d8a12840b340ad80ba0c9454d8d0506de1134161861b0d9e1c94110866107e6119c056815703f611620b5c4bd08ae116424884810a0a1bfa0a6c36f013b11640fa8456806302c4018801d188600cc0b58013025e0b4c54d4031813a00c45e0822b0802113411887148063027401887150dc601fe03f8d4a806302740188a0d02c2361204ec031029a02740c684bb2122026c23384d1179106366828145179502762b8805f020e12f45928bcb189e100411587ff0cd23b5c04e414d806215c40a68325031a087a018c0b10062)) (q (ReplayFast.packedGroup 6 0x2c46a08cef09de04cc81740a18046047c0508bf91c9e3cd405884bb1a56336c03486e51c8d028605080ed0a7a39143748cd881432fec29e80b11c921ba466e40418026008c050855d01ca0104087821d169614f45a7825d019e033458686e50ac1043e00e810f160214f457e81e501de0fe4369833d06b1010600c8015043a31b429e8c7100820974372860681cb039457c801d1691039600c801518d50286009811f014203940a4828d0a7a2fb45758bff078216fc0d240e58142047c5fb40a180463cd4072814901422dd429e8b7a8143052413e86190d9605240118f350236054c050829906da39ca0a9c4c30a6a07dc2778d3e8143399c0508e76823714f408d82990a6e0db4737411b8c3a198c6a08e61192e0b0c09d844d0306076c090822107e6001c7d840e596b6039470f8d1d18d614f409d8e1b044e1b94092811b198e12847ea40e59c9638e429e827b1c8902861b680a080cf019c0724111804607842618743212e0a6c7b682b10221015e02b8b0c81cb008c0f084c3071a425c7b6804e808330c463880cf0af6097463640138082004c56f8aaf01ca00ac01a8095159a2b1c080cadd0482054a072c2f7157e14f40a48aba808300d4020404386ce1bda020c0e50056010c0208e1701bf385429e80951be2383c01f8dfa8087039402180df001e003457f40df80560004310862f0c9a1a3c0f28e451d06324c29b8e6f0c723e5409a828104ca037a021c5350a7a07e400086210c5e1a3c7258e731932073c1b881e70c723e54021846719e20a040808648837b14f474440e58026378c17b8013029209f204ac079012a039414841b98a7a39e201fc3f9007e172a0d2c53d0a6e30120c2cc0f0a7a30520c0cd3d0a7a350a09acceb0a7a33c2084c1390056017c25e81bd05d620140f48134820b11fc08240f18dc21b545f18fe31bf5032e0658f44813b177c26a81308083003c0068af4807718840f28b768027004c0c2803b060200d45538a4d159204243748a8301da0a54560400380060014083403b806a06140098df1060200ec180811f0af612ec310869f00822fe469580690c8e391a020c6210d1e14f429b80ed046e0a1437481a51c7900ee01d8b5d0a7a18840208b58807700ec63c8e3b0ffe14f43448e370a32027471a403b8782076c26080d31f96001406686e108b609540c087bf050a40bc250803b08a6119c0784185802608c2076c4bb0135027671c86190dc20ce43df84a10a6e391c12980050159004e1808013013a292452a853d0292294204ec013013a03b4180814902a62b3c56c83c10a6a16fc56941538a7a2b5a0a4c62100831a3c02040ed86022aa41e08ab10b96096a04ec09d155e0c0408f8ee30af612ec0768a8914ce191c0348ad881db15ec25d83010a7a14dc04d80ed0dd2191c53f40ed95a2298c02e8360813b0c045598a7d15c214f43ff8adb0d12010611381530371004e1808013013a05241b786210c320004392868f0e121b2c31784670686116c22a800504aa078c0208b750a6a03b20a4cb3b01fe3bfc5a2409d86de02745a38b7f0a7a05245bc86e31625004e1b783010026063c04e81850533188414f86b1054634b4142902f09de0a942654185813a0dbc14f8dfa813b0dbc25d809d000e41ec14c83b680270c0470b82a906de1cc4009872505b21b2c27983c1078a0f1c1a18e671452289c241853d030a11aa154c36f0e62004c39282d90d960fcc23383b90686116c22a8007076505260678148810b0d840038084854b07dc0e2826d034d0a8e39887250d96119c1a1900908b634b422a8453058615d42f3429f8782186439286e10d96119c3df833f0942403214dc1a9212e3db4025429987e60ee4221401380261aca14bc5371d110a561e08188851f084c3c185ad2105059e00c81668297004c0a58626821b0db4086428d9c2a2dec7178c150032047a141d01f1a2d09fe722853d1c9509f6717853d1c5509ee01a8019078209ce374818919b109be0f283f90fe903be07781e484d33fa428385d084cf08943a4425f8942026a0c1c01907821cc419a86e1030509760f286d30dbe1bb2042c01901090106009804084b714f4556424b84963afa12bcc050c8e2ec212ac0130be1094e00c85f080cb0f9c10980fd213e15fc03281ea849b0934130424f85862442126c3e70a21092e7699030848307941fc86d30dbe1cba11bccd51506146466b41bd835a1fe40de8259026907ee0d687f903ee0714778418f8026063a08dc035023507a6015863c83830b240f4419d849600920c6c0331af100c6018802481bf033406f4189819a0aaa042c7310109060e25083a082973b740424145806a030e06180d7806635ea061c53d1b2902f630c80848123006c04840858d961b5405e402583ea00942a0803280fb15147174025804a006c026c545193100961208541009a07d401281fb07f63bac85b84250942119c22c80cf0a761c5403e836d1cde0514701407d9bc60514715404d8a8201340fa807d0a8a3a0a03ec6190daa3afc12485450a76103c0a28d34809b01340fa802500fa0d4c04280d703050216010905500b240ac2b383df096210ac061808481af035c2ce819c81af18743278de118b6134413884671bce12ec2bd84530e423452026c04d0a8a39f2026c14b00fa07d40c686190dc2035c02685451ccd) (ReplayFast.packedGroup 6 0x1b84368870e802700548094007806a011c6328085008e001c009808301aa016425d827720f63d541db850b07720fcc2158de31be2110c00e8aaf00820822042c0070026020c02c84bb04ee16641db40839c2e011e00380470252004a023c0070026011c64d8c9905a603b429e859518561b94649406981aa0252023c0070026011c118803505a615ec06680a11a521b9466c4047808e0074009800708da011c0098027003a3a2429e85f11d09011e0038013008e00d406a8e1c808f001c0098059008e0b4c13b857b0976035406683b70b32333469086e51c55011e009800700b2009c71881bd1cfe0f64766813909b208a4742804706ce01a460b838b1ce900de06784bd01963cd401b4069810e1bc4064404788c208a409c83d905e6057c1d480c10819001e0038dfb000e3194042801301fa07140348035008e001c6f18be31be200741fd90b71dd640bc23384a10bfa1162034c01300aa011c0038027010a1e0c07e8213038a0abc13c82ed00d2020c11680af006a378c6f88aaf06de1562042c007008e00d47058de31c2a37c41df801d0a7a172c7074047800e37ec01a800718ca001c6f880850026011c00380271c162f8c70a80f107f60b8429e8f810e36383c557822f00a63c6c7014047804e03f410983e7008e3f4201fc00f007d02160038c65010a004c02a802707ca1c1404b80bf1e6a101c09e907700760e1c1a385f308a5025e0038013004e38546f88aaf0a7a003c01f8e0e810b001c70b405782d21a9a020c02703c21d0c84b8123056209e2003c04100ae001c6428e211802007408f404180ae001c00980271e6a414c69682c3190a38842fb801d050a0102038c0cd20a5015e0098027035e01c407e821300ae0f9c7e88f39008d01c6009800700e202140298035004e06bc7318e391cb23004729853d03f6089472e823d048607440d985af06ed021673280b11cc501c60038e63159a321429e800f02923972034c055091d001e0348013000e009c07e878303be09e479580b9006a0fac17782e300e238c464d8d45182e007435b407181fa078410980de800f004c0348007006a01c472580a11c3a31fc721801d077e09ca038c01300d2001c0388027010a025c04c822707f203bc137825d0be2079419e80cd0c7e3484666903717dd026613e81850302047c11283fb0586007476f83bf191d025e35c821e810b004c0348007006a009c50680bf1e6a18ac066813d06ce09bc09a8181050a0b0c74d822101523a94190843d01320e42038ce311d12326c73f83bf003a047c7e5855f0312305c1b38316800f014c01a80270156001c7218e4b014238fc0588bf707fe0212003c0270482001c0c282e10d1e1a7c04b8fae800f283403880071d0502ae01a80aa817302e450640df8bb215f42c78150816301c45064085822a0d5c7f987071f41001e06680cf000e0f9401380bf20ee101c09e834b007604741c3850908a501c606680cf07ca009c05f9077080e04f401d811d070e11dc229405380a6130c1d686f080d3004c0d780690f0603f410981b3055e3fdc13c855705de15f2034c0350026009c034808518fe02140388c8f028e31ca042c035010a2b1c007862103ca028601a827e810b01c40078f810be21b2c13e836f1eb606e473e407181be2b5455e83bf01dd01a601a801300d231fc01380a080d302c401a8013004e03940078069038e09fc0078069004e01c43828135050a02147cf82c308ce40240c040e5806a2b1c013810081bf2b5c29e8adc816b0cc40d981d28163004c05880fd0f060abc0d781b303d60a3c02b80351c622b7c72680ff1d0902c601a80b11c9a38c456f81471cfd02c601a80130157393401382411d1214f4742409983c204bc08840859f92183c80a864f0c6206c2034c02b0be1019639982590ff1015e013824d00c9010631090150d1e3ff201dc3e5096602d41c386a4802700d401d801318ca00545a140138076004c011804101be00ec5a1803b0082004c6f88de31c2a14f4707806900ae02147014069813237ea02bc57b09861d0c68b8c6503ee09b427f861b0c9e18d475d81dd1d8d010670b803b8026008c01d804100ae025464d801516f9015e02080130076008c04a81bd01610106009803b0046010403480ab002a015a055c0230143321464c82410a7a324a034cb5b002a31fa020c03b0026008c0208b5b00af2dec5b1853d04822dd2020c0130046047c01d804100e2192c02b85830a7a06047318c99058604ec762844d040a186c772822107e60e7c31a806880e33004120818480af008c08f80570292187430d8e5d0302324c3318635040a0b0c09d8ec5089a04841f9839f044201a60ab80ab00e1015e067864b0341010672580410a7a31fc6948e450276089c374812504be3362020c64b17ed00ee009804100761574072806900ae087400e8b0080af15ec02b82c301da14dc2b080a1050a088c10540a1897601741db83f316d62bfc24b8b5080d315ec00c8015043a30c429e80ed086a0c442b0403b804602840878b7f0976071c57680690075043e011853d016214dc0e38149021e2baa050c0a1035e047c08d8e890af604cc2a484c303ee13bc0a48d3e826712ec034853517e20214604411b823e14f4058857b0a6e0524310869f021e2fb40428256821f017410040b1823e008c0a48c131e6a)))) (q (q (ReplayFast.packedGroup 6 0xa14067804d007a006c13880e11a8901360028007006a035c29e8005000e3652002c07b006e013404480050a8a14ec739400580620194045836706da1514002830900f210746f240058062022c1b38545000a088456e803100e6038c07c81d90105001616180050a7601cc071844d056a1a7c3328add03b2014403c804f0a8203bc0a080f508a6098c08384a101b1022e2a28005006214ec03980cf01c62b7407c81d91de638542a0826d03ee0b0c24586990d3e1a7474b86650d5e0d6c1358467050203ac07481c3024e094417284a1215a114c1d2815b0f961fa42a787ea80cb15141b8803100ca3852044c087019e350a043c545006d0136026803680cb003c039800509de3e8c03240838526070a03dc1f5006d01e603980e301f20e9478a4073819a019a035c3310652086c84f406780ce00dc2a28cf080cf001c659803d19e501963a7800f0fb90186646874f15a5014e02a80530a8215140bb405380a601760188055820200da029c03f201212fc01585410a8a3cd413080c50bd63dc404e81e9058e0834078806f0b3608fc15381c280870f0c0304003818e000c0498094807f001c01b403b83d21a841758064806f3754010853d1ba100866d280210076353c01f8011006e2ccc0fe84ee806f00d46dc803f0076353c01b8cbb019a010c1628dae808700dc65d80cd006a36e401f803b1a9e004403c87051b7a061c5e94037806a36e401f803b1a9e00440108da505ea2f4c02a8043006e36ba021c03f006a36e407f8dbd0086375a01fc0351b723694010803b1a9e2a8401f8daf003e014c599805d19760bd45e980010cf6315c27780870a290176066845d0df236f2029cda50076353c0fe803f1b5e007c2778020807f00d46dc803b1a9e00de03c80911b79008601080531b79008601d8d4f00ba36bc00f8d11007e00d406784bd1b7205345508021006d017602980791b79014e01a8db91a2200ec6a780cf033e315a01fcda50076353c0bf8b32807700d46dc803f1b7a00ec6d78dd70976014c5e9805d20ea0edc62b83b907e6007419a40539bae00fc6de857b1a2212ec01a8db9007636bc2c18053197601ac04d80cd21220a440e4826880a700d46dc84011b4a08ac6eb803f1b7a15ec3498d10808704dc83d403f807636bc0218aa1007e02ac041403f807636bc01f83b9077e0f046e68b33004e01540454043807e00ec6d7804300a60ee41e0831b1665014e02180351b720fe4011803b1b5e375c1d186db0db23a5c31986c3021a371c0f084c30e5a07dc599801900e602bc025804f093a0d9c1c78355067e119c22d8398808700d46dc83f9007e008c6d2803b1b5e37341df90790dc218940868dc7098607dc0f982c31e6a344201fc083007e2a845e983ff007636bc0298b3300860ee41df8dcd0e5a03f41098dc7038a05c42bf4043807e2a845e9803b1b5e369481e816306da010a029c03f15422f4c1ff803b1b5e369400c83c12052058c021c39b1b8d00fe01d8daf006a03fc6dc403b810600ac6eb85830076098459980691b7a315c1fc8015040900ee6e6803f154200ac6eb8da500d236f41fc806700a6371c2d2803b07ca033c0668d111976143c0538bd3008641dc1a3807a807700bc230803b141a11645e98467099d019e6d28dd700d236f401f8aa11666019c10183c302ea371a01fc02b1bae01a46de803f18ad020e01a8db880f3315c09c8da51bae01e406380690af6024c0448bd30432020c688814f166632ec0a1815902761fea021c7110e1200ac39c8f270772010a083c10711b623642a688ce820f041c48c85511229041e2a9891281970c1c21482ca8167067413c40a98206305a02fc4bd00be033c86282290211022606684bb01da0a44848813902f61184205826880d7033407684bb067204042b2806b01590186101817480930334015802f0012118c065852500c2412c1f190230896022410780b3019a00ac017846301960f8c811854104c202fc82587f9009202a422780c4816709e41909006811300ac399909f01110186066802b005e118c06585250a82018480484bf01661ccc0f4909f100a04c413c84d505de176a059c02b018a17447b8820d01aa0274059812b01de03da054c0cd01521162081cc150a8a2f4c080c007007a051207cc1d90e8103c60d581ad0422166a05cc0b91b39032e066847908e2032a06ac28701a902d60e980b504f207ac84b40ef85623c12072c2a70a19037e03480c7004901a60018068811b001c04640d58512040a065c21708a901ae08b829105a60c94083909108ce124422d853503160eac0658dc300d62cba065c18b097616dc2ff82388183385c01e80071ac102fe75e8fe70e6502e60038d57007a37d2058c0071b0e00f473a40ab87f20dbc75440a1806a00a605080ab1b7236945508011016200a46e68dd10216371a058cd11016213ba055cdb91b4a02ac058c1ff1b9902ae7d48aa109de344406780b101721be405540b99b52063c6e040b1819e15ec25e814d1b6502860c880a117a637446d28dcd04561a0434f86210036315a055cdcb1b76157c6d640a9896603e2050c0bf00aa008479a8a0d019a028420280a8814305f411d831f080502460488c568133001c06d4097800e0512043c1f7038a007c3a582751e7102160038d96810716f42c44047819e05aa020c3fb0daa) (q (ReplayFast.packedGroup 6 0x15c73d40138a8a000400e8c90801f0db40038001165e372c006807117a607bc00e8c548007002c19c80010066007c018800f00062cbc0508dce800700f400181cd007a000400d85331819003e0008dff1b86006c08f8c0280170104006800f00160064000801306da01140118f0d08fe026c22d9009094212f40368e5a808b00040278d0c8083003c005801900021514009836d1a76008e0078001001a006403180230af6058408184510d9d008e00780011d01004e00080231a5e39b480484670025008e00080151cd1004e00680630002160c2688015180639b40b08d2e801f002c0078d170026066c6fd40138026116c0694013801e002c1418e16801f0f2400c82030ad6004c1a0807506d20db431b869f0e2205742dc82bf0ade0b542668247001e16a438f873f0bc5003e34f845b04063b0c006800f1e1a39ca009c01900260afc31087108027059c0dd87450e4618a41e482d900320da41b6801320223fd2009cee30406057412280bb0c423ee43888f5d0add002e00580130a8a0064000853b017a39aa005c0130a8a002c10183c90a76008c34f85c88047006431b86c91d8e3ddc6464013801a002c00c80010026001c37184ef040607f46c6853d1b11004e0008dd7002636f404880ed08b615ac6e74013801600641e08189003200046e780950c4a1722005c00b003202f41248da10a6a0052005c007018a002c6b2808d1ab1002e00583c9007a081c0098c688017001c000813e8013002c03d4003839a006c5f18de70496384a000c0230002375c004800300023a24058853d0029009e01a80b88007000c011c54500023a22004c03500023932001c0011bae0214000c0350002030c0238001807e1514000853b004615042a2802b0006012400480410089008e02e802700aa150402581d901fa03e484c8545004602b413c809f095612cc15880f300e5012e0ec80fd0046002407c90990166008c0ec8044804f014c013805d000e012c048845b00b214ec6ea40599ce60ec456e4053804e017400380530a823752029c0271cc6012c01380351c963a0c07f8adc804f012c02e85450a6e14f402980270426427c05a4053800e07c402980ed0019014e0038dbd00a60f040c4800c80a7001c01a8b2b166203fc523404b80fa0152023c03d006200da022c1a9212e06ac06a81c300de028c06c404183b207540eb802b005e43340df82d702e6019201cc1910062006c0208da28037004400381790065004600680151e1a11fc0238087000e00cc01e8039008a012c00f80110036005c066404b801a3c3423f803900961b8c01e8de7017a381a022c00d0a8a11fc03f8f3500b605bc7bf81a3019e0a2c02280a5019608ec195812c809700f40478d1b044e07b46928d3701ae02aa01cc03d001a014423080390096005c6a286210d3e191c70b404b807a2df201cc64b0071011e043800701ca00ca020c0411b7a007c0634041803e039a00ac53b006e0054019803d052d0056003800f8a7600da006c0f50a8a000607a853b01ea00c40008083182a03d408280310002012c006800f002a15040458e871c6639dc1b681ee802b18640208e55017a388a007c0f5020a00c4000804b001a020c02c80e91cc5003656e800f1931000607a8545000203d40188b7b00322dec7178015001a01dc53c400181ea041400080eb008e000c2a08e63018e3a0a023c0eb1d110006000807d01e900060008053008e03d408280bd0c361b740758e55078240742a08e70808f14ec07a400181ea14ec07a810500621514029806900be019c05e80010c5e00d40238d3509de07dc569836f00f207140304079834e09b406e8c8c80bf041405e860f1d2e03d401881af03b2008c29d807b00be02041618bb11a6e01e423382cd0e9901a607a854501ea041405e853b1c09014e5a180f5020a00c45be805300d215045b180c716e9014e5a8810500021b0c029836f0e4a03841a14053820a02f407a853b01ea00c45278b6f03b2008c02f82c3161e15ec0298b5f014e2d9a02fd01503ee06a202cc059004e017c1ec813920460324225843d0892057a03bc02b0a8a027c017404b83b2009c0048ef300ee012c077808880df08cc11a806e820b00d40758e4a813f076400480f905260e9404f81c281d7151407a40e7873a03ac6eb8bd301ce01e207ac0370182019c01b80f5012e00f408285351d09041601e86e901ef006c64d40f5800e0514058c03d1936140c05840f1803e047a075cdbd0126375a02bc22b0c32100430786910e3a015c2c640e98c32010201dc1cd06da044c1c186cd0e120a84364846700763e62072c03d1d090386233803b88b601ca002c005007502f600280bc81b300140724041800a010206bc0050295033e0028104815b001405640cd800a0592063c0050df1031600281da815f00142b840ab800a1a52053c0050abd027600285f8812b00142804093800a0c92048c0050521022e00282d2805f00140174089800a0ab2041c00520a501ee0028f5880f300148484073800a1152032c00501ed014600286a080130014004404f800e1c52026c0071b7900160268005007a385c0028007009e312c0028073050a0144032807909961aac35686890d3606dc0ca848a80f30a140cc819709163a3c0db406580e60a1427780e1032640ba028c005007a1c34027c00500e6) (ReplayFast.packedGroup 4 0x3a0c04380e5013100260048033000e08546d240099c0606440188037039a00047078e0b0b4a0dec00d80a8800700d400180090016003c70080131b42001c019801f014e37dc00c823d17ba08bc00e80af155500760038339005a072c1b7839502da230200cc00f0012004c6d08007007200ca009c009001e002c0018031002602746fb4013814e0074630400f801600240018035002600c42a28083013a412c05b80a91ce2395469a822b001d004e00180130066007c08c4013801a038c0058009000e020c6e28bd300ae0074629400f85861b1a005c00900162db4005800916d22cf419c800d0022038c2a28ae9165a015c00381c08013004c001800b0012003c00c8b31000e006c01980f115d50066007836d004600645e980111669003e5a08019164d0026009800b001215145a240098016000c009836d0672151405e801d15fa008c105800f00122d9200cc007007600ca009c36d0006006404180a9053a02740098dfa804708ac181401386da0a740e880131cb900660198031006e00f40e681130d0e40e470b801b04cd004e11580fa801f0efc08640038006001c000800f1b861514735400f8006002c000836d001e006459f8e090106004c0f78bde8033002c001800f0006002c0008545002600640418b72803300340718001182a))) (q (q (ReplayFast.packedGroup 3 0x4024250800b000e00f4068400b800200d46da8d09049e2caa004c035020604041ae82c31a11000e01a80031c8a002400580070041002e01a80030012036c01b803d1c99002600181f4800b36f4026803d0369000e00780050012000c00680df004a15140244003801e15140018e2e801305540074005801e0554007800900a20004018802b001a0044035802f000a118c05f800b002643340ec8ef321323ca40e1401380ca192426a844f0bb5002e004800f006200ac0178463000202fc0028011061d00260018009001e00c4041800b0002004471980931c5238945a980431c45003e007803f0065003e05880368017) (ReplayFast.packedGroup 2 0x14000803d1cfd001600280368007020c00180051baa000c0bc8d94800714f400140058a82000e0018015000a14ec0014005804e00d40028db7000e063401e8e48800b001401a8e4a800b00d4726800d0136128423f8001006a402425d80050012002c03880db007a00a2005c035001a026c25d800508fe)) (q (ReplayFast.packedGroup 1 0x12000c0050002001c0ff8003020202a407b84d2800700140808e1700120014003803d00062df2004c001000e005c08c4007812e0012000c005012e) (ReplayFast.packedGroup 0 0x10182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24987 : (runProg 6 (evenMask 217) (s24987,get4 s24987 0) p24987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h67 h74 h85 h89 h105 h115 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have good : Claims4 f s24987 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5061,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1103,(R (R Z6486 u59 59) u85 85),Z1103,Z1103⟩,⟨Z1996,(R (R Z7149 u58 58) u122 122),Z1996,Z1996⟩,⟨Z3260,(R Z7674 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z292,Z5235,Z292,Z292⟩,⟨Z1360,(R Z6767 u85 85),Z1360,Z1360⟩,⟨Z2240,(R Z7266 u74 74),Z2240,Z2240⟩,⟨Z3493,(R (R Z7848 u59 59) u61 61),Z3493,Z3493⟩⟩,⟨⟨Z565,Z5712,Z565,Z565⟩,⟨(R u32 Z1580 32),(R (R Z6915 u59 59) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R Z7408 u58 58) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,(R Z7037 u74 74),Z1853,Z1853⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7543 u58 58) u122 122),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z6614,Z1148,Z1148⟩,⟨Z2023,(R Z7179 u74 74),Z2023,Z2023⟩,⟨Z3326,(R (R Z7745 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z330,Z5265,Z330,Z330⟩,⟨(R u32 Z1430 32),(R (R Z6815 u58 58) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,Z7297,Z2295,Z2295⟩,Z3525⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5895,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R (R Z6956 u58 58) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),(R (R Z7450 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3828⟩,⟨⟨Z920,(R Z6210 u74 74),Z920,Z920⟩,⟨(R (R Z1893 u5 5) u33 33),Z7062,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2837 u117 117),(R Z7572 u85 85),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4861⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5140,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1199,(R Z6714 u74 74),Z1199,Z1199⟩,⟨(R u112 Z2065 112),(R Z7206 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3392,(R Z7785 u59 59),Z3392,Z3392⟩⟩,⟨⟨Z383,Z5330,Z383,Z383⟩,⟨Z1480,Z6848,Z1480,Z1480⟩,⟨Z2341,(R Z7339 u85 85),Z2341,Z2341⟩,Z3620⟩,⟨⟨Z679,Z6010,Z679,Z679⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6978 u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7485 u61 61),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3875⟩,⟨⟨(R u115 Z980 115),Z6318,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1931,Z7087,Z1931,Z1931⟩,⟨(R u115 Z3042 115),(R Z7611 u61 61),(R u115 Z3042 115),(R u115 Z3042 115)⟩,Z4927⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5186,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1245 96),Z6739,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2164 105),(R (R Z7232 u74 74) u85 85),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3445,(R Z7814 u61 61),Z3445,Z3445⟩⟩,⟨⟨(R Z484 u9 9),Z5426,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z6883 u59 59) u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),Z7373,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670⟩,⟨⟨Z739,Z6078,Z739,Z739⟩,⟨(R u115 Z1797 115),Z7012,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2674,(R (R (R Z7509 u58 58) u85 85) u122 122),Z2674,Z2674⟩,Z4742⟩,⟨⟨Z1031,Z6410,Z1031,Z1031⟩,⟨Z1962,(R Z7114 u85 85),Z1962,Z1962⟩,⟨Z3158,(R Z7648 u85 85),Z3158,Z3158⟩,Z4992⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5065,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1119,Z6546,Z1119,Z1119⟩,⟨Z2004,(R Z7161 u59 59),Z2004,Z2004⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7678 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z297,Z5242,Z297,Z297⟩,⟨Z1403,(R Z6791 u59 59),Z1403,Z1403⟩,⟨(R u48 Z2253 48),(R Z7279 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3500,(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),Z3500,Z3500⟩⟩,⟨⟨Z588,Z5744,Z588,Z588⟩,⟨(R u96 Z1601 96),Z6922,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7414,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3799⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6158 u58 58) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,(R Z7043 u74 74),Z1858,Z1858⟩,⟨(R (R Z2808 u51 51) u53 53),Z7557,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1162,(R Z6627 u61 61),Z1162,Z1162⟩,⟨Z2027,(R Z7184 u74 74),Z2027,Z2027⟩,⟨Z3335,(R Z7761 u59 59),Z3335,Z3335⟩⟩,⟨⟨(R Z349 u67 67),Z5271,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),(R Z6821 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2326 105),Z7307,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3540⟩,⟨⟨Z651,Z5954,Z651,Z651⟩,⟨(R u96 Z1648 96),Z6961,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R (R Z7458 u58 58) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3832⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6238,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1899,(R Z7067 u61 61),Z1899,Z1899⟩,⟨Z2865,Z7589,Z2865,Z2865⟩,Z4906⟩⟩,⟨⟨⟨Z187,Z5145,Z187,Z187⟩,⟨(R u32 Z1215 32),(R Z6719 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z7211 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3397,(R Z7793 u61 61),Z3397,Z3397⟩⟩,⟨⟨Z404,Z5368,Z404,Z404⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6854 u59 59),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7354,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3639⟩,⟨⟨Z695,(R Z6022 u59 59),Z695,Z695⟩,⟨(R (R Z1759 u97 97) u114 114),Z6992,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 Z2626 115),Z7491,(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3879⟩,⟨⟨Z991,(R Z6342 u59 59),Z991,Z991⟩,⟨Z1943,(R Z7093 u59 59),Z1943,Z1943⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7621 u59 59),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z4940⟩⟩,⟨⟨⟨Z262,Z5202,Z262,Z262⟩,⟨(R u57 (R u25 Z1267 25) 57),(R Z6748 u74 74),(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨Z2198,(R (R (R Z7237 u61 61) u74 74) u85 85),Z2198,Z2198⟩,⟨Z3451,Z7833,Z3451,Z3451⟩⟩,⟨⟨Z522,Z5513,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6895,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z7386 u59 59),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3684⟩,⟨⟨Z747,(R Z6094 u59 59),Z747,Z747⟩,⟨Z1819,Z7023,Z1819,Z1819⟩,⟨Z2749,Z7523,Z2749,Z2749⟩,Z4751⟩,⟨⟨Z1039,Z6434,Z1039,Z1039⟩,⟨Z1970,Z7128,Z1970,Z1970⟩,⟨Z3192,(R Z7652 u85 85),Z3192,Z3192⟩,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5069,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z6570,Z1139,Z1139⟩,⟨Z2013,(R Z7168 u59 59),Z2013,Z2013⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7683 u59 59) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z308,Z5253,Z308,Z308⟩,⟨(R Z1408 u89 89),Z6797,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7285 u59 59) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3506⟩,⟨⟨(R Z612 u74 74),Z5767,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1608 96),(R (R Z6943 u58 58) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R (R Z7420 u58 58) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3816⟩,⟨⟨Z883,(R Z6178 u74 74),Z883,Z883⟩,⟨Z1865,(R Z7048 u74 74),Z1865,Z1865⟩,⟨(R u115 Z2820 115),(R Z7562 u59 59),(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z4816⟩⟩,⟨⟨⟨Z154,Z5110,Z154,Z154⟩,⟨Z1172,(R Z6670 u61 61),Z1172,Z1172⟩,⟨(R u48 Z2041 48),(R Z7192 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3352,(R (R (R Z7767 u58 58) u61 61) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z354,Z5286,Z354,Z354⟩,⟨(R u96 Z1451 96),(R (R Z6827 u59 59) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2332 105),Z7316,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3560⟩,⟨⟨Z667,Z5970,Z667,Z667⟩,⟨(R u96 Z1652 96),Z6967,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),Z7475,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨Z941,(R (R Z6282 u58 58) u122 122),Z941,Z941⟩,⟨(R Z1919 u97 97),Z7076,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2890,(R Z7595 u59 59),Z2890,Z2890⟩,Z4911⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5157,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z6727,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2116 105),(R Z7217 u74 74),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3424,Z7804,Z3424,Z3424⟩⟩,⟨⟨Z470,Z5377,Z470,Z470⟩,⟨(R u32 Z1521 32),Z6870,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z7361 u61 61),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3645⟩,⟨⟨(R Z720 u74 74),Z6038,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6998 u58 58) u122 122),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2647,(R Z7499 u59 59),Z2647,Z2647⟩,Z3884⟩,⟨⟨Z1005,Z6362,Z1005,Z1005⟩,⟨Z1953,Z7099,Z1953,Z1953⟩,⟨Z3103,(R (R Z7627 u58 58) u122 122),Z3103,Z3103⟩,Z4957⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5213,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u25 Z1315 25),(R Z6755 u74 74),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u105 Z2219 105),(R Z7253 u74 74),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3456,(R Z7838 u59 59),Z3456,Z3456⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5547,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6902 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7395 u58 58) u59 59) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3741⟩,⟨⟨Z765,Z6106,Z765,Z765⟩,⟨Z1828,(R (R Z7028 u58 58) u122 122),Z1828,Z1828⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7529 u59 59),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4760⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6455 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1976,(R Z7135 u59 59),Z1976,Z1976⟩,⟨(R Z3210 u122 122),(R (R (R Z7657 u58 58) u85 85) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5077,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u85 85),(R (R Z6590 u58 58) u122 122),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2017,(R (R Z7172 u59 59) u61 61),Z2017,Z2017⟩,⟨Z3319,(R (R (R Z7687 u59 59) u61 61) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5261,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1412 u89 89),(R Z6804 u59 59),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R (R Z7290 u58 58) u59 59) u74 74) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3519⟩,⟨⟨Z621,Z5847,Z621,Z621⟩,⟨(R u32 Z1633 32),Z6950,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),(R (R Z7432 u59 59) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3823⟩,⟨⟨Z900,(R (R Z6186 u74 74) u85 85),Z900,Z900⟩,⟨Z1869,(R Z7056 u85 85),Z1869,Z1869⟩,⟨(R u115 Z2830 115),(R (R Z7566 u59 59) u61 61),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z4843⟩⟩,⟨⟨⟨Z160,Z5132,Z160,Z160⟩,⟨(R Z1195 u85 85),(R Z6698 u61 61),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z7201 u61 61) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3380,(R (R Z7773 u58 58) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z377,Z5303,Z377,Z377⟩,⟨(R u96 Z1458 96),Z6842,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2337,Z7324,Z2337,Z2337⟩,Z3616⟩,⟨⟨Z671,Z5990,Z671,Z671⟩,⟨Z1712,(R Z6973 u85 85),Z1712,Z1712⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7480 u58 58) u122 122),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3866⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6298,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z7082,Z1924,Z1924⟩,⟨Z3031,(R (R Z7602 u58 58) u122 122),Z3031,Z3031⟩,Z4921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5178,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1238 96),Z6733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R Z7225 u59 59) u74 74),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3434,(R (R Z7809 u58 58) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z477,Z5399,Z477,Z477⟩,⟨(R u32 Z1531 32),(R Z6879 u59 59),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R Z7367 u58 58) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3661⟩,⟨⟨Z735,Z6050,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7005,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2664 115),(R Z7504 u85 85),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4734⟩,⟨⟨Z1018,Z6386,Z1018,Z1018⟩,⟨Z1957,(R Z7109 u85 85),Z1957,Z1957⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7632 u59 59) u61 61),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4975⟩⟩,⟨⟨⟨Z283,Z5224,Z283,Z283⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z6761 u58 58) u74 74) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2228 105),(R Z7257 u74 74),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3467,(R (R Z7843 u58 58) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R Z560 u67 67),Z5603,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6908 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R Z7399 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨Z773,Z6118,Z773,Z773⟩,⟨Z1846,(R Z7033 u61 61),Z1846,Z1846⟩,⟨Z2780,Z7535,Z2780,Z2780⟩,Z4772⟩,⟨⟨Z1098,(R Z6478 u85 85),Z1098,Z1098⟩,⟨Z1989,(R Z7143 u59 59),Z1989,Z1989⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7663 u85 85),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5062,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z6490 u61 61) u85 85),Z1105,Z1105⟩,⟨Z1997,Z7158,Z1997,Z1997⟩,⟨Z3261,(R (R (R Z7675 u58 58) u85 85) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z294,Z5237,Z294,Z294⟩,⟨(R u25 Z1371 25),Z6770,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2243 48),(R Z7268 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3495,(R (R (R Z7849 u58 58) u59 59) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z567,Z5720,Z567,Z567⟩,⟨(R u32 Z1581 32),(R (R Z6916 u61 61) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7409 u59 59),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3793⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6146,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,(R Z7039 u74 74),Z1854,Z1854⟩,⟨Z2787,(R Z7544 u59 59),Z2787,Z2787⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5094,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1151,(R (R Z6618 u58 58) u122 122),Z1151,Z1151⟩,⟨Z2024,(R Z7180 u74 74),Z2024,Z2024⟩,⟨Z3327,(R Z7746 u59 59),Z3327,Z3327⟩⟩,⟨⟨Z340,Z5266,Z340,Z340⟩,⟨(R u32 Z1431 32),(R Z6816 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2304,Z7298,Z2304,Z2304⟩,Z3528⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5903,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R Z6957 u59 59),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R Z7451 u59 59),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3829⟩,⟨⟨Z921,(R Z6218 u74 74),Z921,Z921⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7064,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2840,(R Z7574 u85 85),Z2840,Z2840⟩,Z4868⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5141,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1200 u85 85),Z6716,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7207 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3393,(R (R Z7788 u58 58) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z392,Z5332,Z392,Z392⟩,⟨(R u25 Z1483 25),Z6850,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨Z2345,(R (R (R Z7340 u58 58) u85 85) u122 122),Z2345,Z2345⟩,Z3632⟩,⟨⟨Z680,Z6014,Z680,Z680⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6979 u58 58) u85 85) u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R (R Z7486 u58 58) u59 59) u122 122),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3876⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6326,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1934,Z7089,Z1934,Z1934⟩,⟨(R u115 Z3043 115),Z7618,(R u115 Z3043 115),(R u115 Z3043 115)⟩,Z4929⟩⟩,⟨⟨⟨Z247,Z5196,Z247,Z247⟩,⟨(R u96 Z1247 96),Z6744,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2167 105),(R (R Z7234 u74 74) u85 85),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3446,(R (R (R Z7815 u58 58) u59 59) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z512,Z5459,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z6884 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z7374 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3675⟩,⟨⟨Z740,Z6086,Z740,Z740⟩,⟨(R u115 Z1808 115),(R (R Z7013 u58 58) u122 122),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R Z2680 u114 114),(R (R Z7510 u59 59) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4743⟩,⟨⟨Z1036,Z6414,Z1036,Z1036⟩,⟨Z1963,(R (R (R Z7115 u58 58) u85 85) u122 122),Z1963,Z1963⟩,⟨(R (R Z3181 u58 58) u61 61),(R (R (R Z7649 u58 58) u85 85) u122 122),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩,Z4994⟩⟩⟩,⟨⟨⟨⟨Z35,Z5066,Z35,Z35⟩,⟨Z1121,(R (R Z6558 u58 58) u122 122),Z1121,Z1121⟩,⟨Z2006,(R (R Z7164 u58 58) u122 122),Z2006,Z2006⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7679 u58 58) u85 85) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z298,Z5247,Z298,Z298⟩,⟨Z1405,(R Z6792 u61 61),Z1405,Z1405⟩,⟨(R u48 Z2255 48),(R (R (R Z7280 u58 58) u74 74) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3501⟩,⟨⟨Z590,Z5745,Z590,Z590⟩,⟨(R u96 Z1602 96),Z6932,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z7417,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3800⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6162 u59 59),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1859,(R Z7044 u74 74),Z1859,Z1859⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7558 u58 58) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5105,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z6658,Z1164,Z1164⟩,⟨Z2028,(R (R (R Z7185 u58 58) u74 74) u122 122),Z2028,Z2028⟩,⟨Z3337,(R (R Z7763 u58 58) u122 122),Z3337,Z3337⟩⟩,⟨⟨(R Z351 u67 67),Z5272,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),(R Z6823 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2327 105),Z7310,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3555⟩,⟨⟨Z658,Z5958,Z658,Z658⟩,⟨(R u96 Z1649 96),Z6962,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7459 u59 59),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3854⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6246 u85 85),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1901,Z7068,Z1901,Z1901⟩,⟨Z2866,Z7591,Z2866,Z2866⟩,Z4907⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5146,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z6721,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3399,(R (R (R Z7794 u58 58) u59 59) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z443 65),Z5373,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6857,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z7358,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3641⟩,⟨⟨Z697,(R Z6026 u61 61),Z697,Z697⟩,⟨(R Z1760 u97 97),Z6993,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2628,Z7493,Z2628,Z2628⟩,Z3880⟩,⟨⟨Z992,(R Z6346 u61 61),Z992,Z992⟩,⟨Z1948,(R Z7094 u61 61),Z1948,Z1948⟩,⟨(R Z3077 u59 59),Z7623,(R Z3077 u59 59),(R Z3077 u59 59)⟩,Z4941⟩⟩,⟨⟨⟨Z263,Z5203,Z263,Z263⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R Z6750 u74 74),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7248 u74 74),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3452,(R Z7835 u59 59),Z3452,Z3452⟩⟩,⟨⟨Z531,Z5524,Z531,Z531⟩,⟨(R u96 Z1556 96),Z6897,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7392 u58 58) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3710⟩,⟨⟨Z748,(R Z6098 u61 61),Z748,Z748⟩,⟨Z1820,(R (R Z7024 u58 58) u122 122),Z1820,Z1820⟩,⟨Z2750,Z7525,Z2750,Z2750⟩,Z4754⟩,⟨⟨Z1040,(R Z6442 u59 59),Z1040,Z1040⟩,⟨Z1971,Z7131,Z1971,Z1971⟩,⟨Z3193,(R Z7654 u85 85),Z3193,Z3193⟩,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z6578,Z1140,Z1140⟩,⟨Z2014,(R Z7169 u61 61),Z2014,Z2014⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7684 u61 61) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z309,Z5258,Z309,Z309⟩,⟨(R Z1409 u89 89),Z6798,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z7287 u58 58) u74 74) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3510⟩,⟨⟨(R Z614 u74 74),Z5770,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),(R Z6945 u61 61),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R Z7421 u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3817⟩,⟨⟨Z894,(R Z6180 u74 74),Z894,Z894⟩,⟨Z1866,(R Z7049 u74 74),Z1866,Z1866⟩,⟨Z2821,(R Z7563 u61 61),Z2821,Z2821⟩,Z4817⟩⟩,⟨⟨⟨Z156,Z5116,Z156,Z156⟩,⟨Z1180,Z6674,Z1180,Z1180⟩,⟨(R u48 Z2044 48),(R Z7193 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3372,(R (R Z7768 u59 59) u61 61),Z3372,Z3372⟩⟩,⟨⟨Z359,Z5287,Z359,Z359⟩,⟨(R u96 Z1452 96),(R (R Z6828 u61 61) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2333 105),(R (R Z7317 u58 58) u122 122),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3613⟩,⟨⟨Z668,Z5974,Z668,Z668⟩,⟨(R u96 Z1653 96),(R (R Z6968 u58 58) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R (R Z7476 u58 58) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6286 u59 59),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7079 u58 58) u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2891,(R Z7596 u61 61),Z2891,Z2891⟩,Z4912⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5160,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),(R (R Z6728 u58 58) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7221 u74 74),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3427,(R (R Z7805 u58 58) u122 122),Z3427,Z3427⟩⟩,⟨⟨Z471,Z5378,Z471,Z471⟩,⟨(R u32 Z1522 32),(R Z6872 u59 59),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z7362,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3649⟩,⟨⟨Z721,Z6042,Z721,Z721⟩,⟨Z1765,(R Z6999 u59 59),Z1765,Z1765⟩,⟨Z2648,(R Z7500 u61 61),Z2648,Z2648⟩,Z3885⟩,⟨⟨Z1015,Z6366,Z1015,Z1015⟩,⟨Z1954,(R (R Z7104 u58 58) u122 122),Z1954,Z1954⟩,⟨(R Z3104 u122 122),(R Z7628 u59 59),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4960⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5214,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1321,(R Z6756 u74 74),Z1321,Z1321⟩,⟨Z2224,(R (R (R Z7254 u58 58) u74 74) u122 122),Z2224,Z2224⟩,⟨Z3458,(R (R (R Z7840 u58 58) u59 59) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5562,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6903 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7396 u58 58) u61 61) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3756⟩,⟨⟨Z767,Z6107,Z767,Z767⟩,⟨Z1834,(R Z7029 u59 59),Z1834,Z1834⟩,⟨Z2774,(R Z7530 u61 61),Z2774,Z2774⟩,Z4762⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6458 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,Z7139,Z1977,Z1977⟩,⟨Z3211,(R (R Z7658 u59 59) u85 85),Z3211,Z3211⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5078,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u85 85),(R Z6594 u59 59),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2018,(R Z7174 u74 74),Z2018,Z2018⟩,⟨Z3321,Z7737,Z3321,Z3321⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5262,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),(R Z6805 u61 61),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z7291 u58 58) u61 61) u74 74) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3521⟩,⟨⟨Z622,Z5875,Z622,Z622⟩,⟨(R u32 Z1636 32),Z6951,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R (R Z7433 u61 61) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3824⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6194 u74 74),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1870,Z7058,Z1870,Z1870⟩,⟨(R u115 Z2831 115),(R Z7568 u85 85),(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z4854⟩⟩,⟨⟨⟨Z161,Z5133,Z161,Z161⟩,⟨(R Z1196 u85 85),(R (R (R Z6702 u58 58) u59 59) u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7202 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3384,(R Z7774 u59 59),Z3384,Z3384⟩⟩,⟨⟨Z378,Z5304,Z378,Z378⟩,⟨Z1466,Z6844,Z1466,Z1466⟩,⟨(R u105 Z2338 105),(R (R Z7329 u58 58) u122 122),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3617⟩,⟨⟨Z676,Z5994,Z676,Z676⟩,⟨Z1723,(R Z6974 u85 85),Z1723,Z1723⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7481 u59 59),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3868⟩,⟨⟨Z967,(R Z6302 u85 85),Z967,Z967⟩,⟨Z1925,(R Z7083 u85 85),Z1925,Z1925⟩,⟨Z3032,Z7608,Z3032,Z3032⟩,Z4923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5183,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1241 96),Z6734,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R (R Z7228 u74 74) u85 85),Z2136,Z2136⟩,⟨Z3436,(R Z7811 u61 61),Z3436,Z3436⟩⟩,⟨⟨Z478,Z5400,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z6880 u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R Z7368 u59 59),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3663⟩,⟨⟨Z736,(R Z6054 u85 85),Z736,Z736⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7006 u58 58) u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2671,(R Z7506 u85 85),Z2671,Z2671⟩,Z4736⟩,⟨⟨Z1025,(R Z6394 u59 59),Z1025,Z1025⟩,⟨Z1958,(R Z7110 u85 85),Z1958,Z1958⟩,⟨(R Z3154 u121 121),(R Z7643 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4979⟩⟩,⟨⟨⟨Z284,Z5225,Z284,Z284⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R Z6762 u59 59) u74 74),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2229 105),(R Z7259 u74 74),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3488,(R Z7844 u59 59),Z3488,Z3488⟩⟩,⟨⟨(R Z562 u67 67),Z5658,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1575 32),(R Z6909 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z7401,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3761⟩,⟨⟨Z774,(R Z6122 u85 85),Z774,Z774⟩,⟨Z1847,(R (R (R Z7034 u58 58) u59 59) u122 122),Z1847,Z1847⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7536 u58 58) u122 122),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4773⟩,⟨⟨Z1100,(R Z6479 u85 85),Z1100,Z1100⟩,⟨Z1990,(R Z7144 u61 61),Z1990,Z1990⟩,⟨(R Z3235 u61 61),(R (R (R Z7664 u58 58) u85 85) u122 122),(R Z3235 u61 61),(R Z3235 u61 61)⟩,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5063,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z6534,Z1107,Z1107⟩,⟨Z1999,Z7159,Z1999,Z1999⟩,⟨Z3262,(R (R Z7676 u59 59) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z295,Z5239,Z295,Z295⟩,⟨(R u25 Z1374 25),Z6783,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2247 48),(R (R (R Z7269 u58 58) u74 74) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3496,(R (R (R Z7850 u58 58) u61 61) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z568,Z5727,Z568,Z568⟩,⟨(R u32 Z1582 32),Z6918,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7410 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3794⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,(R Z7040 u74 74),Z1856,Z1856⟩,⟨Z2796,(R Z7545 u61 61),Z2796,Z2796⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5097,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R Z6622 u59 59),Z1160,Z1160⟩,⟨Z2025,(R Z7182 u74 74),Z2025,Z2025⟩,⟨Z3328,(R Z7757 u59 59),Z3328,Z3328⟩⟩,⟨⟨(R Z347 u67 67),Z5267,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),(R Z6819 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,Z7301,Z2310,Z2310⟩,Z3531⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5919,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),(R Z6958 u61 61),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R Z7452 u61 61),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3830⟩,⟨⟨(R Z930 u81 81),(R (R Z6226 u59 59) u74 74),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7065 u58 58) u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2841,(R (R (R Z7575 u58 58) u85 85) u122 122),Z2841,Z2841⟩,Z4870⟩⟩,⟨⟨⟨Z178,Z5143,Z178,Z178⟩,⟨(R u32 Z1209 32),Z6717,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z7209 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3394,(R (R Z7791 u58 58) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z401,Z5342,Z401,Z401⟩,⟨Z1502,Z6852,Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R (R Z7341 u59 59) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3633⟩,⟨⟨Z693,Z6015,Z693,Z693⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6980 u59 59) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R (R Z7487 u58 58) u61 61) u122 122),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3877⟩,⟨⟨Z989,Z6334,Z989,Z989⟩,⟨Z1937,Z7091,Z1937,Z1937⟩,⟨Z3044,Z7619,Z3044,Z3044⟩,Z4931⟩⟩,⟨⟨⟨Z258,Z5197,Z258,Z258⟩,⟨(R u57 (R u25 Z1258 25) 57),(R (R Z6745 u58 58) u122 122),(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R (R (R Z7235 u58 58) u74 74) u85 85) u122 122),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3447,(R (R (R Z7816 u58 58) u61 61) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z518,Z5473,Z518,Z518⟩,⟨(R u96 Z1547 96),Z6887,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R Z7375 u59 59),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3677⟩,⟨⟨Z741,Z6087,Z741,Z741⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7014 u59 59),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2734,(R (R Z7511 u61 61) u85 85),Z2734,Z2734⟩,Z4745⟩,⟨⟨Z1037,Z6418,Z1037,Z1037⟩,⟨Z1968,(R (R Z7116 u59 59) u85 85),Z1968,Z1968⟩,⟨(R Z3182 u61 61),(R (R Z7650 u59 59) u85 85),(R Z3182 u61 61),(R Z3182 u61 61)⟩,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5067,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,(R Z6562 u59 59),Z1134,Z1134⟩,⟨Z2007,(R Z7166 u61 61),Z2007,Z2007⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7681 u61 61) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z299,Z5248,Z299,Z299⟩,⟨Z1406,Z6793,Z1406,Z1406⟩,⟨(R u48 Z2260 48),(R (R Z7281 u59 59) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3503⟩,⟨⟨Z591,Z5746,Z591,Z591⟩,⟨(R u96 Z1604 96),Z6936,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),Z7418,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3810⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6166 u61 61),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,(R Z7045 u74 74),Z1860,Z1860⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7559 u59 59),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4807⟩⟩,⟨⟨⟨Z141,Z5106,Z141,Z141⟩,⟨Z1166,(R (R Z6662 u58 58) u122 122),Z1166,Z1166⟩,⟨Z2029,(R (R Z7186 u59 59) u74 74),Z2029,Z2029⟩,⟨Z3339,(R Z7764 u59 59),Z3339,Z3339⟩⟩,⟨⟨(R Z352 u67 67),Z5277,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),(R Z6825 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2328 105),Z7311,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3557⟩,⟨⟨Z665,(R Z5962 u74 74),Z665,Z665⟩,⟨(R u96 Z1650 96),Z6965,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R Z7465 u58 58) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3858⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6254,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1906,Z7072,Z1906,Z1906⟩,⟨Z2867,Z7593,Z2867,Z2867⟩,Z4909⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5147,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),Z6722,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R (R Z7213 u59 59) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3412,(R (R (R Z7795 u58 58) u61 61) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5374,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1516 u85 85),(R (R Z6860 u58 58) u122 122),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2360 48),(R (R Z7359 u58 58) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3642⟩,⟨⟨Z706,Z6030,Z706,Z706⟩,⟨(R (R Z1761 u97 97) u114 114),Z6995,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2645,Z7497,Z2645,Z2645⟩,Z3881⟩,⟨⟨Z993,Z6350,Z993,Z993⟩,⟨Z1950,Z7097,Z1950,Z1950⟩,⟨(R Z3078 u58 58),(R (R Z7624 u58 58) u122 122),(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4942⟩⟩,⟨⟨⟨Z265,Z5208,Z265,Z265⟩,⟨Z1307,(R Z6751 u74 74),Z1307,Z1307⟩,⟨(R u105 Z2217 105),(R Z7249 u74 74),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3454,(R Z7836 u61 61),Z3454,Z3454⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5537,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6899 u59 59),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z7393 u59 59),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3715⟩,⟨⟨Z749,(R Z6102 u74 74),Z749,Z749⟩,⟨Z1821,(R Z7025 u59 59),Z1821,Z1821⟩,⟨(R (R Z2755 u50 50) u53 53),Z7527,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4757⟩,⟨⟨Z1041,(R Z6446 u61 61),Z1041,Z1041⟩,⟨Z1972,Z7133,Z1972,Z1972⟩,⟨(R Z3207 u122 122),(R Z7655 u85 85),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5071,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u85 85),Z6582,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2015,(R (R (R Z7170 u58 58) u59 59) u122 122),Z2015,Z2015⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7685 u58 58) u59 59) u85 85) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z310,Z5259,Z310,Z310⟩,⟨(R Z1410 u89 89),Z6802,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7288 u59 59) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3512⟩,⟨⟨(R Z617 u74 74),Z5771,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1629 32),(R Z6947 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7424 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3820⟩,⟨⟨Z895,(R Z6182 u74 74),Z895,Z895⟩,⟨Z1867,(R (R (R Z7050 u58 58) u74 74) u122 122),Z1867,Z1867⟩,⟨Z2822,(R (R (R Z7564 u58 58) u59 59) u122 122),Z2822,Z2822⟩,Z4818⟩⟩,⟨⟨⟨Z158,Z5122,Z158,Z158⟩,⟨Z1191,(R Z6686 u61 61),Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R (R Z7199 u58 58) u74 74) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨Z365,Z5293,Z365,Z365⟩,⟨(R u96 Z1456 96),Z6839,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2334 105),(R Z7319 u61 61),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3614⟩,⟨⟨Z669,Z5978,Z669,Z669⟩,⟨(R u96 Z1655 96),(R Z6969 u59 59),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7477 u59 59),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3863⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6290 u61 61),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7080 u59 59),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2892,Z7600,Z2892,Z2892⟩,Z4915⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5167,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),(R Z6729 u59 59),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7222 u74 74),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3428,(R Z7806 u59 59),Z3428,Z3428⟩⟩,⟨⟨Z472,Z5379,Z472,Z472⟩,⟨(R u32 Z1523 32),(R (R Z6875 u58 58) u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7364,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3651⟩,⟨⟨(R Z723 u74 74),Z6046,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7000 u61 61),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7502 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3886⟩,⟨⟨Z1016,Z6370,Z1016,Z1016⟩,⟨Z1955,(R Z7106 u61 61),Z1955,Z1955⟩,⟨Z3141,(R (R (R Z7630 u58 58) u59 59) u122 122),Z3141,Z3141⟩,Z4961⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5217,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6758 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2226 105),(R (R Z7255 u59 59) u74 74),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3460,(R (R (R Z7841 u58 58) u61 61) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z542,Z5563,Z542,Z542⟩,⟨(R u96 Z1561 96),(R (R Z6905 u74 74) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R (R Z7397 u59 59) u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3758⟩,⟨⟨Z771,Z6110,Z771,Z771⟩,⟨Z1843,(R (R Z7031 u58 58) u122 122),Z1843,Z1843⟩,⟨Z2775,Z7531,Z2775,Z2775⟩,Z4763⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6462 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1981,Z7141,Z1981,Z1981⟩,⟨(R (R Z3232 u59 59) u61 61),(R (R Z7659 u61 61) u85 85),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5083,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1146 u85 85),(R Z6598 u61 61),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2019,(R (R Z7176 u74 74) u85 85),Z2019,Z2019⟩,⟨Z3323,(R (R Z7738 u58 58) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5263,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z6808,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7292 u59 59) u61 61) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3522⟩,⟨⟨Z628,Z5879,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6953,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),Z7444,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3825⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6198 u74 74),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1871,Z7059,Z1871,Z1871⟩,⟨(R u115 Z2832 115),(R Z7569 u85 85),(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z4859⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5138,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1197 u85 85),(R (R (R Z6706 u58 58) u61 61) u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7203 u74 74) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3385,Z7783,Z3385,Z3385⟩⟩,⟨⟨Z379,Z5305,Z379,Z379⟩,⟨(R u25 Z1472 25),(R (R Z6845 u58 58) u122 122),(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u105 Z2339 105),(R Z7333 u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3618⟩,⟨⟨Z677,Z5998,Z677,Z677⟩,⟨Z1725,(R Z6976 u85 85),Z1725,Z1725⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7483 u58 58) u122 122),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3873⟩,⟨⟨(R u115 Z969 115),Z6310,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1929,Z7085,Z1929,Z1929⟩,⟨(R u115 Z3034 115),(R (R Z7609 u58 58) u122 122),(R u115 Z3034 115),(R u115 Z3034 115)⟩,Z4924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z6735,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2154,(R (R Z7229 u74 74) u85 85),Z2154,Z2154⟩,⟨Z3437,(R (R Z7812 u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨(R Z480 u9 9),Z5409,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1533 32),(R (R (R Z6881 u58 58) u59 59) u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z7369 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3665⟩,⟨⟨Z737,Z6066,Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7007 u59 59),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R Z7507 u85 85),Z2672,Z2672⟩,Z4737⟩,⟨⟨Z1027,(R Z6402 u85 85),Z1027,Z1027⟩,⟨Z1959,(R Z7112 u85 85),Z1959,Z1959⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7644 u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4981⟩⟩,⟨⟨⟨Z289,Z5227,Z289,Z289⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R Z6763 u61 61) u74 74),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2230 105),(R Z7261 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3489,(R (R (R Z7846 u58 58) u59 59) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R Z563 u67 67),Z5666,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),(R Z6913 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),Z7402,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3762⟩,⟨⟨Z775,Z6130,Z775,Z775⟩,⟨Z1848,(R (R (R Z7035 u58 58) u61 61) u122 122),Z1848,Z1848⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7537 u59 59),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4774⟩,⟨⟨Z1101,(R (R (R Z6481 u58 58) u85 85) u122 122),Z1101,Z1101⟩,⟨Z1992,Z7146,Z1992,Z1992⟩,⟨Z3248,(R (R Z7665 u59 59) u85 85),Z3248,Z3248⟩,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6538,Z1114,Z1114⟩,⟨Z2002,(R (R Z7160 u58 58) u122 122),Z2002,Z2002⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7677 u61 61) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z296,Z5241,Z296,Z296⟩,⟨Z1394,(R (R Z6790 u58 58) u122 122),Z1394,Z1394⟩,⟨(R u48 Z2249 48),(R (R Z7270 u59 59) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3498,(R (R Z7851 u59 59) u61 61),Z3498,Z3498⟩⟩,⟨⟨Z569,Z5743,Z569,Z569⟩,⟨(R u96 Z1600 96),(R Z6920 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z7413,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3795⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6154,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,(R (R Z7041 u74 74) u85 85),Z1857,Z1857⟩,⟨Z2807,(R (R Z7554 u58 58) u122 122),Z2807,Z2807⟩,Z4789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1161,(R Z6625 u61 61),Z1161,Z1161⟩,⟨Z2026,(R Z7183 u74 74),Z2026,Z2026⟩,⟨Z3333,(R (R Z7760 u58 58) u122 122),Z3333,Z3333⟩⟩,⟨⟨(R Z348 u67 67),Z5269,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6820 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z7305 u59 59),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3533⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z5943 u58 58) u122 122),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),(R Z6959 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z7455,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3831⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6230 u61 61) u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7066 u59 59),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2864,(R (R Z7576 u59 59) u85 85),Z2864,Z2864⟩,Z4904⟩⟩,⟨⟨⟨Z186,Z5144,Z186,Z186⟩,⟨(R u32 Z1210 32),Z6718,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R Z7210 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3395,(R Z7792 u59 59),Z3395,Z3395⟩⟩,⟨⟨Z403,Z5357,Z403,Z403⟩,⟨Z1508,(R (R Z6853 u58 58) u122 122),Z1508,Z1508⟩,⟨(R u48 Z2350 48),Z7353,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3635⟩,⟨⟨Z694,(R (R Z6018 u58 58) u122 122),Z694,Z694⟩,⟨Z1749,(R (R Z6981 u61 61) u85 85),Z1749,Z1749⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7488 u59 59) u61 61),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3878⟩,⟨⟨Z990,(R (R Z6338 u58 58) u122 122),Z990,Z990⟩,⟨Z1942,(R (R Z7092 u58 58) u122 122),Z1942,Z1942⟩,⟨(R u115 Z3045 115),(R (R Z7620 u58 58) u122 122),(R u115 Z3045 115),(R u115 Z3045 115)⟩,Z4932⟩⟩,⟨⟨⟨Z261,Z5198,Z261,Z261⟩,⟨(R u57 (R u25 Z1261 25) 57),(R Z6746 u59 59),(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨Z2189,(R (R (R Z7236 u59 59) u74 74) u85 85),Z2189,Z2189⟩,⟨Z3449,(R (R Z7817 u59 59) u61 61),Z3449,Z3449⟩⟩,⟨⟨Z519,Z5511,Z519,Z519⟩,⟨(R u96 Z1548 96),Z6891,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7384,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3680⟩,⟨⟨Z742,(R (R Z6090 u58 58) u122 122),Z742,Z742⟩,⟨Z1818,Z7022,Z1818,Z1818⟩,⟨Z2748,Z7522,Z2748,Z2748⟩,Z4746⟩,⟨⟨Z1038,Z6426,Z1038,Z1038⟩,⟨Z1969,(R (R Z7117 u61 61) u85 85),Z1969,Z1969⟩,⟨(R Z3184 u58 58),(R (R Z7651 u61 61) u85 85),(R Z3184 u58 58),(R Z3184 u58 58)⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5068,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,(R Z6566 u61 61),Z1138,Z1138⟩,⟨Z2010,(R (R Z7167 u58 58) u122 122),Z2010,Z2010⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7682 u58 58) u85 85) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z300,Z5250,Z300,Z300⟩,⟨(R Z1407 u89 89),Z6796,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z7284 u58 58) u74 74) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505⟩,⟨⟨Z600,Z5764,Z600,Z600⟩,⟨(R u96 Z1605 96),Z6940,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),Z7419,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3813⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6174 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1863,(R Z7047 u74 74),Z1863,Z1863⟩,⟨(R u115 Z2818 115),(R (R Z7561 u58 58) u122 122),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z4814⟩⟩,⟨⟨⟨Z152,Z5107,Z152,Z152⟩,⟨Z1167,(R Z6666 u59 59),Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z7188 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3351,(R (R (R Z7766 u58 58) u59 59) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z353,Z5280,Z353,Z353⟩,⟨(R u96 Z1450 96),(R (R (R Z6826 u58 58) u85 85) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,Z7312,Z2329,Z2329⟩,Z3559⟩,⟨⟨Z666,Z5966,Z666,Z666⟩,⟨(R u96 Z1651 96),Z6966,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z7474,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859⟩,⟨⟨Z936,Z6262,Z936,Z936⟩,⟨(R (R Z1918 u97 97) u117 117),Z7073,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2888,(R (R Z7594 u58 58) u122 122),Z2888,Z2888⟩,Z4910⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5152,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z6725,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2110 105),(R (R Z7214 u61 61) u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3417,(R (R Z7796 u59 59) u61 61),Z3417,Z3417⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5375,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1520 32),(R Z6861 u59 59),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z7360 u59 59),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3644⟩,⟨⟨(R Z719 u74 74),(R Z6034 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6997,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2646,(R (R Z7498 u58 58) u122 122),Z2646,Z2646⟩,Z3883⟩,⟨⟨Z999,(R Z6354 u85 85),Z999,Z999⟩,⟨Z1951,Z7098,Z1951,Z1951⟩,⟨(R Z3101 u122 122),(R Z7625 u59 59),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4946⟩⟩,⟨⟨⟨Z267,Z5211,Z267,Z267⟩,⟨(R u25 Z1312 25),(R Z6754 u74 74),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u105 Z2218 105),(R Z7251 u74 74),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3455,(R (R Z7837 u58 58) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5543,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6901 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z7394 u61 61),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3719⟩,⟨⟨Z761,Z6105,Z761,Z761⟩,⟨Z1822,(R Z7026 u61 61),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7528 u58 58) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4758⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6454 u85 85),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1974,(R (R Z7134 u58 58) u122 122),Z1974,Z1974⟩,⟨Z3208,(R Z7656 u85 85),Z3208,Z3208⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u85 85),Z6586,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2016,(R (R (R Z7171 u58 58) u61 61) u122 122),Z2016,Z2016⟩,⟨Z3317,(R (R (R (R Z7686 u58 58) u61 61) u85 85) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z320,Z5260,Z320,Z320⟩,⟨Z1411,(R (R Z6803 u58 58) u122 122),Z1411,Z1411⟩,⟨(R u112 Z2279 112),(R (R Z7289 u61 61) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3517⟩,⟨⟨Z618,Z5785,Z618,Z618⟩,⟨(R u32 Z1632 32),Z6949,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7431 u58 58) u85 85) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3821⟩,⟨⟨Z897,(R Z6184 u74 74),Z897,Z897⟩,⟨Z1868,(R (R Z7051 u59 59) u74 74),Z1868,Z1868⟩,⟨Z2823,(R (R (R Z7565 u58 58) u61 61) u122 122),Z2823,Z2823⟩,Z4828⟩⟩,⟨⟨⟨Z159,Z5127,Z159,Z159⟩,⟨Z1193,(R Z6694 u59 59),Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z7200 u59 59) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3378,Z7772,Z3378,Z3378⟩⟩,⟨⟨Z374,Z5298,Z374,Z374⟩,⟨(R u96 Z1457 96),Z6840,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,Z7322,Z2335,Z2335⟩,Z3615⟩,⟨⟨Z670,(R Z5982 u85 85),Z670,Z670⟩,⟨(R u96 Z1658 96),(R Z6972 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7478 u61 61),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3864⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6294,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7081 u61 61),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 Z3030 115),Z7601,(R u115 Z3030 115),(R u115 Z3030 115)⟩,Z4916⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5173,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1236 96),(R Z6731 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R (R Z7224 u58 58) u74 74) u122 122),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3433,Z7808,Z3433,Z3433⟩⟩,⟨⟨Z475,Z5380,Z475,Z475⟩,⟨(R u32 Z1530 32),(R (R Z6878 u58 58) u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z7366,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3654⟩,⟨⟨Z724,Z6048,Z724,Z724⟩,⟨(R (R Z1787 u3 3) u33 33),Z7004,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 Z2661 115),(R Z7503 u85 85),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4733⟩,⟨⟨Z1017,Z6378,Z1017,Z1017⟩,⟨Z1956,(R Z7108 u85 85),Z1956,Z1956⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7631 u58 58) u61 61) u122 122),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4971⟩⟩,⟨⟨⟨Z276,Z5223,Z276,Z276⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6760 u74 74),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 Z2227 105),(R (R Z7256 u61 61) u74 74),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3465,(R (R Z7842 u59 59) u61 61),Z3465,Z3465⟩⟩,⟨⟨(R Z559 u67 67),Z5592,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6907 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),Z7398,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3759⟩,⟨⟨Z772,Z6114,Z772,Z772⟩,⟨Z1845,(R Z7032 u59 59),Z1845,Z1845⟩,⟨Z2776,Z7534,Z2776,Z2776⟩,Z4769⟩,⟨⟨Z1095,(R Z6474 u85 85),Z1095,Z1095⟩,⟨Z1988,(R (R Z7142 u58 58) u122 122),Z1988,Z1988⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7661 u85 85),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,Z6606,Z1147,Z1147⟩,⟨Z2022,(R Z7178 u74 74),Z2022,Z2022⟩,⟨Z3325,(R Z7739 u59 59),Z3325,Z3325⟩⟩,⟨⟨Z329,Z5264,Z329,Z329⟩,⟨(R u32 Z1426 32),Z6814,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z7293,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3524⟩,⟨⟨Z634,Z5883,Z634,Z634⟩,⟨(R u96 Z1643 96),Z6955,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z7447,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3827⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6202 u74 74),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1873,Z7060,Z1873,Z1873⟩,⟨Z2833,(R Z7570 u85 85),Z2833,Z2833⟩,Z4860⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5139,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1198 u85 85),(R (R (R Z6708 u58 58) u61 61) u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2064 112),(R Z7205 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3388,(R (R Z7784 u58 58) u122 122),Z3388,Z3388⟩⟩,⟨⟨Z380,Z5306,Z380,Z380⟩,⟨(R u25 Z1477 25),(R Z6846 u59 59),(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u105 Z2340 105),(R Z7337 u85 85),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3619⟩,⟨⟨Z678,Z6006,Z678,Z678⟩,⟨(R Z1734 u33 33),(R Z6977 u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7484 u59 59),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3874⟩,⟨⟨(R u115 Z971 115),Z6314,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1930,Z7086,Z1930,Z1930⟩,⟨Z3035,(R Z7610 u59 59),Z3035,Z3035⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5185,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),(R Z6736 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7230 u74 74) u85 85),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3439,(R Z7813 u59 59),Z3439,Z3439⟩⟩,⟨⟨(R Z483 u9 9),Z5422,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1534 32),(R (R (R Z6882 u58 58) u61 61) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),Z7371,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668⟩,⟨⟨Z738,Z6070,Z738,Z738⟩,⟨Z1796,Z7010,Z1796,Z1796⟩,⟨Z2673,(R Z7508 u85 85),Z2673,Z2673⟩,Z4741⟩,⟨⟨Z1029,(R Z6404 u85 85),Z1029,Z1029⟩,⟨Z1960,(R Z7113 u85 85),Z1960,Z1960⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7646 u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4985⟩⟩,⟨⟨⟨Z291,Z5230,Z291,Z291⟩,⟨(R (R Z1359 u74 74) u122 122),Z6764,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u105 Z2231 105),(R (R (R Z7262 u58 58) u74 74) u122 122),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3491,(R (R (R Z7847 u58 58) u61 61) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R Z564 u67 67),Z5681,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1578 32),(R (R (R Z6914 u58 58) u74 74) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),Z7407,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨Z777,Z6134,Z777,Z777⟩,⟨Z1851,(R (R Z7036 u59 59) u61 61),Z1851,Z1851⟩,⟨(R (R Z2783 u114 114) u117 117),Z7542,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4775⟩,⟨⟨Z1102,(R (R (R Z6482 u58 58) u85 85) u122 122),Z1102,Z1102⟩,⟨Z1993,Z7148,Z1993,Z1993⟩,⟨Z3251,(R Z7673 u85 85),Z3251,Z3251⟩,Z5060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24987 ok24987)
