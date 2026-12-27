import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s23688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529180390187106332) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 108863664357446) (lf 11208532131) (lf 11208532131)) (node (lf 876621) (lf 990869990729809934) (lf 876621) (lf 876621)) (lf 974935)) (node (node (lf 94568470126724) (lf 9371909854331165917228) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 8191020976244990836744) (lf 11611185293) (lf 11611185293)) (node (lf 48934106603545) (lf 846761400931418138) (lf 48934106603545) (lf 48934106603545)) (lf 3318163)) (node (node (lf 48929945329673) (lf 8486511197877514797142) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 8117206980551277395980) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 90167336173604) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 88521223348365) (lf 999897532962947084) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808193998979228) (lf 990868892426141708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6778593321) (lf 1144024264971190339))) (node (node (node (lf 1089541) (lf 8265105202209998159902) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 1112511168515915868) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731087) (lf 7305631310497920057364) (lf 7449731087) (lf 7449731087)) (lf 16980599019)) (node (node (lf 149535728959496) (lf 9298167915131978907694) (lf 149535728959496) (lf 149535728959496)) (node (lf 1433769) (lf 7305631303900850290696) (lf 1433769) (lf 1433769)) (node (lf 103972048137830297584173128) (lf 999883786920116250) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3440913)) (node (node (lf 828750302635278484) (lf 9150621013826612281444) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622825) (lf 5903651734897633214476) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 990895280705208380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277149)) (node (node (lf 52229017165851) (lf 78072573747214) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 666610818766503950) (lf 17114325151) (lf 17114325151)) (lf 13429720636300764741676) (lf 8264898033328603856920))) (node (node (node (lf 1351813) (lf 9297996775047603634216) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 5239505895649074839560) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 891794097462362132) (lf 14698602707) (lf 14698602707)) (lf 114852675792889672658419772)) (node (node (lf 83418980840616371656237060) (lf 8265105220901695832128) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 846751502642413576) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 8191201133424225517600) (lf 14967070875) (lf 14967070875)) (lf 3227941)) (node (node (lf 1286173) (lf 1112477078017802248) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 720652913441243148) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025212065) (lf 999907976310145094) (lf 123710025212065) (lf 123710025212065)) (lf 3195245)) (node (node (lf 122606218076303) (lf 84669777731610) (lf 122606218076303) (lf 122606218076303)) (node (lf 811075) (lf 8191075022739054264334) (lf 811075) (lf 811075)) (lf 2007219) (lf 9298167903037351002136))) (node (node (node (lf 2751668233) (lf 9150620980841263448104) (lf 2751668233) (lf 2751668233)) (node (lf 15772016813) (lf 6051171642093026263048) (lf 15772016813) (lf 15772016813)) (node (lf 1098999269653364884) (lf 6051252716781923729434) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204511772894)) (node (node (lf 7822230220957683957892) (lf 9298167929425630068808) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 74775381344264) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 990879886334459936) (lf 121510733455517) (lf 121510733455517)) (lf 3178813)) (node (node (lf 51131384602653) (lf 1112467182681440268) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 846753703142064140) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913024071) (lf 999920072146010204) (lf 6913024071) (lf 6913024071)) (lf 3375481)) (node (node (lf 6510092321) (lf 98417297588260) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865450695) (lf 846754802519474190) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8121131061) (lf 7379508363183486566428)))) (node (node (node (node (lf 286727) (lf 9298275991627431346204) (lf 286727) (lf 286727)) (node (lf 1859747) (lf 108863664521286) (lf 1859747) (lf 1859747)) (node (lf 1794255) (lf 999877191192526862) (lf 1794255) (lf 1794255)) (lf 2023639)) (node (node (lf 1171471) (lf 8486529189186280128556) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 5903651732698609958920) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 891797395863027738) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 9150621006130030886998) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 639588121490604044) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 891816086218522684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244363)) (node (node (lf 121506840682637) (lf 98415686828044) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341807) (lf 76973196804108) (lf 4228341807) (lf 4228341807)) (lf 1621351947657871400) (lf 1144052852273938499))) (node (node (node (lf 1409392645) (lf 8264916056523206393896) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 135804585082974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966972615) (lf 720657311487754260) (lf 14966972615) (lf 14966972615)) (lf 17114816731)) (node (node (lf 14161191059) (lf 9150620984139798331438) (lf 14161191059) (lf 14161191059)) (node (lf 1581225) (lf 720650714417987592) (lf 1581225) (lf 1581225)) (node (lf 1794139) (lf 84670986158106) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 32437673631771) (lf 9372063007504822370404) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 693631314334793740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051105) (lf 103361475870780) (lf 53332690051105) (lf 53332690051105)) (lf 3211615)) (node (node (lf 52228882915343) (lf 78072707964942) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601592) (lf 7305604285601620901902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13503584176538450182222) (lf 8412616101106624823320))) (node (node (node (lf 4764852231) (lf 8412616109902717845544) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 6051162634893771505672) (lf 15503515783) (lf 15503515783)) (node (lf 51133264076883) (lf 81371108933652) (lf 51133264076883) (lf 51133264076883)) (lf 139104664395965)) (node (node (lf 117110136283283) (lf 9150593972437638709312) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 846751504118808584) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 8117459193125526880288) (lf 1810525) (lf 1810525)) (lf 3440943)) (node (node (lf 51129505521691) (lf 135798813556744) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860077) (lf 7305649320498383061004) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 108860241985606) (lf 15504023779) (lf 15504023779)) (lf 3342701)) (node (node (lf 7010483411371519295630) (lf 990890335050367008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14228717700) (lf 6936714440123032567822) (lf 14228717700) (lf 14228717700)) (lf 2023603) (lf 9372062965723380514840))) (node (node (node (lf 756688309476966532) (lf 9372080988917983051816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344107682) (lf 8117206978352254140424) (lf 128655344107682) (lf 128655344107682)) (node (lf 103367511432038939215151126) (lf 8117288053041151606810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 70927023841401)) (node (node (lf 10671562903) (lf 9371972920119112007752) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 990866693402886152) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 999887086797176864) (lf 139103053717661) (lf 139103053717661)) (lf 3350935)) (node (node (lf 51131384569869) (lf 1112477078286237708) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 8191246158425383026700) (lf 139100906021045) (lf 139100906021045)) (node (lf 135255434215590) (lf 122053173543006) (lf 135255434215590) (lf 135255434215590)) (lf 3506553)) (node (node (lf 123705863954585) (lf 135802303217724) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035945575865442438) (lf 8117459183229922230286) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712114405) (lf 7896107269240841109532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895981169550786134046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 135802974634054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315628109) (lf 5903651739295679725588) (lf 7315628109) (lf 7315628109)) (lf 113643749955258445950812216)) (node (node (lf 113260302033030) (lf 9298194935630231552044) (lf 113260302033030) (lf 113260302033030)) (node (lf 11142328850567594819598) (lf 693629115311538184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769429) (lf 999883785980543002) (lf 66526963769429) (lf 66526963769429)) (lf 3178765)) (node (node (lf 84122774184073) (lf 8486529217773582450784) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 6936642381429482881036) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 891816088902877244) (lf 140202833862871) (lf 140202833862871)) (lf 3359063)) (node (node (lf 6936696433977169445004) (lf 1112470481350590478) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575599) (lf 5903624714399380570126) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 8264843990133075312664))) (node (node (node (lf 10000343173) (lf 9371720700947792756776) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855876) (lf 7382859827) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1843407) (lf 8191093040436098662420) (lf 1843407) (lf 1843407)) (lf 70926889607261)) (node (node (lf 7748434236364146507923) (lf 9371846811632964010042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 7305649318299359805448) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 738678305724858400) (lf 6241869851) (lf 6241869851)) (lf 3424537)) (node (node (lf 85232590957988797898440714) (lf 9372081032898448162936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685107355) (lf 693631315811188748) (lf 12685107355) (lf 12685107355)) (node (lf 70925010313305) (lf 999907975236354118) (lf 70925010313305) (lf 70925010313305)) (lf 3490145)) (node (node (lf 122606352326811) (lf 806232304161914900) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664571351072) (lf 693632415188598798) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 110621361574202983892762670) (lf 7896161310237346398232))) (node (node (node (lf 13355786375) (lf 8412724196293774934056) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 8117197971152999383048) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327403610133) (lf 990873289130475540) (lf 64327403610133) (lf 64327403610133)) (lf 139104999932092)) (node (node (lf 99516071190661) (lf 9371981922920320254016) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 8191246156226359771144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718556701) (lf 891800695740088352) (lf 68725718556701) (lf 68725718556701)) (lf 3506485)) (node (node (lf 33537051025421) (lf 98415418376200) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 738667311950757900) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 120954869743704) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 87968312614944) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 8191093037137563779086) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 6862945485923151052828))) (node (node (node (lf 900812294652502150) (lf 7084387488397454164012) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723173) (lf 639585922467348488) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951430) (lf 720660611364814874) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70927023808577)) (node (node (lf 14429642899) (lf 9298276015816687157320) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 74774173548552) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 846766895805202468) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3473729)) (node (node (lf 88521223397517) (lf 846753703746043916) (lf 88521223397517) (lf 88521223397517)) (node (lf 103915996946589) (lf 990868890010189836) (lf 103915996946589) (lf 103915996946589)) (lf 8121016421) (lf 3391869)) (node (node (lf 123708011454617) (lf 1112511166368432188) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528713) (lf 891790800135438350) (lf 4899528713) (lf 4899528713)) (lf 16980549845) (lf 9371846795140289593372)))) (node (node (node (node (lf 1204359) (lf 8265042151815214858270) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 7382695987) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449731143) (lf 8117261028144852451348) (lf 7449731143) (lf 7449731143)) (lf 16712122552)) (node (node (lf 2214715405) (lf 8486367060699206123566) (lf 2214715405) (lf 2214715405)) (node (lf 11745419407) (lf 693629116787933192) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769417) (lf 8191345245313766752282) (lf 66526963769417) (lf 66526963769417)) (lf 3293453)) (node (node (lf 101715094446217) (lf 9371981940512506298464) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 8191020978444014092300) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 103361475706940) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293529)) (node (node (lf 8117414155484147122316) (lf 98415820865550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 8117234003248553295886) (lf 12819325087) (lf 12819325087)) (lf 2056427) (lf 9371648634557661675544))) (node (node (node (lf 11074117765) (lf 9297969753449839362088) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 16576938092) (lf 11342766243) (lf 11342766243)) (node (lf 5839167571) (lf 846758102396534804) (lf 5839167571) (lf 5839167571)) (lf 70926889492541)) (node (node (lf 83417800140907063963435012) (lf 7896107289032050409536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 738665112927502344) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 738678308409212960) (lf 16846135515) (lf 16846135515)) (lf 3244315)) (node (node (lf 981871590655615122) (lf 806222407751811080) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 7305631306099873546252) (lf 16845856923) (lf 16845856923)) (node (lf 12986944728738600517664) (lf 8191345269503022563398) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3228009)) (node (node (lf 122606352326799) (lf 1112477079225761818) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526433) (lf 6936696425724523053070) (lf 12953526433) (lf 12953526433)) (lf 2023669) (lf 8486466127796380549144))) (node (node (node (lf 13355901063) (lf 8486529186987256873000) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 630578723212591112) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916693) (lf 999880489727410196) (lf 14295916693) (lf 14295916693)) (lf 70927023726687)) (node (node (lf 117110136283269) (lf 9150548940839411433544) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 990866690986934280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105181121531399715726917660) (lf 87968312918048) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3424567)) (node (node (lf 33537319477269) (lf 74774777544712) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570745373) (lf 846753701665669132) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789605) (lf 7382859864) (lf 15369789605) (lf 15369789605)) (lf 3391859)) (node (node (lf 4362346527) (lf 98417297260580) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821735768159698950) (lf 7305757407988951777294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007157) (lf 9150341751067296202780))) (node (node (node (lf 221195) (lf 9298023798844391161900) (lf 221195) (lf 221195)) (node (lf 1417381) (lf 6936642379230459625480) (lf 1417381) (lf 1417381)) (node (lf 9076798001593970114710) (lf 846761398247063578) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889394241)) (node (node (lf 7895918115861830975622) (lf 9150548947436481200212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 5903597691702104670220) (lf 1368215) (lf 1368215)) (node (lf 53332690034719) (lf 846766898489557028) (lf 53332690034719) (lf 53332690034719)) (lf 3162439)) (node (node (lf 121506572230805) (lf 76971719942156) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084401006900703232156) (lf 76974404599820) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121016361) (lf 3441023)) (node (node (lf 1008911880453079192) (lf 103362683437107) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512009) (lf 78072708268046) (lf 13490512009) (lf 13490512009)) (lf 16443416757) (lf 9371909845535072895004))))) (node (node (node (node (node (lf 155653) (lf 9150611967044938924060) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 135802974306374) (lf 1351843) (lf 1351843)) (node (lf 876611) (lf 990869991937769486) (lf 876611) (lf 876611)) (lf 2040055)) (node (node (lf 10470137988) (lf 8486511174787770613804) (lf 10470137988) (lf 10470137988)) (node (lf 12684992653) (lf 666607518889443336) (lf 12684992653) (lf 12684992653)) (node (lf 53332287348809) (lf 891797394520850458) (lf 53332287348809) (lf 53332287348809)) (lf 3326211)) (node (node (lf 48932092846101) (lf 9150593984532266614870) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 8190993956846249820172) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 8191345250811324891172) (lf 69825364418591) (lf 69825364418591)) (lf 3342663)) (node (node (lf 103914654638229) (lf 1112511163147206668) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592315) (lf 999876090338721804) (lf 4362592315) (lf 4362592315)) (lf 8120770601) (lf 1035951066443415563))) (node (node (node (lf 872488965) (lf 9150593953745941037086) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 120953661784115) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695943) (lf 720657310145576980) (lf 1695943) (lf 1695943)) (lf 16980599003)) (node (node (lf 1812111379) (lf 9371954891426951331886) (lf 1812111379) (lf 1812111379)) (node (lf 1581231) (lf 720650713075810312) (lf 1581231) (lf 1581231)) (node (lf 103971162662587912732344344) (lf 999883787054333978) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490065)) (node (node (lf 828746454143238280) (lf 9298194966416557129828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 6051225687487578062860) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 999902478617788476) (lf 1843297) (lf 1843297)) (lf 3293533)) (node (node (lf 52229017165839) (lf 98415821029390) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 5903651735997144842254) (lf 1581121) (lf 1581121)) (lf 13429788191944845393964) (lf 7379562404179991855128))) (node (node (node (lf 1105927) (lf 8265006128515753967656) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 5460866824533992112136) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 891794098670321684) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658288700)) (node (node (lf 86321931657363) (lf 8486466149786613104704) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 8117414143935113560072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 846764698124124192) (lf 14698569883) (lf 14698569883)) (lf 3309861)) (node (node (lf 18143888236565) (lf 1112492471180820488) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311931) (lf 720652913575460876) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321377) (lf 999907977518104646) (lf 15101321377) (lf 15101321377)) (lf 3244397)) (node (node (lf 122608365592731) (lf 806234503990509600) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369674953) (lf 720654012952870926) (lf 15369674953) (lf 15369674953)) (lf 2056439) (lf 9371954879332323426328))) (node (node (node (lf 79791760605869319544422404) (lf 9298194933431208296488) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102266259734690) (lf 6936615357632695353352) (lf 102266259734690) (lf 102266259734690)) (node (lf 1761367) (lf 6936696432321592819738) (lf 1761367) (lf 1761367)) (lf 140204511772862)) (node (node (lf 2080579607) (lf 9371954905720602493000) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 8191345235418162102280) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 990879887542419488) (lf 139103322218709) (lf 139103322218709)) (lf 3277117)) (node (node (lf 33537050976269) (lf 806229005090111500) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 846753704350023692) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927751) (lf 120953661915228) (lf 7449927751) (lf 7449927751)) (lf 3408249)) (node (node (lf 88521357631641) (lf 135800692932644) (lf 88521357631641) (lf 88521357631641)) (node (lf 963883583378350214) (lf 846754802653691918) (lf 963883583378350214) (lf 963883583378350214)) (lf 8389566549) (lf 7896017197248293535772)))) (node (node (node (node (lf 286739) (lf 9372062967922403770396) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 135802974470214) (lf 1351717) (lf 1351717)) (node (lf 1925327) (lf 78072708431886) (lf 1925327) (lf 1925327)) (lf 2039929)) (node (node (lf 3154370575) (lf 9150611975841031946284) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 6051225685288554807304) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106505241) (lf 891797395997245466) (lf 48934106505241) (lf 48934106505241)) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 9371981935014948159574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362543145) (lf 5682263784414951669772) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 8191246184813662093372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260747)) (node (node (lf 121508719763613) (lf 135799082172428) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341791) (lf 76974404763660) (lf 4228341791) (lf 4228341791)) (lf 1621361843396739112) (lf 7379400274593406222360))) (node (node (node (lf 2483134469) (lf 8412490009113151242280) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 122053173428275) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165199) (lf 720657311621971988) (lf 13893165199) (lf 13893165199)) (lf 17114816699)) (node (node (lf 10403111059) (lf 9371981913024715604014) (lf 10403111059) (lf 10403111059)) (node (lf 105564794618024) (lf 720650714552205320) (lf 105564794618024) (lf 105564794618024)) (node (lf 6376104027) (lf 84670986174490) (lf 6376104027) (lf 6376104027)) (lf 3227925)) (node (node (lf 85231410240267290920763402) (lf 9298276032309361573990) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819341499) (lf 8117261023746805940236) (lf 12819341499) (lf 12819341499)) (node (lf 70925010329689) (lf 103362683830332) (lf 70925010329689) (lf 70925010329689)) (lf 3277151)) (node (node (lf 88521357615255) (lf 98415821045774) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288241696) (lf 693632413846421518) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13503516619794991923246) (lf 8486403077401597247512))) (node (node (node (lf 9597689991) (lf 8486403086197690269736) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 6936606350433440595976) (lf 1384489) (lf 1384489)) (node (lf 48933972369429) (lf 81371243151380) (lf 48933972369429) (lf 48933972369429)) (lf 139105000128732)) (node (node (lf 86321931657349) (lf 9298167925027583557696) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 846751505326768136) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398294557) (lf 8191246169420499304480) (lf 51133398294557) (lf 51133398294557)) (lf 3375413)) (node (node (lf 15944730714125) (lf 1112510063367127048) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 738667310608580620) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772459235) (lf 999920069864292440) (lf 15772459235) (lf 15772459235)) (lf 3162479)) (node (node (lf 8191075032088930599054) (lf 1112510064977739808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15302459524) (lf 7305649321597894688782) (lf 15302459524) (lf 15302459524)) (lf 2056419) (lf 7895918118056491204636))) (node (node (node (lf 900803497552822404) (lf 6862999537914772619308) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128655344124066) (lf 8190993954647226564616) (lf 128655344124066) (lf 128655344124066)) (node (lf 122609976631495) (lf 8191075029336124031002) (lf 122609976631495) (lf 122609976631495)) (lf 70927023841377)) (node (node (lf 10268893319) (lf 9150620998433449492552) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 999873891315466248) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520916) (lf 87968313081888) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 806234502648332300) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 891789699281633292) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108012517094375590) (lf 122054381502558) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 123708011454623) (lf 990895284127760444) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 8191246159524894654478) (lf 1646665) (lf 1646665)) (lf 16712114389) (lf 8265042150715703230492)))) (node (node (node (node (lf 1106053) (lf 8264916051025648255006) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 135804584968280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241755149) (lf 6936669407425293664276) (lf 6241755149) (lf 6241755149)) (lf 16712122612)) (node (node (lf 113261375774854) (lf 9371981911925203976236) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433767) (lf 8117261021547782684680) (lf 1433767) (lf 1433767)) (node (lf 53332287332377) (lf 84669643816986) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 88520954929289) (lf 9298185957018279116896) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 7305577262904345001996) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 990895278289256508) (lf 123710025162911) (lf 123710025162911)) (lf 3211609)) (node (node (lf 8117288054694580748428) (lf 806232303759261710) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 6936642382528994508814) (lf 12953575583) (lf 12953575583)) (lf 7315742819) (lf 8412417942723020161048))) (node (node (node (lf 11074084997) (lf 8412499016312405999656) (lf 11074084997) (lf 11074084997)) (node (lf 3154452519) (lf 12013387884) (lf 3154452519) (lf 3154452519)) (node (lf 1843401) (lf 8117414150532183326740) (lf 1843401) (lf 1843401)) (lf 68727732019293)) (node (node (lf 1220629) (lf 8486529196882861523002) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 738665111585325064) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 8117306070738196004896) (lf 6376087579) (lf 6376087579)) (lf 3490073)) (node (node (lf 102815008792731) (lf 16576790579) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845873339) (lf 693631317019148300) (lf 16845873339) (lf 16845873339)) (node (lf 53332555800609) (lf 108858899628102) (lf 53332555800609) (lf 53332555800609)) (lf 3514795)) (node (node (lf 88521357582479) (lf 891811142442729492) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575613) (lf 693632415322816526) (lf 12953575613) (lf 12953575613)) (lf 1007733) (lf 8265096191712208519192))) (node (node (node (lf 10134610055) (lf 9150593959243499175976) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 8190984947447971807240) (lf 11342766217) (lf 11342766217)) (node (lf 102762974726248130400632852) (lf 990873289264693268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1139548161054572732)) (node (node (lf 117108257235077) (lf 9371900862525073948744) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 891787500258377736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105181121531399715726983244) (lf 990879885126467616) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3522869)) (node (node (lf 51129237069837) (lf 74774777528328) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 738667312084975628) (lf 35738221912093) (lf 35738221912093)) (node (lf 1053968771944571042) (lf 122053039210584) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3309935)) (node (node (lf 8191210140077751713934) (lf 135800424349728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821735768226848834) (lf 738668411462385678) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1859763) (lf 7379454319987958022172))) (node (node (node (lf 900812294652502148) (lf 9150422824656682041388) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 5682263782215928414216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 6936714446720102334490) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023611969)) (node (node (lf 10671546503) (lf 9372062992111659581512) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 74775381508104) (lf 1564839) (lf 1564839)) (node (lf 1135030266232471708) (lf 8191201135623248773156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3506497)) (node (node (lf 103914654638235) (lf 1112492471449255948) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971885) (lf 999876089399148556) (lf 139100905971885) (lf 139100905971885)) (lf 6913040457) (lf 3416479)) (node (node (lf 864779649745649816) (lf 103366106382396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5973286921) (lf 990869989521817614) (lf 5973286921) (lf 5973286921)) (lf 16980549813) (lf 9298113862040845713436)))) (node (node (node (node (lf 1335431) (lf 8486403080700132130846) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 7986856024) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302181903) (lf 693635713857699860) (lf 5302181903) (lf 5302181903)) (lf 8523849851)) (node (node (lf 2214715401) (lf 9371846805035894243374) (lf 2214715401) (lf 2214715401)) (node (lf 12819226767) (lf 693629117995892744) (lf 12819226767) (lf 12819226767)) (node (lf 53332287234073) (lf 990876587665358874) (lf 53332287234073) (lf 53332287234073)) (lf 3326221)) (node (node (lf 101715631349897) (lf 9298276029010826690656) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 666609717912698892) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 103362683666492) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178845)) (node (node (lf 8117414157133615890572) (lf 135799216209934) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 8191020979543525720078) (lf 17114325179) (lf 17114325179)) (lf 68726792429613) (lf 7379409281792660979736))) (node (node (node (lf 1155205) (lf 7084387486198430908456) (lf 1155205) (lf 1155205)) (node (lf 11745435815) (lf 8590835763) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 891794095985967124) (lf 14430150867) (lf 14430150867)) (lf 70926889361469)) (node (node (lf 83418980732527781374738436) (lf 8265042170506912530496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 738665113061720072) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 7305757417884556427296) (lf 14832853147) (lf 14832853147)) (lf 3277083)) (node (node (lf 981886983952629915) (lf 806229004821676040) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 720652912099065868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 990900777055387718) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309929)) (node (node (lf 122608365609119) (lf 135800021516314) (lf 122608365609119) (lf 122608365609119)) (node (lf 869299194305118368) (lf 7305631307199385174030) (lf 869299194305118368) (lf 869299194305118368)) (lf 2056437) (lf 9150548914451132366872))) (node (node (node (lf 13356032135) (lf 9150611973642008690728) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 5460875831733246869512) (lf 12416524425) (lf 12416524425)) (node (lf 16443482325) (lf 81371243315220) (lf 16443482325) (lf 16443482325)) (lf 70927023595583)) (node (node (lf 6641530511650192507012) (lf 9371909869724328706120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516153) (lf 999873890375893000) (lf 516153) (lf 516153)) (node (lf 105181121517887267174711324) (lf 87969520877600) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3359035)) (node (node (lf 51129505521685) (lf 135798813736968) (lf 51129505521685) (lf 51129505521685)) (node (lf 95507501207548606221221916) (lf 8117414146134136815628) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443547813) (lf 8590819416) (lf 16443547813) (lf 16443547813)) (lf 3424627)) (node (node (lf 53330676293663) (lf 98417297424420) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023060679) (lf 846754801177296910) (lf 127008023060679) (lf 127008023060679)) (lf 8389599349) (lf 9297915703657241051164))) (node (node (node (lf 1155085) (lf 8486403088396713525292) (lf 1155085) (lf 1155085)) (node (lf 1548461) (lf 7305577260705321746440) (lf 1548461) (lf 1548461)) (node (lf 53332287348821) (lf 8117414153830718210074) (lf 53332287348821) (lf 53332287348821)) (lf 70926620958785)) (node (node (lf 1253401) (lf 9150593983432754987092) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 6051171644292049518604) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 891802892078989348) (lf 69825498701911) (lf 69825498701911)) (lf 3211591)) (node (node (lf 103914386186381) (lf 98415686647820) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 8191345237617185357836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6912811049) (lf 3178881)) (node (node (lf 1008911880453062808) (lf 103366106546236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646729) (lf 78073916227598) (lf 1646729) (lf 1646729)) (lf 991351) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 548869) (lf 9150620974244193681436) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 990900781685899334) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 999877189850349582) (lf 876635) (lf 876635)) (lf 2089207)) (node (node (lf 11543879812) (lf 9150593961442522431532) (lf 11543879812) (lf 11543879812)) (node (lf 12684992677) (lf 666607519023661064) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769431) (lf 8117459189826991996954) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 48930482233353) (lf 9298167937122211463254) (lf 48930482233353) (lf 48930482233353)) (node (lf 3825639465) (lf 639588120148426764) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 999889284478255140) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162443)) (node (node (lf 121506840682645) (lf 98415686811660) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592303) (lf 999876090472939532) (lf 4362592303) (lf 4362592303)) (lf 1621361843396968520) (lf 1135043453861691459))) (node (node (node (lf 1409359877) (lf 9371954882630858309662) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 135804450881628) (lf 125906229502117) (lf 125906229502117)) (node (lf 1827023) (lf 8117288049742616723476) (lf 1827023) (lf 1827023)) (lf 16980598971)) (node (node (lf 10134659219) (lf 8486529190285791756334) (lf 10134659219) (lf 10134659219)) (node (lf 1417385) (lf 8117288043145546956808) (lf 1417385) (lf 1417385)) (node (lf 103972048137830297584074776) (lf 999883788262293530) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3522833)) (node (node (lf 828750302635278472) (lf 9371981942711529554020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 6936669403027247153164) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 999902478752006204) (lf 53332690051161) (lf 53332690051161)) (lf 3342685)) (node (node (lf 17044242358287) (lf 78073312411662) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862567457) (lf 6051225688587089690638) (lf 70922862567457) (lf 70922862567457)) (lf 13429788191944442740780) (lf 7896107267041817853976))) (node (node (node (lf 1006706695) (lf 9150449844055423057960) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 5682227753418909384712) (lf 11745419399) (lf 11745419399)) (node (lf 981902380739747986) (lf 990873288056700948) (lf 981902380739747986) (lf 981902380739747986)) (lf 114852675792886373586534460)) (node (node (lf 99516071190675) (lf 9150548936441364922432) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 8191201120230085984264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 846764699466301472) (lf 16846119067) (lf 16846119067)) (lf 3457325)) (node (node (lf 18143888236557) (lf 891811141637423112) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 720652914783420428) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 108859034009670) (lf 15101304993) (lf 15101304993)) (lf 3260781)) (node (node (lf 122606218043535) (lf 1112497970349654048) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295834757) (lf 720654013087088654) (lf 14295834757) (lf 14295834757)) (lf 2023651) (lf 9371972893730832941080))) (node (node (node (lf 92919001325703) (lf 9371981909726180720680) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654538801314) (lf 7305550239107557474312) (lf 128654538801314) (lf 128654538801314)) (node (lf 52232775721031) (lf 7305631313796454940698) (lf 52232775721031) (lf 52232775721031)) (lf 1148555360443547838)) (node (node (lf 5838675991) (lf 8486529204579442917448) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 990866692060708872) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 999887085454999584) (lf 123709890928797) (lf 123709890928797)) (lf 3309885)) (node (node (lf 51129237020685) (lf 1112473779751305228) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665325) (lf 891789697939456012) (lf 103916399665325) (lf 103916399665325)) (node (lf 6912794663) (lf 120954869874780) (lf 6912794663) (lf 6912794663)) (lf 3424633)) (node (node (lf 123705863954589) (lf 891816092325429308) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177416278150) (lf 846754803861651470) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7852564533) (lf 9150422815860589019164)))) (node (node (node (node (lf 548883) (lf 9372080982320913285148) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 108859033698355) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925339) (lf 78073916391438) (lf 1925339) (lf 1925339)) (lf 8658034777)) (node (node (lf 81605370723245044522893318) (lf 9371972904725949218860) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61027123585039) (lf 6936669400828223897608) (lf 61027123585039) (lf 61027123585039)) (node (lf 66526426882073) (lf 891797397205205018) (lf 66526426882073) (lf 66526426882073)) (lf 3293449)) (node (node (lf 84628054252200188107194376) (lf 9372062999808240975958) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543129) (lf 5903624713299868942348) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195735) (lf 891816087560699964) (lf 123710025195735) (lf 123710025195735)) (lf 3342667)) (node (node (lf 121506572181645) (lf 98415686975500) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 76974404780044) (lf 8523341855) (lf 8523341855)) (lf 1621361843262521384) (lf 7822122132363240767512))) (node (node (node (lf 2483200005) (lf 8486276985408123666472) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 122057804218462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966972559) (lf 7305649324896429572116) (lf 14966972559) (lf 14966972559)) (lf 16846119099)) (node (node (lf 14161207443) (lf 9371846808334429126708) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 720650715760164872) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 6936714450018637217824) (lf 6241869907) (lf 6241869907)) (lf 3277077)) (node (node (lf 85232590831888008332066826) (lf 9372063008604333998182) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 8191048000041778364428) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 103362683846716) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 88521357615247) (lf 135799216390158) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806492703664705601568) (lf 8117261024846317568014) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13503584176538449985582) (lf 9150485864056349065240))) (node (node (node (lf 10134560903) (lf 9150485872852442087464) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 7305541231908302716936) (lf 2751766537) (lf 2751766537)) (node (lf 64327672078421) (lf 81372451110932) (lf 64327672078421) (lf 64327672078421)) (lf 139105000128700)) (node (node (lf 99516339658901) (lf 9371954901322555981888) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 891787498916200456) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057749) (lf 891800694397911072) (lf 68725987057749) (lf 68725987057749)) (lf 3391797)) (node (node (lf 33537051025429) (lf 1112511162878771208) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 8117306059743079727116) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369789603) (lf 120953527566424) (lf 15369789603) (lf 15369789603)) (lf 3211631)) (node (node (lf 8191210140627843104918) (lf 98417028988960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358554284164) (lf 738668410120208398) (lf 125358554284164) (lf 125358554284164)) (lf 2056403) (lf 8264852999531353325596))) (node (node (node (lf 900812293645844612) (lf 7084360466799689891884) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 639585921125171208) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 720660610022637594) (lf 122609976631447) (lf 122609976631447)) (lf 70927023841345)) (node (node (lf 14429659287) (lf 9298194951023394340936) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 999873891449683976) (lf 1564851) (lf 1564851)) (node (lf 1008927827197329564) (lf 87969521041440) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 846753699786547212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557138605) (lf 891789699415851020) (lf 106115557138605) (lf 106115557138605)) (node (lf 135255433986214) (lf 122054381518942) (lf 135255433986214) (lf 135255433986214)) (lf 3187075)) (node (node (lf 106113677893785) (lf 1112510066856788028) (lf 106113677893785) (lf 106113677893785)) (node (lf 5973286983) (lf 891790798793261070) (lf 5973286983) (lf 5973286983)) (lf 16712114357) (lf 8486403079600620503068)))) (node (node (node (node (lf 1204357) (lf 9371720695450234617886) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 12013371480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7315496973) (lf 7305604288900155785236) (lf 7315496973) (lf 7315496973)) (lf 136905708437688)) (node (node (lf 113261375897743) (lf 9298276000423524368428) (lf 113261375897743) (lf 113261375897743)) (node (lf 1564847) (lf 8191047997842755108872) (lf 1564847) (lf 1564847)) (node (lf 48933972287513) (lf 84669778034714) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 88520954912905) (lf 9150621011627589025888) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 666609716570521612) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 999902477678215228) (lf 140202699612319) (lf 140202699612319)) (lf 3227993)) (node (node (lf 8117414157133615939732) (lf 1112477078420455438) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114341567) (lf 7305577264003856629774) (lf 17114341567) (lf 17114341567)) (lf 8255283307) (lf 8486204919017992585240))) (node (node (node (lf 1122437) (lf 6862999535715749363752) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 16576790636) (lf 6912548903) (lf 6912548903)) (node (lf 15034073288) (lf 8191201126827155750932) (lf 15034073288) (lf 15034073288)) (lf 70926889558109)) (node (node (lf 46732801155093) (lf 9150611983537613340730) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 8117306057544056471560) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 8191093047033168429088) (lf 14967087323) (lf 14967087323)) (lf 3162395)) (node (node (lf 120409073901723) (lf 806221308240166920) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 6051252709085342334988) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 108859033845830) (lf 70925010313249) (lf 70925010313249)) (lf 3539297)) (node (node (lf 122606352326807) (lf 81371242848276) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575585) (lf 693632416530776078) (lf 12953575585) (lf 12953575585)) (lf 958515) (lf 9150539907251877609496))) (node (node (node (lf 11208351879) (lf 9298167911833444024360) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 630578721870413832) (lf 12416524453) (lf 12416524453)) (node (lf 14832804051) (lf 990873290472652820) (lf 14832804051) (lf 14832804051)) (lf 139104597278908)) (node (node (lf 117110136316053) (lf 8265105225299742343240) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 891787500392595464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105180088500219139439820828) (lf 999887084515426336) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3359031)) (node (node (lf 51131384569883) (lf 74774173081608) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 738667313292935180) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 122053173428312) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 1318945) (lf 846775147242684452) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 738668411596603406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 8412471988117571960860))) (node (node (node (lf 106507) (lf 9297996777246626889772) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 5903624711100845686792) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108003719927611542) (lf 8191093043734633545754) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889590881)) (node (node (lf 14429708439) (lf 9372081006510169096264) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 74775381524488) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 846766897147379748) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 121506840682651) (lf 891811141905858572) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905971869) (lf 76973062422540) (lf 139100905971869) (lf 139100905971869)) (lf 6913040425) (lf 3539325)) (node (node (lf 1008894837821505688) (lf 135802303381564) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1646791) (lf 999877188910776334) (lf 1646791) (lf 1646791)) (lf 16443547861) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335443) (lf 9150485867354883948574) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 16576790616) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449862223) (lf 693635715065659412) (lf 7449862223) (lf 7449862223)) (lf 8389615675)) (node (node (lf 2214699017) (lf 8265105211006091182126) (lf 2214699017) (lf 2214699017)) (node (lf 1433773) (lf 6051252706886319079432) (lf 1433773) (lf 1433773)) (node (lf 66526963769369) (lf 990876587799576602) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 9372063005305799114848) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 666609718046916620) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 8191345264005464424508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195229)) (node (node (lf 1302559) (lf 1112510063769780238) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 666610817424326670) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845590604) (lf 9150296712871999160344))) (node (node (node (lf 11074183301) (lf 8412553059507934543912) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 12013535342) (lf 11342766215) (lf 11342766215)) (node (lf 14698586323) (lf 8117459186528457113620) (lf 14698586323) (lf 14698586323)) (lf 68727329366109)) (node (node (lf 83418980840616371656237074) (lf 9150485886046581620800) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466515) (lf 738665114269679624) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 846764696781946912) (lf 14967070931) (lf 14967070931)) (lf 3326235)) (node (node (lf 981886983818403986) (lf 1112473779482869768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 8117288045344570212364) (lf 1548349) (lf 1548349)) (node (lf 12987084341976316444704) (lf 990900778263347270) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3342697)) (node (node (lf 87421577519247) (lf 990890334647713818) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 720654011610693646) (lf 581699) (lf 581699)) (lf 2007267) (lf 8486511163792654336024))) (node (node (node (lf 7305658333200028598407) (lf 9298185926231953539112) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 5682236760618164142088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832803989) (lf 81372451274772) (lf 14832803989) (lf 14832803989)) (lf 69826438225983)) (node (node (lf 7822122132367603810436) (lf 8486511190180933402696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466967) (lf 74774039166984) (lf 466967) (lf 466967)) (node (lf 105181121531399715324264476) (lf 8191345248612301635616) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3391803)) (node (node (lf 33537319477261) (lf 98415418540040) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714816837451367415836) (lf 8191201122429109239820) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134155788370084) (lf 8590835800) (lf 134155788370084) (lf 134155788370084)) (lf 3539315)) (node (node (lf 53330676293661) (lf 90167335870500) (lf 53330676293661) (lf 53330676293661)) (node (lf 118210990497927) (lf 8117414147233648443406) (lf 118210990497927) (lf 118210990497927)) (lf 8121131109) (lf 8486276978811053899804))) (node (node (node (lf 3020136461) (lf 9371846803936382615596) (lf 3020136461) (lf 3020136461)) (node (lf 1417357) (lf 666607517547266056) (lf 1417357) (lf 1417357)) (node (lf 48934106603593) (lf 846761399589240858) (lf 48934106603593) (lf 48934106603593)) (lf 14167680482238421467232)) (node (node (lf 18143619751945) (lf 9298167936022699835476) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023575) (lf 7305550241306580729868) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 891802894763343908) (lf 53332690001951) (lf 53332690001951)) (lf 3227975)) (node (node (lf 121506572230797) (lf 135799081992204) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 990868891083964428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8121000009) (lf 3211649)) (node (node (lf 2617548835) (lf 103362683920444) (lf 2617548835) (lf 2617548835)) (node (lf 630851) (lf 8191345238716696985614) (lf 630851) (lf 630851)) (lf 1040503) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 155655) (lf 9371981903129110954012) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 1112510067527876678) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855844362) (lf 999877189984567310) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 2023655)) (node (node (lf 11544002701) (lf 9371954890327439704108) (lf 11544002701) (lf 11544002701)) (node (lf 12684992653) (lf 666607520231620616) (lf 12684992653) (lf 12684992653)) (node (lf 53332287348761) (lf 8191246166121964421146) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 84628054144109948558278664) (lf 9371954913417183887446) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825639449) (lf 639588120282644492) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 999889285820432420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 103914654638221) (lf 76973196337164) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 999876091680899084) (lf 4362592287) (lf 4362592287)) (lf 1621361843396968488) (lf 1144050653250650179))) (node (node (node (lf 2483101701) (lf 9371981904228622581790) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 135804451029084) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695887) (lf 8191075026037589147668) (lf 1695887) (lf 1695887)) (lf 17114816747)) (node (node (lf 10403094675) (lf 9150611976940543574062) (lf 10403094675) (lf 10403094675)) (node (lf 1581229) (lf 8191075019440519381000) (lf 1581229) (lf 1581229)) (node (lf 103972048137830297449857048) (lf 84669778198554) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178773)) (node (node (lf 828750302635262088) (lf 9298276031209849946212) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232283) (lf 7305604284502109274124) (lf 67624059232283) (lf 67624059232283)) (node (lf 70925010329693) (lf 999902479959965756) (lf 70925010329693) (lf 70925010329693)) (lf 3162463)) (node (node (lf 34636696870927) (lf 135799216373774) (lf 34636696870927) (lf 34636696870927)) (node (lf 11806208975238779568160) (lf 6936669404126758780942) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 69826438291503) (lf 8265042148516679974936))) (node (node (node (lf 4764803079) (lf 9371810772940340330536) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 5903588682303826657288) (lf 15503581351) (lf 15503581351)) (node (lf 1744981) (lf 999880487445659668) (lf 1744981) (lf 1744981)) (lf 139105067049149)) (node (node (lf 117108257235091) (lf 8486511185782886891584) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447589) (lf 846751503984590856) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 891800693055733792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408175)) (node (node (lf 33537319477275) (lf 98415418212360) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 6936714439023520940044) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958095008) (lf 108860241969222) (lf 123709958095008) (lf 123709958095008)) (lf 3309933)) (node (node (lf 122608365592719) (lf 135800424169504) (lf 122608365592719) (lf 122608365592719)) (node (lf 15302557896) (lf 720654014295048206) (lf 15302557896) (lf 15302557896)) (lf 2023635) (lf 9150620972045170425880))) (node (node (node (lf 92919001325701) (lf 9298275998224501112872) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 639585919782993928) (lf 128655344124076) (lf 128655344124076)) (node (lf 52232641372183) (lf 720660608680460314) (lf 52232641372183) (lf 52232641372183)) (lf 140204243140798)) (node (node (lf 10268893331) (lf 9150611991234194735176) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 990866692194926600) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 999887085589217312) (lf 139103322218653) (lf 139103322218653)) (lf 3326269)) (node (node (lf 51131384569877) (lf 806232303625043980) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399665309) (lf 8117459182130410602508) (lf 103916399665309) (lf 103916399665309)) (node (lf 135255434215622) (lf 120954869891164) (lf 135255434215622) (lf 135255434215622)) (lf 3449251)) (node (node (lf 106113677910169) (lf 103366106218556) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035945575462789254) (lf 891790797451083790) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16980582645) (lf 9371810766343270563868)))) (node (node (node (node (lf 548899) (lf 9150341752166807830558) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 108863664685126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15705260238) (lf 78073916407822) (lf 15705260238) (lf 15705260238)) (lf 8658034745)) (node (node (lf 95668115988614) (lf 9150620983040286703660) (lf 95668115988614) (lf 95668115988614)) (node (lf 1360147564766552102) (lf 7305604282303086018568) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 53332287332425) (lf 990876586591584282) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 88520954929301) (lf 9372081014206750490710) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 6051198665889813790732) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 891816087694917692) (lf 123710025195679) (lf 123710025195679)) (lf 3490133)) (node (node (lf 121508719730837) (lf 135799082319884) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575611) (lf 5682263785514463297550) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 7895909108658213191704))) (node (node (node (lf 9463472261) (lf 9150359772062875484200) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 135804585246814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695945) (lf 738671708655091732) (lf 1695945) (lf 1695945)) (lf 2072701)) (node (node (lf 14161240211) (lf 9298122882434240004148) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 6936714436824497684488) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 7305649331493499338784) (lf 8255152219) (lf 8255152219)) (lf 3326229)) (node (node (lf 85232590957989897477251082) (lf 9372081023002843512934) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138001528627387) (lf 693631315676971020) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329633) (lf 990900775847395398) (lf 70925010329633) (lf 70925010329633)) (lf 3342687)) (node (node (lf 105014166282395) (lf 135799216537614) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705568800) (lf 8191048001141289992206) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13503584176538181550126) (lf 9371846792941266337816))) (node (node (node (lf 11208302727) (lf 9371846801737359360040) (lf 11208302727) (lf 11208302727)) (node (lf 11342766245) (lf 630578720528236552) (lf 11342766245) (lf 11342766245)) (node (lf 51133264076821) (lf 8191345242015231868948) (lf 51133264076821) (lf 51133264076821)) (lf 1139548161054572732)) (node (node (lf 117108525703317) (lf 9150620994035402981440) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 8117459179931387346952) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057693) (lf 891800694532128800) (lf 68725987057693) (lf 68725987057693)) (lf 3424565)) (node (node (lf 51129237069845) (lf 74774038863880) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 8191093036038052151308) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 120953661784152) (lf 15772475619) (lf 15772475619)) (lf 3260783)) (node (node (lf 8191210140627843104910) (lf 135800424333344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15302557828) (lf 8117306060842591354894) (lf 15302557828) (lf 15302557828)) (lf 2056371) (lf 9371657643955939688476))) (node (node (node (lf 7379454317793297612932) (lf 9297969755648862617644) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 639585921259388936) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976533143) (lf 720660610156855322) (lf 122609976533143) (lf 122609976533143)) (lf 70927023808609)) (node (node (lf 10671546515) (lf 9371981927318366765128) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 999873892657643528) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520860) (lf 87969521057824) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440961)) (node (node (lf 88521223397525) (lf 846775145632071692) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472885) (lf 891789700623810572) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108012517094375590) (lf 8590835820) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 123705863938201) (lf 999902483382517820) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933166964745) (lf 891790798927478798) (lf 48933166964745) (lf 48933166964745)) (lf 16980549861) (lf 9150485866255372320796)))) (node (node (node (node (lf 1335429) (lf 7896107270340352737310) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 16576774232) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989319) (lf 693635712381304852) (lf 6375989319) (lf 6375989319)) (lf 136905708437688)) (node (node (lf 1006739465) (lf 9372062976718496792620) (lf 1006739465) (lf 1006739465)) (node (lf 1433743) (lf 693629116653715464) (lf 1433743) (lf 1433743)) (node (lf 66526426865689) (lf 84670985994266) (lf 66526426865689) (lf 66526426865689)) (lf 3260685)) (node (node (lf 101715631349909) (lf 9298194964217533874272) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 8117234002149041668108) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 103361341489212) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277145)) (node (node (lf 8117414157133615939724) (lf 806234502782550030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 666610816082149390) (lf 12819325103) (lf 12819325103)) (lf 1925347) (lf 9150287705672744402968))) (node (node (node (lf 10000375941) (lf 7084360464600666636328) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 12013535340) (lf 6912598055) (lf 6912598055)) (node (lf 1728595) (lf 846758101054357524) (lf 1728595) (lf 1728595)) (lf 70926889492573)) (node (node (lf 46732801187861) (lf 9298194943326812946490) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 8191093033839028895752) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 738678307067035680) (lf 14832853203) (lf 14832853203)) (lf 3195163)) (node (node (lf 837756402579759250) (lf 1112466082901360648) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 6936696424625011425292) (lf 12819325083) (lf 12819325083)) (node (lf 70925010280481) (lf 108860241805382) (lf 70925010280481) (lf 70925010280481)) (lf 3211625)) (node (node (lf 105014166282383) (lf 806232304564568090) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559201) (lf 6051252710184853962766) (lf 12953559201) (lf 12953559201)) (lf 111830139851395718072385586) (lf 8265105198911463276568))) (node (node (node (lf 13355835527) (lf 9371954888128416448552) (lf 13355835527) (lf 13355835527)) (node (lf 11342749833) (lf 630578722004631560) (lf 11342749833) (lf 11342749833)) (node (lf 121510330785941) (lf 999880488519450644) (lf 121510330785941) (lf 121510330785941)) (lf 2089087)) (node (node (lf 117110136348821) (lf 8486466154184659615816) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 891787501600555016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105181121531399715726983196) (lf 87968178700320) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3408183)) (node (node (lf 18143888187405) (lf 98415418392584) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 7305757406889440149516) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 122054381387864) (lf 7315693605) (lf 7315693605)) (lf 3359091)) (node (node (lf 35736342749209) (lf 891811143516471332) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 738668412804562958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224480056518695862450) (lf 8486258964412544385052))) (node (node (node (lf 122891) (lf 9150449846254446313516) (lf 122891) (lf 122891)) (node (lf 1351112876580175884) (lf 6051198663690790535176) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1108007568553853078) (lf 7305757414586021543962) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889590849)) (node (node (lf 14429642887) (lf 8265105231896812109908) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 5460875833932270125068) (lf 2023615) (lf 2023615)) (node (lf 69825498701915) (lf 846766897281597476) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 103914386186389) (lf 1112497969007476748) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 76973196640268) (lf 139100905906333) (lf 139100905906333)) (lf 8121016393) (lf 3383707)) (node (node (lf 1008911880453079196) (lf 103361475477555) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 78072574050318) (lf 13490512009) (lf 13490512009)) (lf 16443547829) (lf 9150548916650155622428)))) (node (node (node (node (lf 89070240841860) (lf 9371846796239801221150) (lf 89070240841860) (lf 89070240841860)) (node (lf 99517145063557) (lf 16576938072) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989263) (lf 6936696429023057936404) (lf 6375989263) (lf 6375989263)) (lf 17114833147)) (node (node (lf 149535728975884) (lf 9150593962542034059310) (lf 149535728975884) (lf 149535728975884)) (node (lf 12953444521) (lf 6936696422425988169736) (lf 12953444521) (lf 12953444521)) (node (lf 66526426767385) (lf 990876589007536154) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 720660063086346376) (lf 9372081019704308629600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416524441) (lf 666609719254876172) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 990895279363031100) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244381)) (node (node (lf 18144022454287) (lf 1112511163281424398) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 666610817558544398) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590572) (lf 7379454317788934766616))) (node (node (node (lf 1220741) (lf 9150422822457658785832) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 16576938094) (lf 15503532199) (lf 15503532199)) (node (lf 14295916691) (lf 8191246162823429537812) (lf 14295916691) (lf 14295916691)) (lf 68726792364093)) (node (node (lf 83418980840616371454885892) (lf 9371846814931498893376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 7305757404690416893960) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 8117414157129253093408) (lf 16846151899) (lf 16846151899)) (lf 3391773)) (node (node (lf 981886983952621714) (lf 806232303356608520) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 8191075021639542636556) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321437) (lf 999907976175927366) (lf 15101321437) (lf 15101321437)) (lf 3178861)) (node (node (lf 105014032031887) (lf 1112510064575086618) (lf 105014032031887) (lf 105014032031887)) (node (lf 680003) (lf 8117288046444081840142) (lf 680003) (lf 680003)) (lf 2007251) (lf 9150593950447406153752))) (node (node (node (lf 1122313) (lf 9371972902526925963304) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 5903597689503081414664) (lf 12550791341) (lf 12550791341)) (node (lf 16443416725) (lf 81372451291156) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966)) (node (node (lf 7822230218758660702340) (lf 9150593976835685220424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516119) (lf 74774173384712) (lf 516119) (lf 516119)) (node (lf 123709890978005) (lf 990879886200242208) (lf 123709890978005) (lf 123709890978005)) (lf 3522875)) (node (node (lf 51129505521677) (lf 806222408020246540) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714830349899516968988) (lf 846753703007846412) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 999920070938050652) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 53330676293657) (lf 98417297440804) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023044231) (lf 8191201123528620867598) (lf 127008023044231) (lf 127008023044231)) (lf 8121131093) (lf 9150359765465805717532))) (node (node (node (lf 81000834017453136196747268) (lf 8265105209906579554348) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992677) (lf 8117233999950018412552) (lf 12684992677) (lf 12684992677)) (node (lf 66526426882133) (lf 846761399723458586) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 48930482233365) (lf 9150621005030519259220) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361316282518) (lf 639588118806249484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 999889283538681892) (lf 69825498701855) (lf 69825498701855)) (lf 3260743)) (node (node (lf 121508719730843) (lf 1112510063635562508) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 990868891218182156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120999977) (lf 3309953)) (node (node (lf 6644080675) (lf 135802303545404) (lf 6644080675) (lf 6644080675)) (node (lf 745549) (lf 990869990595592206) (lf 745549) (lf 745549)) (lf 974951) (lf 9371954881531346681884))))))
set_option maxRecDepth 524288 in
private def p23688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101a36cc707080d19fe382840685c31b6417040118cfe0042341c683002137b601a83ca9b9b110c6f64dc38c0a370a6d1c6071b9915ae303856a9b3b180c6ce4d9f8c0e367a333c6071b45198630286608cc7181433146138c06184a2f2c6050ccd02c615e80b085ab0adc16a456f8c0e15ba2b3c6070acd0c0e2f283029ae7181c6b945698c0e15a22b6c6070ad911c6304847088f3182423c44738c1211ca23bc60908ed17262e48e029c13109c70445ff8bf617fa738c297035a02542058dbe9cdf015c2158d908b5b16b4284874f8e9e1cae3a8872a9bbf01d40a580a31bbe01fa736c2791b7d073e11485f7039d39ae020845b0ab60f3a726c4b91c9939a614a83371c3d399e232840707aa1c1c3b786fa9ccb10242764e63835a19540fb801901560ed41dc808f1cc30a6417f47538e5a1d4a72fc279052e080c1318dbf0816166419d80949cbb19642d64e5b852a395a72cc3b91caf013402782fe9cab006c1314e538ac616123acc02f01051a3e374868e80e7183446f407180e2004c03946d78c7e1362118c2e10b6e1d6436b422b8462005c1154e51862a036a727c43d098d393625b85d68d6f1dbc35b4e1f8b2e387a723c4c10382391a4f6c9ed166e2c940a48b5a93db27b40a2815f18f527b665f815318c51a4e3b7869293d727ac4f682fe9c9701041e54d77857235da724c4b509d9391e71881389c8b39145bd8155165939160a881691931390e31486649c8318fc2d14189805e0622434c86710aa19bc4344e3f8c1a2dca19dc2b907320cea0a3ce3f02ba051c0b08b2a9c7f38fc0b48155164138fe59e815118d136863018da09c7b14d426c4e3b85720cea35ac6b501761db43534e39840609a223ac60908e938d60098e349c6f10ec2eb4e35803608a2719c13f1c6300640484e2f9c52175a716c0e91be1381e0e08e068d531dbc3544e2b8a2e182407a84749c2300a40128a4c8d571d7c35545218a421464048843b1c2138a62cb840e9c4f1664712c5970bad379625a8de48eeb18243ba4e238a8a10d2710c4c10275387e104826a9c3b080c1144e1b82e2020a41cc841067e20e270cc52709b1385e0258d7e9c2b04540354e1387f637ca39dc2810e751b8e3a886e28d371ba434d471d8ede1c72708c05308e9383e2f8864c9c1b058426c4e0b814e1952704c04b0121381e05384c1027106260c480828a43182430285209c0b182430285169c070bbc2e985689c03062c0fd46bb8ea21aea6ffcdff177e07046344dff837206c45d64dfd80a20fdc1f24dfb850a0aaa6fcc51f0e4537de15e82bb003d37d66c185a29be700fc22e83c89be301b4035831f024106ce0d981b705fd1d1e20a802900fe360c2d0451f8e5a1d1a1e6c0410799146e28f84090a3537be205840d0a3137b607884729b9f18141cd8dce8ccb18143324deb856e033418b82d49bd3062c0c184609bcf0ba417281d29bcb1504277470d8e1a101a18ec6030639186630186188e831dbc3a04de3896606a40964de18df21cfa6efc12d1b0a1a423bac43b08e91bd637a86f70ee91b3e3b386ce8eef02d416246db8eee1b6a6eec1531511185630186149bb717bc3254dd98bde1932369c16716551a1e34386d2858b0abc162461f8c0a187c3304dd7812e2e8a6eac6ef0ecb1d9c3b242d9856e0b620e7c2b706260b520e5c1cb05ea073a6e9c14f1641304e60981531865374634386f48d631d9c358410b80c2042a3abc6030bda0c6430a46898d121d5c2db456b8a9215aa366c7730d99373e31586649b9b091c2b64dcb8d621d9c3774c1182be30426e4c5cf05fd1ace0a9814518491a1634286b29b8f189432542d3856e0b4a16bc2b705ad371630e832985620ca2388c7770e21370e30f86629b8306140fd4dbf840609926dec31f01da048a356c7510d59195625d813885a30adc16846518caa16ec32847b58c1203b421d84728bd3180c2f487b49b7717bc32988478b961572190c603064121162f886528dab0e141d782e10daa1baa3d9c6030f65154630382430aa215a2093c5bb0b9a118208fc12705d2047a30bc847108619bc4224321864217ac30b4db9863e049417c825c9b6f0b94179825c9b6b061422e84ec9b67029c09c4db1831236be01d80828e7700e40424181830200dc04146818d021cea0c6c037031a020a18ec31d0c311b2601d83ca85230a4417086c90ece1b626d5c6031b5536b601d80849b570c8430c4da59b4a0bd43334da98b1a1d043b787369b4f03b40924d79863e0af40738d789b4b181423985cd0cc1368e11f856c8f6b0c8430b447f88fe1ed43dd847b0f7d368619186188f670c8c30b447f8f621edc23f87b28f63121424887b09b3f091c2a485689b3b17a43094d9b8e8616826ccc4d91b2f1a5c390c7510e411b0e39686c29b2b0cb40d781369b2709f40424d91852e024a6c7c1ad01211d663b987588df31db437c4d8d8036005c03646d58eee1b526c5c25700d9362600b83ca9b0f044c17f4d858eda1ad234ec6b70ede1a726c1c7470e5a1a626c0c6950d831d7c3604d7f884e024a6bec5910aae16826bdc40b08691cc6399873081970e0c15883410651030e06180cb003d35e6303823f05fd35de1cd862b0675088e10c8223003d35d618d81ed024135ce11f856886070c0c157820f069a0b0a2ffc5ff0c0224226b8c05907d1) (q (ReplayFast.packedGroup 6 0x1b560c5837c8b4b169443c886f067e21d22d2c5a510e20d1443645a586860d44435459f81d2074a245c0d5091503ae40c881d090a205a073c0eb01ce007a200c59f08021692343c18508ba00fc070449f808a0124526449b81e2007a245c5f905ad121e245849b090e1e9c24287ac890f123424388de8937122c46a87a5093a2362245c48b09361edc24c87ba8937127c24d89028917120c244848b0f7d16de16286870b6d08ce11986d4811b012420d808c91f701641f248f980ba37da23fc47f0cbe23de47b8487090223ea47bc8f90926240a32fc4970cbe123447b412d82a612c40964f6f9b2e13527b6c04907ad3dae206813504d53da607980e900d5212e312884a9ecf109c21a45098cb214227b2c31f04b937d620a8df500fd3d8e0ba86549ec311947afc04907a93d7626081b10a313d6e1528f59854209927abc3fb1eab00d421180511bda0f941e487558bea1d5274dc4b11d353d4e2278e8e806f00dc6c94f51884e39f27a7c117077207ea7a6cf4d022a07ea034c1af03563d1472b80689e9b045401883b5076e0ee47648e57014a01a26c7c4271b1d3d2e14180869e930b9c0914f4784f60aaa7a2c1190592036a7a1c01d04d13c0e2138f029e8301ac03680e904a53cfe0538f3d866204f279dc4ab1e51188e2f2866105ca16ec30a4247848e15a2120c01f1bee090417f46218c42188c2074f398026006c1174eb5836e025230dc38f1c7517f602b8eb48bc7186c2fe430d8bc60c341a887769e6f0e7c6e14deb86ea37aa472c4910c21213605a8108909704cc19d484991ca213442585711091239679b857f0af2239279bc8eb0aea239a6eac3870cee0c3c3088dd5075538662558e189e3f0ef478f4f358b121a043804e5f8e96397a799c62504d13cc613c8203081a12ec25c8dbf1d4a09a2797c62f09d53cb627684f3095218bc33f873f0b4537be2058def0a2e0e843314f0b9e1636ca731c1751cc53cae0ba84bb09d939ee22f8e7a9e53101c39084d29e4f05bc0d88db29e4b10b40dc80909e473a3c2558f089e430a2404a4f1f9bbe164437e4f1d89621b62768ced10bad3c6e21487b49e3310a41f24f1789820742041c5f701053c563128e3a838b07140484705897e166420746fd8dfa1c12041c22505a500be017817d01053c4e31b853509b93c460178d929e1f10b40e08e7c9e1b13bc27685f10c42175a315c0a31dd10e6e315839b0cc53c2e1cc813c9e131c842034e2d9c5a01aa247c48f08f60f52783c6fd0d713c1607a84769e07012c6c84f018bde157277fc41d0cfd39860488e6101253bf618b82d49df709e41144ef98d5e1c9277bc1c5038e0bfa730c39d1cc13bd622184749de70a240494ef182f2029c09e4eef896a13aa236c46d08893bb6054846b08891a26310864c860b1a2418286cb05851b7e36f85b69dd70b940e64ee9834212cc0964ee7808213142618e73079d377e20c8dde9dcb046472b4ee1889e3b823afc1790ebd3b8e02d82fe9dc303fc05d4edf8b22168272cc2031cb1154e10485529dbb0c5c0924edb8a4e134a76cc6ab0d711d460d487509daf11941e94ed58ac6235a769c29304c93b4606d85f901b93b3e2328e8f1d860f4a766c31505a50f4e20c856307a53b2e14f81f29d93036c06e85f905a53b1e2fb82d89d8b028c0a587329d871bf438f4ec188ca0f5275fc6d90e513af62e884728673131419c813c9d7702a42224eb98986175a75bc1ad1d053a560a58e949d6b10ac0494eb3806a3a72034c25300d13ac618a85f905a93abe2a485689d5b024402982fe9d5710ec2394ea98d76101a753c4b10261361e08d8d869d1f12ac7474ea5872e38ea751c5071d431cac37f4e9f8b1608342c2468b8df21a2a74ec3f700a201aa74dc0a3029e04b274cc62d06753a5e17f80ef81de03cc00f4e95814604b2749c01900d53a462ab85889d1f149426a4e8d9c76387a745c3c91d1317d42ae42818e2a1c7a01cc03905013a1e72b806885030a040404e8584fa36b2741c16f1b653a062e684749cff1b743764e7d852e0252100c201003d39ee22c85d69cf30594014807e9cef00fc1e74e7582de1d7a739c5590ab6175a738c11304a5396613c822c9c0736142588e030259391e6c284b10262380e006867e9bc712c405181309bbf158c1eb4da587ae1ec62d5877f8ea61c023b9c5310ff91dc61da8e588edf00fc22e83ce8edb043c08b82fe8ecf102c132475f814e03723aec4b7097215642eb425384a6096c17f475b8856015c0484521885a14823a3c0750e8d1d562a4855c8ea300a46ef474b84f239c2399c0791bc51ace0a586b28e0f18146d2465f893a1ec2234c60108d118462fd86108bfb17f432f43d9877a0f62095c079025504c603c8130825f01e409743d3877a0f4a1ebc3bd07ad04b603c812c85870abc161408d80ee02321eac3bd07a901fe03a807e8def10b472346df8dee1b7a352c6f70d491ba63b3870685c31d9c17046838dd21a0a373c6e90dcd1af637486bc8d5f1ba4357469f8dd21a7a36cc76f0db11c3e399870e8d471ccc35146c58eaa1b1239cc7730ee11b763b986dc8d7f1dcc35f472d8e5a1dfa372c72d0dc91c5e3a887168e4f1d7c39c47158ebe1c5237ec75f0df919fe3b6867e8e171db43a547098eda1c9a2dbc75d0b6d1c1e3ad85b6880f1c2c20347058e12) (ReplayFast.packedGroup 6 0x1aa372c5491ae51b0e25a86c18a8213b2356c03d1f1d0046356801080d301a46d6469982f2382a034c06904fa261a034c069012e2552034c06904f22772034c0691461084e1fb8dec80d309f44c3802b04da0acc15780690d321b0c2ab821280d309f44c384150056082c13d89f700d2288c1368933055a01fc04c814102c627444da85451e990ac61fd8dec80d309f44c38933055a09e44ee82b1028205a40af816502a627dc4e889b513820edc08a8031014e01a40f942b184fa261c209826d005601fc34c8a310dca09b4158827b13ed0d763608d9a85630ac415781690c7e0d725b1c4231f352b2e0b98d9493ff27fc0358e7100d927fe027804d1b0e094c038432b84f60cac14a826293f70cac133400993f627fc0048acb1fca2d8c01a83fb187232045f280991f6a3312640c04b1c12385c7928118987330e47a080091596151c66283fb1fca2d8c04c8f6717c930e67a08d211902349c2558fe516c6104c0048acb006a0fec1e4844700ea12b45f2841f1ebe30e40148d1101f6346c747871b0e3e1aac05d800d1a5a34ac33f4d119ebe30e40048acb1e8234846408d271fca2d8c20980351d3a344474c8fe516c63d0469084131a4e01d438d8eff1a5a34ae2c88d2a9ebf349c0048acb095a2f9420f8f411a4232047f28b63082600d41fd83c9088e045474e8d1b1a223b36747846507da1c6c37c8f5e9903002456583fb1bda00d41e485f51fca2d8c0a0815f02ca054c6628c3919020454053807101b608847664f7784e601fa7a0c009159600d41fd83c91e82102426f84349e83002456583fb1be630e46f680351fca2d8c4ff89fb1fe600647bb814102ae052c6628c811fe204ec0d78f409eef349c0048acb07f637b47bb8fef1c123f2c5f28c81034633140ba8ff102753fce693800915963fcc7bb8e0917ca3fbc0d18fcb198a3d8c6404fef9a4e3ddc0048acb1a3600d41fd83c908aa3fbc71184231a2211c423283ed102d3dde0048acb07f637b46ce8d1b006a0f2422a8fef1c4615147b484231eee3444243846507da078c3f44fef9fca2d8c0048acb07f637cc01a8cc51f0a3fba7f8c5451fe13fce0048acb07f637cc61c8ded1fca2d8c0a08157029633146408545027a3fc627786251bb13fbe04c8be49fdb14b423284170a0d38560188e149fd70fe40288d8b8066362a7f4c42307c53f9e15280709fcb00247888aca9fc710a42074fe1827210240484f51835a3d427efc0c5003d18ae0a1862a9e4f17ac30940099a563a145b1809700122f9277fc3bd0956105c33f4e999ea6346a67cc3f11e3d0f1e2aa83c693fb130479349f9806a0fdc1e44135826a3a622dbc07700920fb478f4587887611c2257c19d1cf912b60258e09006a0fec7b383d983d201aa004c00919f23c0c565809d1cbe331210ac4ab1dfd00266968009049a3c0c56540098aae09cc01584150b2216843a186c1042207fc0078009042a1d2434d87270e7e1c2c37c807513f227f47ef8acb1e062f9404c8421198a19fc1ec8d1100a20fe421183e51c46157c69085871cf212bc25683090bc216da1ecc5631bbe0f642d483eb0a023ed46934fdf812e2f9414b85fd1a223f761f88dde9f6b10947da469d81461a727edc0a7026d080602d82009d83105c7604fd981da04827ebc5e51b9e0e541be46438c3a190a4f6c14b029e2df20a3c14713d921ae2fc80d51df90c46188886a8deb176c308464181ca04221d5c30f0bb60d0c30e83ab0dea19027eac5e105853f4e1898fd18be60b4a7e7c49d1dc717847714fcd8bce184a7e5cbe50352349a6c0cd8104253f260a88163182d3f1e18a85f704420b5a18cc3190bda0b4a371c6e30d2d3f167e28c6702a6334a7e2c14502be323a7e1c09714f938b620a807e87bb053c594423b81ee0f743ba4119873a01ac0368f691c5a046411d82fe9f8317ac3d94fbf9b4236ac038469d83521ccc34e808c9f7b00cc163825904513cf625d8f3c9f7719242eb4fb7896a10947db417b897605fc0bd4fb99aee146a79fc1771e7d3ede29f851c82f70cc409d408782f6021a7dac54308693ece18b82d09f630cdc1314faf8092377a7d6c44f09453eae137807e8ecf09f43b34fa984da0aaa7d3cda10f5d3e9633988bc9f47006c2a883e4918f19bc33888c687af10641eb47b188321ec41eb4fa18cb224727cfc0331cb13e764678673122938ee2b3856d0b96387c71482f3098238ea6fec4231bf93e6e02883e49f3315242b34f978cb21834479468b8d16018a7cac263003a04f2700c3b71c013e4e0d781f29f2302ac0d581389f1f0b341144f8d84fe36fa305c60b0eae162c2c2824b0aaa08aa2d6c0910126067414485ac9f1718fc2c88df49f130c5c06a81229f0f0cc41334767852e021400980170ece024a7c2c04b1c5a38227c1c3ef008e119475183d49f030fd41e343d7808e0f5a7bfc53f08693df610182629ef7147c2ce4f7987ea0f227b7c0af088921367b7807e85bb06e43ad410d860e2132083c10d05ba041a771c3090c21016602c8ee29eef108c21284789eeb00ec1e74f73840608ba7b8c5370a563392229c43908a53c6602b842b07c521d618d83ba90e30bd4172812490df00d41e7486d88363d7a435c4970bbe184240ec3a10bc914462888706903311d478c847281a7034c063801e8f7739cc3d6c041079d))) (q (ReplayFast.packedGroup 6 0x3ff631f84dc815f12ec0bf80ae8c5718342328902895b09e47fe4119895a0462283c5070c5541160b289331b2e3d4a6fbc0351bed410e20c86590a5611942854fab80563eaa820cda112291bce296846512011a8e35186f29f4324746d087c28e5f18347d046bd8c1a23aa283c5070d7a1cba81fc9d10e353b5e1f68ed6a07b11947f68ea107a5046601a83fb023140ee2ab882aa07317343264fbb8aae3eea81bc0ed08ed40d61db8f469b03058c1608d8100fd40ce2198900838b10b40e2496392ca258c17f50318066404a444c65916a920ae444882b0af2222a63dc14b18f53d1e14b8f46a01328cc51a82fe983306b48044c13982605440b48c18939b27344e782fea05f1d4c2d440e981d20732095c0a3025540b628984729f7709cc2c887469ccb191c7dd4e0f84f609926e4c5c31b9113be2048e651c1e13ba807c183059a0de236ad00f0daa29d26eec457015203726cacddd02be05145494a799b2a2a340a58a78a0573c5c09e41cf84ae00cc10181cf1f3d40a62988d1aa04f37ec7f4c255049e0bfa6f1c1af065a378a7d8c2951f613e56219847e98d305cc6344e2580a20fe47f446d5a01e058c54f40af86623e5200ec4bb03160cc436a813d0c8e192400e80af1c4a09a270ac05107f23852799cf331a4d1b0625a81850d8140960c183b703f5408e31d8e18a04311942958659120d407e31d84dca03b025c55c4e498a7e392280dc16f01b5406604b8a9c9da308240748ed09d0f130479f411182223a1a80bc097155137766ee8aa48a13108425981a90a113b96018806d1dca01c280ac13d02720e640e85013856e0aec1145011852a0ecc155500f82ae057453c4f3d82fe3cf2806c15f02ae29fa805c27b07493e1e3178fd686270adc18943a59e7e10347c3435f8c720e941af500982e607ca803c6390b4532061428c80a00b163c801c2971cd937ee1db8dfaa0030a5c6884fff88ca241a7fece5f076e0a5c1554ffb883e19fa7fcc6370b453fde00d801700d53bf62fb8efc9feb1c8426d4ea980ea12cc7548ec487cf01441f34ff3851237aa7cfc2571f3d3fc6127829305553fbe2a284ee9fcb16447f0c6370b393f5e2c8859c979309cc13a8bc89fab007400b80e09fa7025c55e4fcb85123d1a7cdc5911f2718e40b18df49f1f058c03f4f8b85120aaa710c1b102e60cc47104f8383f603a40fb4381850a0e027b9c11500e1090623282409b8304546e0430b82d20c2a71ec15f1c2f18dc71e4a07897605fc27741198096385c08c8e0887d30fa45034eef8a7e3bba6f1c1751bc53db60c284f29ec705947b0c6371be90816102801e9ebf1664132431386260bfa0b8c1711c353d36080814f01753d166fc840082e3004c00a81ad02e23f827a0c0910032036c18981f28c0b1824302851a9e4b18fc0aa84d89de706b47b14ef1808e3b0210ac59104293ba635b8ee89d9b164420c867e9d5b164420c86d89b4f0abc07080dd062e369a2d1c5910b453a961b384ee9d3b02ac00f4e99843a0c541b882d084a3096412882fe9cf305dc09e4e7188ca141a730c0e905fd39761018e5c81f3044405280f89cbb09fc3564e33831e13b2165c03304b20b2a690c27f1a410fa621583e884d710b40e08e32826b04d41354e0b8962382a723c70b0b511b9e37387489c630b341bd400b801602fa705c14909a937ae1018dea9c0702ac09f4deb866209fc13142cb859608a235ac62b0286028c35a4507834212cc28340878506021a6f1c4bb027531a6198837c982312ec77846b38d6630440ab816518d130463598c11183130e60cd8c39032d071602981c49bab12c40a984d887030b340c183b70701373602a8e609b370a6c04a43e98c0e182402b83e8997f32fc0b48165183d32fe65f8163184936560a8816314e5361e1158f390542024a640c255190135ce15e82b902791b8e03f86e306b519560ba81ad1c621952696c7090a0934ae0538177007a0b340704d2784d23a941324d21807a0b347b94d1b8c1a129a688c42d03720252662c5630f613206163822a9873029c09f4be58bee0b4a5b1c1b31d592b2e0218ef29477182407a82fe9463060c3b681f28257052c0954a2b883a3972511c0e9024116de20c85b6861709d47c54233861608ca506c0791c8d274603c8e028a431d6c29049c18c3e3f5a1d5c677075526d620b8f828ea312cc3a849a98bb63752472c41b1ec1197e07d865e8bbf177c472430986123f524c3c41b1ed924ce2098e788ee3053c6f1436f86de3f4a2a9c03b0791122e2cb855285930c5c24542b58be637aa159c0ed0ee90abe3048dcc802300444d442418956141a0d5c0a715960edc0b78f3f066209ec2068fdb04d20de413381ab0036005c1648240855b149c28440698062385408a816f13fe1dc47c9401180ee0ab44998069130e025c04c895513a228c45118413006a0fec6f683c91f6a27fc2238a2b05e6107c51d8eaf16c628341de8011136a27047668a1880230ad415982af0052059400880be947701a44c3809712aa0fec6f68035008601240368a0d0dca2d8a518c069130e02644e8809712aa0fec4ee8a0d12660ab47da8a2b147600d44ff82f51bda0f2422a8d9d143211cc23283ed0c1a23624fbc1af076a07da4eec42307f2388a4e0c933055a05040a9816902be27044fb89d1014e2b2c08a8f451cae) (q (ReplayFast.packedGroup 6 0x10447894e7f8c1a18dc48d4e198a6218dc6ea4d118c6e386218dc53f096a0c6a290ce6b0c9906e629f84b5037234447db85211e6e3bba692c52d1a4939d610e83ac8c83123432042398472007a738c0cb1cfe0ea2313c6270cc11286232852b0941398e02082031cda09e47af85971c6739cc3dd85d70bf208ba704c3f5159937de7eb86690b09364e3ad809100a611da694c62d1a4d349625981a107da105c7388ea10e52001c7744cad8aae32b268fc411096201e467c48478b76211a68bc5d10b96131a679c5350a6e14bc6a54887882e33ca1efc2af003e0f7c07b8476910312d43b7845d084a38cc77785ef0c421932438c3f5086903a643880e890ff3b0c7a945198146053405d43b1885a06e40e28d110a86146423a83b0902b10fc21e813c8a33173425e90750a390ec628c851b097e41d21d6c3151fa10b6e1d882db0759204e40982dd0c6e344a409c6390c763532408c81110fe204c28188869023220440884fb1029220627e84ff1101345602883f7006a3acc03687b50dca0f9a037c03507ee01440374c3382be055c61948cb8ce2232a686c4111fc9330e2099044986f09ec80848f784f23fc21d5c3830755197e32f88f697c3029c78549b182ba26c20e4c273039104666fb811896bf12f477640f9809a03e2289c0f50a2503c60788ef48b5b10742d64ac788323c7a4fac40d1e1927ce313840e8d1b1a0434644af87de3bc216ec2dd198612bc563809d1d0a2d7a345c0270d1512be66189f513e604645f080350132364c5af42dd9a2a2f842578d0d07ea0b7475e44af9a2a2f846928ac7095e40044f744af9a2e109c61b8d1f0a4a12ba68acd25158e3a1468a4d259a2e27d44f9803507f60ac483389ff1a5227bc17a82f31d5e37f468684771a47119468ec3ed1da933d62fa846098fb12ec01f845d0d3236d40f48e74986f345c67a8c3718fa2f840c68d15812e2d7a63ecd1719ea30dc1f789f513e606345af809d18f933d61f780471d821c0c34780250202018c4fa89f3049a33d439d8b5f012e02745f08c7d9986151473180091a5231f429584b31ff1342e2928fac81b701c400a8ec9043a036a679c3ef1e6933061de8ecc97bf3c0c5d34b5d815239ca4f8c5d10ab927be4f889ef1c1233024f7c9ef13e33a145ae49ef93de27c41fa8ebc958b17442de846093e3349468589ef1e062b1469183d7211127be5ef89ef1a1634541f689f0986b36747938e7693df27bc61a8bdf1c2a41f24f7c02913de34740b28bdf1a2a113c7558d0b20fa27bc68e84131fd633cc691800904e618dc298905300fd3aae68a83ed17be27c604b8ac507a227bc68e83fb1bda3494691865100123e6431b856311d927be7558cc120fe2b141fd8d251a2a00d46f689dd1a1627c44f789ff00123efc1798eaf0c1a158c1f688eaa10f108c1fa8e22a0ff421c5ef907f1d5636c466050879d5633042a28f67210e30d40128d2507ea345468581010d16422672f8cf2a10f3aac6608545210b36d422e876f097237647b6508388ba420601f8f78a0ff025c5ae507d812e2b12799c2031e653aae7558b5d1c1302647048bde9d573c44562809b0ece2f7a704c09d1c113a4e07a813e9c730f8447d8eaa86370fd42118d7b081d07d60fa81f70636048a32ac4270ca938267818ac48a27144c7554015802a3a4a1ecc27f1c71012e704804b07b136660b28d99126541ee7d7877f8efe16ae2b18591083216aa83cc4b10a4a41de0d4886c9d9f0fb47675075873e198a839c015003201b27f6c39d0b3d3d060b28fba919719a433788ca8e9f1d3c2d44ebd9e32015c21383e50eb635fc07a8ebd048d13160488095002609143b68f4116c505e625d817909d90cd626283349d433b047508feca0e309d40b18746a0df00d46f683c90bea3dfa7f1c4c11fc541b6214906b80a20f94372806c9c6714fc71950698bae111622c8444a0cf0fec7da46c188ba1b0202dc01300b63abc1e5506587f63d2a7bfc5970ab93d2e2128f7e830f061c7a5506383821472830c5551ced3a8e3ad8f670a263c626eac4131ba921b620f84651d4621b282fc6130c3216f41738568a0bb05440b18b8ea0b700f4166822ea0b32d6c588814f16493d2617c8f488127024c1ce809084a300cc116831504a2395c74e50578bd618521e6c4470799406e15d82b904f2098a215c05708560f9273cc0311cf13c5e15c82bd035a05bc09b4e79856e0af408a901a9823198c28e49c982ea39e20e4c26f13e5019e82b81c880cb019c032801e93630ae482c816902a226c44e48c11136d0a0e1418dac9ae70bb417882b9057a04dc78b8d72a063095c8185059828205940a589c91cf226da135c4c104d537de0258df6a0af05fc73cc4bb1ae5037606e831701c122264448b4e866b029c19a8e789ffb05847fe4e31850a38c2803c41504ea401a82ac54f0ad102be13d80aea0a7365c26e50518cce3e642a8822ca09f0a5c805504d8cb240be8178700a09719643d74f2f9cd601041e785550ab216747268f2e9fbb011c7ee5049852e09ec198826286bf056416082710c720d7a7fcc41908ca3bc432c86ff0e56141267cc047083233e279ac3bd09561bf477846e788223fe2257c4ab095e26d21ebc56307e209342ab8f3507ad1a2e1f88047049a1a2c6ef435f86be1b9c2004de19bbe37842d0504782ce) (ReplayFast.packedGroup 6 0x18162e085d30aba0bbc17883cb07ea23e22dec5c105c618542de86050c3a09e4316c5d30b82173230ec2ed05e20bbc17190090b92174c2e090310aba40ec4ef46058b7a174c2e082570b9b157415845bd85c6170430a85c90ba60aec15b85bd0866181406285cd0ab9181615d82b90c0916f64ab82bb057216f4302c2a1054a098a2dec2bb056e16f412689df0b9b010477d45bd947a0b8c2e0861505da173c33185bd054e20a4418866f105d16f651e82ed0b9e198c2e086170b02193413d88290cf620ba2c0c61710d219b433b8679123915f617782ed05c60bc415c82bd027e14744b1898103421964297882488570fd421545738cd219ac44f45518dda0b6a1a2c2b9056e20dc1a2883a86870ae415b883905720adc1a18351106913f61fa86c889f7240c21988d8872318344a3436d88661efa1b0c09d012e2eda122c04f00d900e601c83b7062e00e41c882450bee00e41b683610546099e7bf826688f31acc23c8b2b162e050c59e44f38b8e118223cc4791ba62c3223cc15b02922c2a1eecc5113da326a1d1c3a3154a025c5df43a3813202745344245856200e418b83b7024908de11b8207048a098a1c8c2cd02410e2620f8ea885f70bec6e6436f86de054c0a78b1e86df2e040a58c5486b714c42928b8686b32c541ee8b70869720c42bf888c82ab19d4335880a810302040aa4349991e183464f4347892219d46a843199c8a27ba167c39303990a66337880c851f1fec3fe86690ffd08de103801e826f04dc11b8c1302ca31ea11bc13720b108d61298ee4841b09e47be42018aa20f9a0f8c4f31bb212e42764081810215dc2c187d681031f4c2bc87ec80730a8c0408039054e3df20aac7ef0fb215ec402411d819a047209bc13703e22c2c0aa8b1683e30534369413782c6304a068c66910ad031615f884881030c5c16985bd0b723ecc06680c501a20dbc18c8be500720a641898393072a0e4409b81f1055215a413680810402083445988011242248c49283470cd20022106c20d0af220f43ea883310ba217c30e8347046e169c147420d916a24a442d8803114e249c30e83470b4e08d414742018402002410685750ae21f6441f880f00fa04a4592420d841a15fc431866910c90836402886100fa08345a342bf857e15cc2c0857d10c10afe15f85770af6216a15fc8590b0624820f8c2a91f6603340628393026e0c5c16985bd01a20dbc18c8be50ad20ed41538081105607c415f82dd0aae32b45a3814518e50afe3ef85710fb90a6601c82a7054639547d98207071107c614c85710afe07c214cc8950fbe0d2c4394251905215fc442420184020d241ac87d10afe1f92100c201068e1f6c2bf8808840322dc2ba884083cf40ac09b4039871e0c5c01c82d30b7216ec30d8fb30626081c14980cd0402079c6d9840d054e0992100c317056e049472b838883e31f5c416835910c500e61c78875071e080c0f881e703da094406880c50532080423c8dcf059e13ec15f83130072260a15fc9ef10d607c40f385cd03da0d6c30d862500722dcc5bd82bf0a622e1a15fc7fd0c7e2e0a100c38f0c0a0afc1008312859f0a6443581f103ce09442e682cf01a207b418b838f08f2373c1d183131b92186c6d98e1b081a25fc4c1897d0a4a39b44b9825f10220d644c7864f1316196448f43a383ce09440f6820306b6186c13c87ce86b70bec16782b71b6618b426187cd0712175c112824909150a6643581f103ce09442e68115018a03440f68317040601ec36387cb0e96080415f829902d205447228db30f9a13f41c442bf93fa0d6c740861a8533094418b886b03e2079c08a85cd0f961d2c15f8ae3012e0a645fe435b93fa3ee215fc413062e21ac0f881e703da094408a86c70f961d2c17d832507460afc15b87f506b61b8c3708003004636147538a951dce36ca3fac31703e2079c0f68251022a1f2c3a5820304da1f346d9861b0f9f0a4c7af47cd881a0e241228dbe8e970e3c1898dc90c0a253430d80970e96267a3e5c6c710d607c40f382510b9a04540f6838f040613d423c8dcf09f605a40a887cb0626252c4df8db3081201f4408825f012a025c4ce47cb89f605440b4838909fa01f440844fd859e0adc11282fb00aa092427e862d1b662a4c36ec097175913f630d8db309163ae223cc25103da079c1c7860908f20c4a27dc4fb09fa1fd428187fe89fb13fc27e87f889f71f343e584fb0f9d1b1e43581f103ce09442e68115018a03440f6838f040635dc4f786c712862b0c56083130a4a080414c8479157e298c232882101160e24122889c8d8f07c40f3825110d617341c783170d8e27ac14c809717b91b1e0f881e704a235dc4f786c70a4a1b726bbc42513fa186c6bb862d0a391b760f3838f0db91b1e0f3838f0d8e1b764f483130532025c5ed46c790d607c40f382510b9a1d5c00482dd0ca239fa34cc60d12350a6602a8299011d173634c8f6d0c4a186a128c27904a10f6e1ed847484a30e3c18b82d50b7616e430d85f704060adc128812288f30344062820108f217342208db30c350e260688fde847308f411c4329870a39c2147c389051e0ca436e86c69ca300942278f4c90370fb430688f089f3158c1f685b711ba13e440d40db87a2158c23283ed0ada40dc46b401580e2005472880da9a2b41b468a4eb387ea3de427284349d57)))) (q (q (ReplayFast.packedGroup 6 0x39bc64a8c971906185e2c886058cb210742e7c563205e3f721eece6b0082392c1e4855908aa39341ee41b7812e06da1eece651fdd06de08083b102ae052c02a8163016605040db85cf07b9174e306852b0949173e2a285cf05ba31fc1eb8e5f18e5173e02f83b71c023e0c2e6c123063e3d1a1eec54500be2e9c1db81fb03ee3e0c5d981230d16379c5d28fb51c920f0c64041b7836e421c5d441b78a8a06e47378c77191632346438e01076e183429586591b4207dc48e81b70bc90ec60b2814b00f602cc0ab805507ba327464785910dba0fcc64f8e6f0762321464c80471d82105c2b1904c8b93247448f8677119916f66228153182d169617482e503a1047618b811c8afb15f443c866910ed15f6338866d112915d621183f920d51486202859c89f312ac31b8eda893717cc16a408f9de606b400c808e88af12ac20e8f2885db12ac176442b81fe129a1e3c0a31ca105f60be8dae80d70b741e38ac100d63c445ac406b878e2b0468c859107f60ac401a83c9078a34241de8f0317b61084223807713d2279c20a842b13fe419c1da89ef0012196422b806b1f32211c2b186611bb224644688679125d115e29185451a26204c79d442b878e2b04781845717b50f1e2158bdb093633c439d8b591cbe0f1a24dc42b17b639bc6848d1907ae0b72215c0971d0a2d621e3c09d1979073e22383c680d73fac684806b04ae00cc4f489e7013232f413c81cf05560a2414a82dd13fe0fac83d406b80d6045422b406b87a2115c21583fb056237cc035823d0ad6419c4f782b104ae211c6dd8d19001219842b18659102624ba22bc099197910ae08a83fb00e10f1601a8d14814b0b3401f8fd501c2416c35680a9014a39cc7f483b3065e0de2199c59906660f621c8c0a9007a063c166845701c10dee1bd880b0ce61fea1bdc6710cf61ffa1a2c09303990d0e295862a832b039c0904055832a319402a8c6118da0d0c5448f03174601241a28b21082a09cc1588c6f0aaa319c1a5c59107da37821a2c3431e222a221a1c19518ca01546308c6d07ae31ba0cac42306862c8401b83f5086a154c6d68daf050e13940ca434386862a241fc8343151201547aa4343812e39bc5d1405598de1cec590805518ca3fac54483f51c96375c2158d9f0bf9015663685910e762c8420a89b9136e0f4420c8563068a09e41a18ba31e062a247ee83f10f621bec380828900821d043a986811afe025482885a900aa0d2c6388c631bee19642aa8c6b19023bda1a1c34504f2158c1e8873b164226e44db804120a20d2c631820306560d0c1fd8d8b1f7a395a1a5c73b164231b419e827518e218e444886510c4214821a2c2790e762c842138041084a072c5d18c6b07a231b420a9051085e10c427c8c668687025c54442f1849a32da176c0771ff50b8e1ce8e96857f0e74730406b806201aa07bc0f709350af60738038857710ec40c42b986d63c52128c52b04a109f62c884210e1909461f78ff88393072404c8097127d07264c9809d1271031614b901a80cf094413685d30b9e170417682e305760bc415c82b70b92198c30a8343057e082c2ae81c9130a26244c682bd04fa098c134896705420a8c14b840b081a03141bd84330c96019c2be41c984a20afc17182ed04da0bbc15d82f1057209cc0e4826304fa0a5c4e6809913450afe128826d05760ae415f834b13b50afe128826d068a0afc13e834305760ae413182a1052e0e444cb896b0132270a1a2c25104da0aec15c834b06890e4615d82b7008208a21a2c34304a209b415d82b9056e0af41bd82a304c50d0e128826d1b590af615e827304ea275215ec96b04e225ba13ec3b704f909461e285c904a210ac15e425185c6170430a82ed0b9e198c1a1825105ba28dc2e483c51e0625442de85d307e2158c1a282a7054a0a142ae89db018a0934219861710ca19c4430434590f6224c44784330cde220a1a1c251078a3c0c4a882ef05da0b8c178833d06861cec4c2809d1cbe27321a1c33d04a20f1478189510b7a174c17782e3072215bc15e82bf04ba276c1268563068620b443182a706890e4619e83c505720adc2fe82a3053a169415fc5cf0b82193215ec251141109f62e785c105720adc1bd83790316192a128c25104fa0bb42e78663078a094414e85fd054a17242de85911e060adc15e82bf12ea2514507802307220a144f286391f260c2c6fa89b3140a1a1c4d843918ba617042ae89d70aae093430e88590b4e217a15fc251053a0f146bf804305c6170430a82a5054e17242de85911e06174c20c85630aea157406282bf0866377c38087530b52158c2e6855707ae24841c8895c8b9b27844ec860d1f3915d613c82518ba6170415d82b904a215741a5c0410c09094617185c10c2a0f1421385c91e060bbc15b8d8704ba0d2c128903b13c10d2e445882f0aea223a128c3c51e060bbc1718427056e361c12e82ed0b9e198c1a583c51e060bbc1718427056e361c12e85c10c2a172433785cd018a10cc12845cd85c6170430a882a878b174c2e083c50c5a40c42e6464f913222ac33888a88c5b09e431683c48c3b0b8c2e086151066229c2bc88a4878b0f1402082bb057209e4302d0130542098a1e2c2ef05c609742e085d30aba18542e485bd0c0a031401f82e30baa0bc421983f5078a11d4091847f142a27644a383d71401) (q (ReplayFast.packedGroup 6 0xb6a0edc1bb0cf63f3c0ef876b1ba20b6a0ddc67b061e0cf41a6834f06a20cfc43e87f111ea22c412f884b1136207c0ed81bb0ed637443a5421789d221120ddcfcf0bbe3b8c3d788d3090a033c27485f10e1905b62ef857f11a623a411282c882d7121409188db00da014415940b7917e0754152887d1b5623cc18780b711c619ec0b688ad02d61fc40fd81f706a60b6c37787650bbe234c16480d50442085c10f88e90bba184424285710c82236c4778d7903760aba0b6c67b061e17841a682db0dde1b3c3b28303058a177c7e7861111d202cc46987af090a236c6de83c5056505ae6d588f3117e02dc471867b054a21f40ea816b056a033447a8fc706aa23a4004859b06ce0eac458416b9b5623cc45f80b711c619ec18782a510fa07543d781f9093a04a416d80090dde0dd43b286f511e904a61aa87cd11e902de6d588f3054a21f445f81d5016e23a409481ef03ca1ebc40f816b067a0d341a08355115a22c447a862509ce17cc329416b81c60e1c18783a70dde1b3c3588303115a0c54084816b135223d41ba849a82d7125c46985f909ca1232084c0b301ae042424b88d2825304a445f8dab11e60c3c152887d03aa1fc41a9807d06120d4c10586f10d8a09da094cdab11e602dc47485dd054a21f445f81d5075a22b409485f90be6234c47a867706aa166c16d86ef0dda1d9439c83110c8a1ebc268877e82530eb445683151b5623cc152887d117e075416982d7067a02cc0c187f100fa04a4458836911ea19dc16d86ef0dda1ac435f851302da13444694129854a21f41d688ad062a0b4c16b81830fe201f4059833d1b5623cc05b88e9117e0c3c0ea8383074e1bbc37686b10d7e144c0b588d30252207c0f487af092e041c2b8805f11de08fc12e43ad816e23a445f8dab11e60c3c152887d03aa0d3418186cd0dda0c261d383850542226a05bc8bf1b5623cc18782a510fa07541d687d10dde1b3c184854b115a178416280b3016e07bc0f287af103e1ddc46985f509ca2b1424689a91e0223d205bc8bf1b5623cc152887d075a1f44377854b115a178418786cf058a02cc18487f1016e234c2fa855d0a8a2b12320c31f01ce0194091454b9b5623cc45f82a50a95144e45f830f03aa0b243d781f30c82144c46d454b90fa0eb43e886ef0d9e0c242fb855d0a9615347ac43098416088418488ac8fa3075416d867711ea17bc2a2830f05b60e9c33b838311ea371c45843ad86aa0eb447a47cf8c4a22c23e6c34106a622c43f887cb82660e6415c43ad867a0d34456822107591dfe0f787f08ebb0dcc73a474b870a0eba00ac03100291236246870d88c210ec46d43a9870a0ea2371c57f11e51b862988b328b7b27cc331435986b2052c2de4039821e00e236ec15b02c22c42369c7051c5d1b1e29a901e8d0f011c08080628cd700d41e4462b881210d2265c65911e512e604e8054837310cc1e540a5829629cc0a084b90c562a4c0b48a8d03722a2c31580a4837305040a58a73097218ac5498169151a2a5c0dc803f0826132c223866b0a8610cc54d8a95079618dc27c85551e8919ae54b8141029629cc25c862b15261a1c0a58a730996117c1058141097218ac5498a97152200fc33583cb085e155c36389130d931884325466b95220f0c7da8a99108e3c9c54d8a950cc219aa265c20b0282052c53984b90c562a4c0b48a8d152e06e4548803f082601d41e48f791cee10cc5478555108e1a1c200873f0d8e376c26546c78a622a6a265c3bd11fa132c7668a988d0f18dc54d462b80ea15143158a8b08ba420c3608a8f152a2a5c1de8417082a09cc7968591153118ae49d893d0a8a18763b78db51cd61d7225cc14b02823654539805508ba37cc01f90831c922a3c5488a951b4e11942968a9b036e1834219890287bb1dbc1c88e72869312e431084f0814b24f449d83b7050a0e0480780a50c4a117c32541b9927a24ec1368273151634841998e7308b202920dbcd9d1e4e0f3a0a5c1b702ae052c02a8165016601ec0a081b9026e2a4c1db861d03f6046c1fd86190692419c1ee461d82ca06e40a5815700aa06dc549854307f63efc1a483dd9932323c4df89bd056200d44ff857505ea321423b846507da23620dcc1b902ae052c02a81b702c605040338a910a8a3c0c4dd8c79076e3804158906707f600d40fb83dd079227fc7f6884708b611541cc8e1f0bad06e60ab814b00aa15140db80b30282187453c862b14ba06e454a8e6f1c022a6454d8a8f076240dc29584650c8f158c480462b816602243158de50a8a0edc70081f71f06379c091462b8112151432383b71c0207dc7c18123210e0b946f38663096a109472482b30a2d18760ab814b00aa27742a2816320ca18ac30e8f0317be2ebc5d48e0108ca0fb42b182b107f640dc33acf9911ad187e3bf8ed68c3b0ac42aa81410296055c02a90650c5615141fd8e2308123fbc4ee8fbf0c3e19d430e841500fa19ba33acc870cd63232337c049069518ae0ab814b00aa058c4ee854518fe322c6518e0107da11941fd811b206e186446c860d195518760ab814b00aa058c30e862b05ba329c4ee8c890a8a3804158906707f63e6465090371a4519ae295872e8c5b183448e462b829606dc54b461d8296324a250c60d09410ec62b68da3049235fa0dbc157029601541d881b7012e2eac64981b91922) (ReplayFast.packedGroup 6 0x2c4c0a78b268107020c14c88cb1f490a6647188e10cd2237a115c7571b5608aa0ddc36f03762cca147c8a10ae6228a068c86901a2214a0aac28f02aa0a6440442238b92232c48d866d1191016612a80590445139e42188550cda215a268ca751e7e2a7a267ce7b16bd133638484630a090d161a280908223044417f448b8062122a07cc0311ed203e2256ce5709150b1629982c4889b05a40a98ba68893113422486e884b318343fb400b858205ac12c800b0d2912760a5905d1725126e20984b102a62132088c0310221077e0d181de893303dc23b44978662066a249c87f11c912362988dd48917029c00f44819db23a6a215c48b1cf50816053806700820a14166842b040a156479c446982a60292229c3b704060a5c19584ad11ee383c12a840b16c5111612b8dfa8873090c2b7442b866a39ec69543dd81e211fa1a4c45d06920f72201c203066634845ae801e87c712c479243e1829212c410e43ad888211c21d5c44f08550ea655d8f0317a90e9e5f98f0315b10e8656f8f0317f10e56051814d017d0e1e5e88f03156d04b6096819d0a350e160b49022870718fc00442e385c603dc07c43718c7e14841b8437785b21f8a1bacbcd1e062aca1b9c4b5085a103a09fc0f1027d0dc631f8e0c86d3147451d851682c30584363436580f23c72054c0a908890d76196813e86af054c02a43558a2a0c321a9c09500a60e840e643518aae0d2a108c4b320ed003e007840306ba08421a7cd2904d10d3638f86ab00050d1e1398271166d0d0625b84551edd0cfe0b486d6867b029c01f801e865305bc7ed423f847e15aa005c6ab00150c567458dec862300dc5b8430f8bea38da124ce251bfa0ac413f86e50f6a01ba060c9030ce2241a05ec0bd0182232424188c48183126424488c0817b22f445d84851171000e06080030179090e1218249003d0c3672189f30cc90c26216815c860f00a40a5807e86070ef42558e6682db12d40b640b7856202dc13f42df882a3b7a02dc42307ea0f8c02d83e085b7011c1f884ab158d0b5e724842502b90b561bb865085a706c428e42d1967a18fc59b42c58956068c4364259805a0962161c40d1bdd08e613a82388097012c7c242b7882213e215ac4111a210ace1fd8e088097012c7b342218052088213fc3fb0cd509de1ca8dc284bf0fb481e425984de360200ec9c9003908e60148f92846700a47b1422988263662113c15b1dc108962088ffc844309d47cd421f882238f210ec4111c2d086e1de8eac80d339e403441e181362d020efc1a900a907762f9862506d219320edc3a11b85075e7628f0711c906ee0a58c1c82db00d425e8ded19ea0f220b5c1631f55057625a845b08aa1b4a0acc5bf207104a62a08dc0820f11cc7f1847481c7041c071815d02c2056458b410d88323692085c0cf1ae90426101827f1f79041e65f80e3161a059c59e40e584b200cc0388d8d062e08a2071c0e318661b745ad40e3997e2cda06cc04d1d390336260842d20c502d66d085ed115a17ac46987af016a179c47a85d90b7e0c7445f830d0d961b44388870f01b2033430c40d983aa077c0eb88e301b2207a066c2e90bda22b42f588d30bce23d418686d10e621a142df80cd11b611cc27a80e3103e032c4718493099a19e429d40e38bda22b42f588d30bce23d418686cd0dda0d441838387074d036606588db090210e4072846908a613d42648546819b1204072810c819703d481640b7958a3a22041c8f3117e06ec45680cb062e036443e80b7067a020c474810711ea0d5c3f880cd1d32038a083c317067a020c474875d01c715fc42740b781b221f40dd88ad01960c5c47980b70eba0dcc42780830afe23a205bc0d910fa23cc0dd88ad016e1d8c39c88bf11c619ec47a85db00120d941b888b10fe2133c32140d9819623cc0dd88ad016e1dac6e887610db622fc471867b01b2041c47a800901c61fc41b388b107063712083c0d9056a1fc4071c1dd05b503661aa835311ea0ad43f840cb8196213c47188bf0f5e077c479849d037622b405b876b1ba21da4342867b061e0ebc16f810a8197238c45f87af03be23cc0dd88ad016e1dac6e887690d0a19ec18a80cb043a21f416d830f067a0d541a9812911ea1fc440f85f301c6042416a40cb837622b418a88e3117e1ebc0ef88f3093a02dc3b58dd10cf60b6c19e82d105a63f442fc88f511a613341a38f6d19b502de45f88e30cf60c3c2ef88d3016e1ebc24e81df0c22176c2ee88f511d2032c4278fc7062a088405980c901b23f4411c833d04ba017c0838dcb05b5032e18786110bba23a42ed88f50b6a16cc2fc82b70bf615e447786071b3e152444d8f01070a08cc11283af01ca21f437588db0db610ec06587cf0bad02de45f830f11c619ec2ef88d3062e0b2443580d5016e213c2bf816d11d221f410d822701ce05ac2bf88e9067a0c3c30885b30bb615e447a88ef06d2367c4588329113502de45f830f0cf6177c46980d51f8e23a42ee8611090a02dc46d41bb91e622fc471867b061e07840dd85df11a506ee47988e3117e19ec0f08ee3090a236c0ed87af03761784187821f109e02dc05980cf058a1fc436681dd0aa102de18f80ed016e048210fc8f30bc20c3c371857911d223bc2fa85491b3e226c1d486ef0d9e0b0c105855c83c322fc471876b1ba223cc0dd867b03c2))) (q (ReplayFast.packedGroup 6 0x3d3c57e897716ca019c0508df308ba1b043b7861d149a0fac0d78b49008a1864238802716de197c0dac60d0a7904a60c48067014215140c68129160a2584520861d0cf504a60c682e10ac6261c3808681030a151422e86c10ede31f42aa8589049607c41db8e0103ee30dc2cf40a1831206140c680a1025206d413b8de4851b2bfc1f6906504c21194581426184fe0fec15885870ce9062613081891d0a0a32122c73b07f60912146cb0116fa2dc45b38b7b1dae1c0437f87530e5614e45c0418984c20624742828d149a2dac57e8b39008a15145268b651626040470883f316d22dbc32c852b0c1a14f45a48041036e247446f842f0a4114f6126855700c61a342c6428d851a2d045238b3f0b220f8c32c8b448a731644821808b14550a3614682e187e20fb4527428d851a293c5ba8b730b220f8c32c8b78851b0a345828b1b170629547d7810108ca1bfc38b85d317150a362c8828d14822c0c15ec3e30cb22c22146c5910ac6151420c85b51f5e0a2438087030ea61a0434785a9051a010410182790c16126482882bd0cb218344c18915121207bc23d845511fd0af613c820314b22c7c5c380250202119412587b905560af470e428d851619642f98a52851729641eb8b548313098478880a187f60ac47cc80a116ca2ce45b485451f7e2dbc32c852b0c1a237c48a891d0af619844298257108d02861588f9904fe161c1fd80a11676348c59f40a185623e6402f80a10d4a1cd4350854503120fec13f8455056200d403383ed0ac625f457f8b7313fe0ed47df8b790cb20a540f78e89108e387c33083990c9e022c413418985623e6413f858707f6158c46b88dd0c023efc4758485031214f457f89790a72183c83d828b051a119c170426184c23a142a9842514a22c0459e8b1716fa2dc45b38fdd07ae16d42a185910e062d3414483e30e0a1a3c736820d0cae0094206851d049606c46fd833a8aa73c448338b3c84c312d483284250aa61a141308dac8d0b154c1448f4b07d6019c3428671168241ec57c455380ce3a142a986858ce22ce22a9c4b50a7e109470286711682291c2c883d707c62cd432b82d702ba08347db87cb1ddd06d629f8425096a3edc28b81b50eea11d42a981591ddd19ee1eb8afa8ce312d429f84251c0a1c1416b815d081e0b0c0c58eef02b211d417a81b50b7a3eda245cfa30915062666b8b7503123532284c4b30a111126227904687ef095c0198f9f04f23bf470e434988921de20c7c18f06910f9e0a08be1028d089622782c101fe089215dcec705b2116c4374201803a052c7dd40ed87ee00d410083e71fb203b4173856905750f9e1f386711d5d0f161e289f884033e8c78d82008ce30b9c0ca466b8c520c3a067c03f019e0f22329c15302ca194c0524669888e4182332c4c1081d03f607e8105020230aa07ecc4b01fa3362262ce0502b90ca60d683291d6e05bc19b8409098905160a280a48ca727f453d431783160edc7008f83062e048a284c0770b223afc28446459ebe083430d82aa8c87073407a8f188c7b0a6c75a455383161b0a229c4531cbd125622a8f2e817f09d42a940b9814600b4160814d0e661ae435580bf092a02e200ec3b7003917ce58c8b4f0be62dca319c079158d17ce080868a880f06b479042af855e3a4c23943d384e609d467b401d84f600720bcc45d02f104b61398932800f0ef425880750b22101c35d821b0e9a1bec2b18ac707a616a400384630cae04b2221c4c9201a059453a41df83be110a2eec173076e09ec1988c6906f217cc32585990bb916be04585ae8c5310a4382462788b211ca308c5cb1d190ce6053803f067239ec06e460988760b0a196c45916bd0166101832b04f6348419686ad003201621c1c6370705181e3068b448bf7092c6fd45ed9faa416a267c24d1d210d362ac84cf1ce508960ad834d044917ae6e2863d0c661b7a15dc3f700a20f9c15d89f8891b18ec24645e788ba3db2005c02900151786696871a8bbf0b040b180b88bbb3d0c19c45db89622cb22ecc60d16e9175e3068d088b9f059431b893304661a5c2028ff48b9312c4563434f8c7e0ef425883650cfe1bec38d834e8b6b0fb483d45b3836216960b981f68b3712c42558c868aff3e642b38ac5079d15e6381869f011915ce20888868ad709cc66143c5878a084a2a9c0291f1d110e52f81a114b9110620b86fd095d04f62208443027913ce2dc84f289033c146c9440389020f1a196c04108050986130840e848b00d42a98ac5062906be2df89f0827706bc196813a847f15ac11f82448abb0f1c77c8f528aa30b04457454b8b4a288a005c163001514ee06a8194879b15541e6448f824e0c3a1a7c34f091e136a25ecef909b5053e0a784bd1639053e0a58b7f029e2cc2290c6270cc218a4207451b8e9e141228ac71d0ef913e602b85ac827705cc09d44bd98a6054c60d4299853213e40a58c3c86ab10241aa43ab8a660eaa19fc411067d0f8e20c85ce84573674115438588260e121a7c41107c50c3e304830e85f710341a7402587de0092177c2ef05f502b625e80ac8a270104719446d9b4638ea012c0250d0d0f161e183c484fb01dc13e42fb85f20bea133cf7d04cd07be80d8e6283a707bc03840ef81de074a056c0ad08d913e614c815302963052036c03300da039472b436f82a2058c60a429996ce) (q (ReplayFast.packedGroup 6 0x1bec38186930d3e023409d414d812e2adc0c08abc827704ec0a6408d84f602320a6c09714ed04ee04b8ab9155e02fe20a80be811b15140c583b71c0207dc7c18123033a0c7c7c5808c81731be40a140b1817202c401a817f0976019c09d83fb0562419418a854d01b237c400c9014827712ec09d40b1817202c426480a107ca3d5c0a68c1f18523084137837e829b3d5c01a83fb056209fc83283150aaa3e642c3854d01b237c402180db068e3eec20a8163069632ea06dcccd1a46339205cc0b10992028405c80671eae036c0a68c2118520aee024841504e60d420a6c05502963eec666906507da075c67240db83160edc01a854507f60ac40d781f7062a41bc1ce854d1c1d02e605880670992028406d819107f60ac413f806f057641947cc858700aa05340a58fbb01720b720a6cc211a46309a05cc1511f760b0467280b90fc1036e4ee854507f60ac413f906507ba3efc223858709d2050424381ed035e211c1798661017a002407d814d18b2036c621414d80563eec654814d1ad50dfe20a85570cdd02c603384c9014211cc05884bb07ca04ee09d81af806a0fec18a85c513fd02c61bf83b7031615147008f8303ee277401a83fb0562419418a823f035e36742cf854d01620bcc0328081029630b406d8c3088e700d41fd82b104fe01bc832823f195e32d42c38d2287cb05d41ee437f86fe0f762a283fb056218ac7f78dd90b963c021bfc9dd0a8a00d41fd82b104fe41947df845509d211c42438315108e07b42e2866113fe02f41798d0701b633f21b5c2751c590c6e742802c83a3041407f8a5a823b15e40a1402d805a04745808b71014207447f582b116ce1554075860d17010af630680ea823b00b4580811d0141077621183e51c72004c7bc411d823a074604d8a50823b2d345be855716e22e0430680eb1eae2d9a075c3ed01d6050a016c0a1005a04740ee8b03160a074415e832315f90af652085910579077608e81d103aa0c6c0ee435f8a6e346a0eecaff12be02b208ec11d03ba0c8e21183f51c96010402d8f790ab210ec23982f90ad223ea0eec31b023b074414681d1023a3d2c13c820303aa39ac72580411be60f240338499023e11540ec848709be10c42078e27013624da0ecc7570bd2387208ec06703a20a340e881d5023a01041018499086601040ec81b70542080c13c80411cb238741e1847f01ce3b720ecc20304f239ac1068e6d1ebe10340ec81dd078613ac276836b0c990776020876f0f5a08bc75881dd1d49076613c80411cb238741e181dd09d504760e881d5015b14fc21284b51c0a0104735827904061b4c0ae82d7015a1eb477781d9052a0a4c7f4805d1c3a007c3ab811d07b907662128705041a0dac6ec41d184ae00cc0ea83fb1c26032e0388d8d032a04241fb402d814200b40e88afb160a2bfc520810506462c0c296835f049a0fcc2ab81d507ea420c02d811f01961e7c0ec82a90f450d7e52083d715f90c8e52083d706362bf20e8c28d03a20c8c04d8a551492155c0ea908300b6047c52180ff14a62964383860d0cb21f246ce87c481971e6c3d487a7035e032a19bc7a51e0a1e6a191c31b03a30744146c09b149d07460e882f5051904fe1cd813e85eb0fb41f98a4c851b127c1468a4d16d62dbc08281b5804e06d2146c09b04ef295452c8ddf0aae183407541d181362922016c0a1005a07540378afd0ac60a32016ce13005903ae38086811ca500b6050802d01d5050e1f68fae81d72c540ea80eb00de2d92075cb4b16ea03ac035827b07f600d4832906f062a2dcc10482691c1e0cc41448b2902861a72075c55706be2de2016c0a103aa03ac0e8806f04f62c4c07f8b49005a0fec01a827f20ca41bc18a844716d2082413483310d6a2c9a0e8c3d107f600d413f82b120ca41bc18a823f0b0e0824707828903a103ae05080eb03aa01bc5b58b4916262d5c2ab835f16dd03ae05083d103aa0fec01a827f056241948378315047e161c07581d19a4605ee2da8b8281d708242e283d10b0e019c144808b04ca387c0bd84bb01b20cdc6f8825303a2006472b807102720c8c27283ed01d505ee30882f505ca04847f34111840609e416580af052a0a4c08840af840609e432240ab84f60cc40bf817b015e3cf41bf837d07260a4c0558312817b020c11180bd090619e4339890e83b712cc128418d8a8a3fbc0ed827703ed0536051814d031a1462109c01d1bcd063676c87328313150425a81751f2206c40fa40ed87e20fb4551406f9bfa384c4fc82130dca1524076806e814302840c4848f031a108c02d803f07ea3de47da8fa307be38e2247c18921060282170d06704910626050806703120b8427e805b00763de4188cac5091d0b860508189167a2c5c5b8805b07ea3ed45bd82490e0e2e0432c8a510c1a0fcc0808fa711e506260c4842300763acc6d74189a10e2d1459d8b0d00b60fd47a583c5167e1c1c523811f0cb20fcc08087ae8253148448e40a183120284094818d806e2cf20c0c3ed0092377c37f872b0e021d4c2b184210cb216bc8214129814206240c08b6706220fb458080491bbe1c04340856316fa2e043068e530b1615542ab824b169a00fc72c40a1831206340508b4115f22ce44b48b3b0b6a0a247098a4707ae2cd422e803f03de080c25b8ebb11021262050c189031a04a45b581850a8a) (ReplayFast.packedGroup 6 0x58c013808d01d609bc1d182bd05e60fd402d9017082600ac21282730aae0c2c76f80970e9210d434d850d126638b42688d9485e7025c55042bd82861bec3a08097155209cc2ab82de84df4064075c26f056215541fd83c5016e211c7cc8ddb186a0af40758ccd19a209cc306863711e224ac44a857b054a219a075c14301d61bec306874119da09cc16f42bd99920af4671426f856215541e28caf01d6183465c4163804e00b459a826f148e2d0412683f30aae058c5a2426f878a0ac459c85550c0e03aa0ffc0f70c4d05ae01f827c825b196442b400f800a003a058c4b1078e3be42694027804e019c04680b1025905365698ad702d62b4209dcdf91a1902c613781ff0276053405842d38db21df433e40b1812e30d401f82d308660f241e5845f1d12211c2a486610c9607740588ad315a2183431b865912610b4e16983cb086a211c211866101622b44298872e85a70fd421780b115a214c430686590251053609d803f186a05341e5855504870f44075860d012e02c20a6c3eb086605341e8856305a6029c04b80b10a62183448a82430ad902c657784ab016109de25585b6827727f42a18fb507d60fd413b813b00560c9c04b865305e62b4a13bc2d304ed0bce2c882731ec10b4e01584130286158c37d87010d261a0404b846900fe09cc0508af284ef104c21080971572001c545426f83fe09bc01f827704fb108c1fa8f7907961d5471c426f9f6a0fd413b412d84fa02dc09683eb1f6a0b4c1f5842107da0fcc179842300b610d4231852305f20d1c5418a8104e6196413786e6868f104c0b2844f1f762bac25586590bc23a3a17cca871e822bca179c2f9064d0b4e1f98fd3203a29dc55b85310c1a18dc0b28659056a145433e412d85a60fd402d8fb50e0e07742af905f05e6025c209834704e6155c76f87430e921c9c34d85850c1a04b21a3caf31f2e2baa179cfd30c1a23cc04b8659156d0b4e169834705e60c9c04b82f995a60be453d4347829a04ea169c5431f6a0b4c179809715a6194c7dd8a7a864f025c56b42f98b2209cc11942f38286158c37d87010d261d043408097025a028449986e7150504b6543812d15e50b4e169856302750b4e7e9860d0a620b047e6905f122e18dc80e42c1922a159c2b685d1158a0be47a483db08fd0aee0b2849284fb02dc13e42af87e60fb4567427d84ee0fd402d8fb50e0e077482f828b04fa025c53f8ae515c62ba411082730cb21834561827b112d0a2e04b8ae31f2e2ba213ec3f3156909de13b8097159e0aec5724277812e2ad2045cacf20f62b92013c067011a009c045802c84df12ac39f87450e121c84282847d056d058e3068276811700fc0ff808b07ea3de47da83cb1d1215240ee408b8116058a0b5c16b1a1908c625584af04a21bec5c584110435022e24f807705ea022c10084ab04de0934118860d04a22dac2ab82779b523432137ca55149a1044563420194a62da41eb8b828117127c2a18425186a080412682310c1a14c44298db70cce0a8448a889f0b4e022c48e882306aa16f2118cb8b05162dba100c2f504ee29320ffc03f022a385483383fb04fe41bc0d783151f7e161c17b81fd890e01a468b81f18862103a0d3cb6f1a462e1a013c08d004d06965b78887170d04fe7ae813f0a39009e0168163016e01dc0d2842307ea016c7da84350e0e148c0ee855f20be009c1f98a4314aa2964529844f08221644031c60d0c6e19643c38456804f069c022802717062e2c2ec84ca804f09340138557099e1cdc39e87410d1e34340318101163d069e52c8f9714a5069617a849f034a29345b58b131c22040429e860d16dd069624f82f502861c0c3478277049a0f5c0128b1a8313050c0c0c4650dfe1c5c685416396a2058c524818900ee0fcc0c08b49007e06942238f788303164420880770b6e221c0c04189961e113c0b18a4916a201dc1f9818916920696211859108220fd402d8fb5086a1c1c5aa8b4f1112148c3c0863708ad06262c8841100ee16dc1f18887095212c432b85f31646150c21282d2830312c45a789fd164505ae6fc82b682c72d447ab85910822108403b8b4900920fb41819067169d04f62108077077a1bf40a1413197ca038208ecd97020713741ff84d681731644208844f08420f1c25886a70d561abc13e8a0d13a21c7c1e083bf071617ac26d40a18c1a3a7a046c08d017213240508097099202843b78e132106155454e8aa915421054139866e817302342a2818508ba1dbc7098c7d0d8207c41db902503ee167c6db8c3681632bcc56b84150b6d028e22a8e26811b02c404680a30992028405c809714e902e604b8a83210e105413985570cde29ea051c0b1011a132405080a30172019c04b8941155209cc2ab8fbb05be05040a5873f09761be40a18aa106620b5c02d813d055d02e604b8aa90daa3eea051c545210e025c051818b076e38047c181f702463d247b2819d05d608045698fcb0239028e05c82dd15a6254c4a7816305820ef402481430df61c0c34986a90d6e05ac1ff80a3152e12ec0ba8f9103123cac23b8aeb08b611941bb40a38582058c015807701463a541ca81310d0606040d381a50896114419381fd03fe040c11840b984e6155c7dd82df02c61cfc05c8abe830300ac2ef408d89920284046836115390236843808d0277025c558408d8286))))) (q (q (q (ReplayFast.packedGroup 6 0x6260ad85910c6e3aac391871f0a3e1aac373859d041e000a0bdc089063505ae312864b0be217bc2f6407d80fa1b9a0b1c32507b1009674281d5011200920a6c049158d045e1de8440821f0f9c07141099e2e0ca2079c4170481003e1fe800e81e30fd40ee40c5818a114a064c5c1019103be1038ed281cf0b9c17740e188220dc2069c42b0f5900e625a84c4804b00940138067007103262dc85bf0b76117c3dd408b8ac6245202ecf271b3a1eb201cc05d0082022c07580c901ae0c8c01c80bb0aaa111c070408b840609e402e804101160c8c24c80b901a61eb41e481d901ce06247ca40d381720c8c22380d30aaa038604b82430299034e020820304f2392c72c816b01de08ba05cc04107f60ac4084827e8117080c13c805d099201042108543084a419c7da80630e0a0fac0d3817b04560edc195866301161eb46ed80c3012e02e2061c531044502e62098af315ae001c54d408b9f6a080c13c83c31cb2058c117405d811604fc0208279040603242ad81d901ae0c8c24c80b9055e00e402e80bb88660f2202ec279008207641e1845900ba1794145405d85ee0a540f740398406010424c82790192076405d847f022e043c02e83b7076a00e40f680e11c3a029c127829f1b92186c106405d821e080c47b805d067a030c0fb859f1fda0e6410640bb878635ec2438ed3021e017406940b98a8a11740c28c7d0c3a02e423f82f7076e02ea06bc0c90ab6080c13c80410a8610947da86c113fa1c141fa864b0702349c16180f101ee007c02e823d052602ba064c20304f201047258e590f5a08bc1fa824f08b2032406a80d7003e017417e80f31d9607ba0acc15909d5062612a8219034905ae1168eb1045d039e0d481888117080c13c813f008205ac0ec808b064612640d883c903a6039c0d28f8904aa38720e9c4870a8a049c1578661051506c610180410646126413c81d90786074c0d881a9840609e470e82c70351074e13c81d9040612640c481b184aa06a67ca81a581ce048a0c4c2791c3a3bf47ca408b840609e409f80410a8610947da870507d60fd40d3867102f60edc19588f70cc6022c1448e6d1bf61034161825514761472045c097011505ee6938199058603c407b801f03ea017419d823682d7080c13c80411c9639643d6822f1d62058c077c2a104060cac1db820d1bd60d9c077843303ed058e75883330bf2150c18b82a108c21824736413f8082419c1fd82b104fe03ac084c55b04ae01c483983f7076e30dc4ff85c709e637a42a28f3d0177167c0fb40b9830a09e479884f10d123cca054c4130b2209d47204025804a009a031c04107ea016c7bc8e4b08d6156c230402580ce00b4264802500c60a141db8381201e189432585b90b7e17c43dd4063805a0094264842100ee018c054832316d22dac5ab84ab0a4a10442c8863f186a19445b786590c1a1e1416940a98992150c7da83f5186a19445b78b6b0a6239fa031c02d00c6009403b80bb015208c45c140a987de0f4402280770822164405c907b158e221c0b782890952260c6d981ef1e0a02a205dc02d00c60fbc1e880250992150c21289fd0ac6194405d82dd171614c431d846d122d02ee02280770822164483d8ac707c60a242548657041a1c1419d851c80c70094075806314aa0c8c05d8a4c81d70fec12b8f728177104405c82771306294c1fd8068817316442088049084201dc1f685b70606176a031c9fd20ce3ed45228a5507ea12c420885b714990096084805f017202ec19182f5027e0a1403b84110b2200945b48b130a4a03ac2278b2702e608ac0d289c100c500962c8841100ee221c0bd8ff3004902ee05c83b7050a042402f84c90a863ed42d983f5045602ec5b5816b171502ee208802516262c9c5b7844f016314c431b80b0804b10440a185b70b6a1c0c25882890d1e2c2c6fd824b004902e6084805f01720c8c17a80bb027f2e0c58d8b6b0202062205dc05f084201dc2c8813f16d22c4c5ab8e110956113c08080ba827f16442088077110e050c58c89ef0df61c741ad84488173042426480410a8610947da83f50ca215fc05c82dd16d62e2c2b1863b0a62245a09bc1b1098204fa05cc591008a019c264842100ee09e41018705034e04dc0cc82fb1a4e38a470282c30a2602e421d863f02c61fcc2278b128173132409b896d12e22c4405c8b24834f06c42608fb11821058e31f8411099204dc0cc834f0dc21ff2084c4c902c60a14137832303520104191857f076e0a1403383fb056209fc12b8d8b021211142ad8d9d09e6049c2c38e5720ea0e5c0d3864b06fa074c05e426f8992150c8338fb507ea29641158a4d02d714c430685630581058e0208163064605ac0d4ca5314aa293425584110b6d05ae1fd825707ee01c20b1c4c90a86419c7da8a5514960fd431f8a590ca229342bf85310ac6245a075c1a90805036e19684290c521eec7148e7a8177104431f816709b61c6c38f867f0d56003405d408d94ea402c54f402781d6009c046816304de0be406d82bd05e6025c5548aa704e6330c0b58a7481b7019c05b8f5707f60ac413f8035047e15542c38e8901f217142a68235082600ac06d859104e60c2c2d0873f0df2050c1958cba85f3337c2c8841504e6155c2d083a30e7e0f1437c8143199109be6598cb7196a104c2c884ab027a32bc124901881d7) (q (ReplayFast.packedGroup 6 0x2db40fd81f71f06048c0898b85096a3924212818d08aa0442089c54509ea12bc6f386ff1e562e3438b8447036102f6044803b017a019c1fd82e120ce09fc2c382b1022602dc08a906f1f7e06bc423848705ee01a472781f08227019c09f410b817202da05ec03b05c2419c1fd80151c2602f46208c570a8a3efc0398c5e817b00ec170906707f6005405e8d451ad215147df80731add02f601d854505c2419c13f858707f60ac400a80891f7e121c089822b0462105411b83dd108e0f4c0ba84e90216198405e8d6d0ea232aa11bc03b20ce019c7098089017108c65b68b85171a01ce1f6807284570fec170906704fe161c2a28fbf090e019c0f38409088e0ac42aa83b7031607dc7f7862f045606bc1648de307320de413684010e861d2438a869b045e2db45c281b1171908be20a8306845b00545b688e5170908ae0338e13044b419c05c411d8c6e0472107cf271b3a3dd2103c44f097a0f1a0fac6370a6211a448d87fb05aa221208ec165089e047449941ef8c7e09d41b58df50d2e1014390833e83bb077447841e787f6388a0f0cf271b3a3e02013c0351c2a009c71241dd908e376a0dac2b7027b0a0481440738a5601ca037cd97067d00ee742803b002a33ac00a803b168606d400a803b00de338415883fb078a333c1f68d9d19de14c4306863711be23c4218813c83af18dc7bd41d38ca214c434c406f9d0a005401d8b4300de06d604b8aaa80df419400a803b19ce005401d827f00de111c66783ed11ca1bfc38b8cef03630fb425041a9807e11743af41a78976103a0d2c78b0f2e12243c741a39c4a0f7c6fe4189856209fc2fa8461066220520bdc5370a662ba20bbc471206e3772088c53f096a38ac7db403b9d0a00ec04c801502ee41940884177802a05dc709811082ef00545c281a301122c7407f8111170a09fc1fd82490b0e2db41f68465066e152c40b40f788ca03da0aec60d0f7d056e6fc8eaa82870fcc0da403b813200ec0a180151e222dfa0a1c03b013200540a18f111711050e01d809902850216227815b01fe02120a1cf11002a0f1415883fb16da0fb41628b85084a36745c686370c1a23c409ec6211bb500ee742803b0132026c52a403b813200ea042d02905023aaa01dc0150076026c573403b802a14cc09e873b006e00ec042828701362aec5428225159104f600a81118136295a06ace2501aa3d5a083c3f307da2b4a07bc3d50dfe1c5c252405188460fe4028848a804b10943324015802a026401240d587ea11ac070401784f60cc479f8177081a35cc134801704f6029c79f900b066a05dc198840d09860a540f38fdb04d20bf476840cb9b060b7a056c2571b1a01c401982791c3a039429d408d8c7237d2013c3f51ef20c441e54025802a025c012801500f6022401380d51552250406580ad0166019c0468aa107ea0c8c314834d1c95023600a8413004a16d40a185b705121bec258874100aa02a404640d5802a01ec044802701aa02b2065c0ad002a01ec0448027004a032c4a08aa9154a1054841876f1542155402485b506960a2413a81ef07222a7a065c0ad002a01ec044802700ce009470989cb007902b600a807b0112009c05684c900c6104c01280cb155229d45508591005216d409e830b051212c407b8a9e815b00940838a75154a00944a0801500f60224013804100ce02b4211832302ba3de2056c01500f602240138203004a2aa44a0804100ce2a8405683ed0b6a2a9c24c828903ae07bc1a08054820f005403d8089034e009a07bcdeb00a9036e76382d90bf23dd200ace85002a009406d81e081c339cc72540db802a026c03380db0082022401684110b2200944b480e101ee0a141028055096204f459c842307ea3de4191805b1f46392c23786ad0ab20c3c7f483b3065e188471840f781b600940338041011200b426482d101ee0fd47bc832300b6392c2ac866a81ef036c01280e112d2019c0208089005a10442c8801500ee2ce4443814304f22cfc37d905101b21d0406985551fad038600a802507e6022401684c9161a018c22781011672050c37f871720522d1206dc0150112026c013403d84ae00f413c82031cba04447d882cb0959005600a873b0312035449b806704f2080c070832300b2036c26082fa81c3022400a873b005a062406a8a550822080c13c8025148e14cc49b8067007a293482881430b6a16dc37d828909621c743a08f5f148a034c102855501c2292a06ac03d04ae09fc1fd80711b1a035477d40d9884a1c1200ac18902f6022401b8027002a292401b806714aa24dc01f85330842164420880d9149a0fd4211805b1ef23e8c07b844708b2117c7138107148a067e0a4819f207e382a06cc557082201242da85b706960a24258826d04e229141d28a4a818f158c1f687ec802b0fec01f82b104fe019c00a8e8900cb17142a680d91cd208d200ac27f078a0fec15880370bea3dfc01f823f00ce211c74485c50a9a005413d81a50656383c077825b05c6094a00ac4c9004a065c0a38d27002a3f0406380650101069661b8ee4831300940c481a509921cec0d3811f148e290c299804101fe06a4031c063064506a652682f50afe158c3d584330f79069e01280cb84ae00cc1fd80ca834b022439d802c831305ec0d28e85004a291c52180ff089e292452a8411031229620d2c4c9016d) (ReplayFast.packedGroup 6 0x33e45b2403b9f6a150c2128045001600545bb8b75082201dc1f583f516ca2b1c25881371651002e005806d007602a43608176801700ec00580151f8501b601d801500da025c56c406d8132025c209806d007602a4005801500ee29f456e89fd152212c47da83eb029a0aca04cc03b02ed01b601d806c80d310c4290403b80ce002c00a803b1896287401e82b104fe0fec22f84591c4e026466c8115035e01a442381b500e20cac1528d268077029c01d80eb019e019c17b81ae819f0ac413f845f01d63dfc08a83fb00e23fdc018806713fe0a54152826480770fec13f80cf015a00ea067c20b014e00c415885751f32005483783150a9a042c6ce8f5b1c2601c406780251f8a0202085c0a70062082c18a85c50562211c13f845f0aea3e64709806700f6161c07c823505ca18542a3864b0cc218ac08583b305520e4c1c7810f18720202085c0150132151c6698cdb03623352053c4210016005408580a7185e00d41588575187615548338c471892313432c84150b2209cc2d0873f0ac6391a085c00b002a019c0448099044a308a06ecfc503e102f625582ac81572a945568385153d02a60058015012e29f401f8adb00da02ac56c84ab082601dc0bb8add027e2b34660873f0e3602f40548ac0817b25240d58469056a2b82055c015001629f43b78df30aaa0fac1598add1f5e1bec3a080490016005453e8077082a41ec56382df051212cc136827515220e94560406d812e07d2005c099001600540558cb100da002c7f58176815701b400580150416025c7ab8aa280db025c04c800b002a2a8c04c800b002a02f466383bd0ac601b41fd82b10aaa335c66d84150b2202ac21a8cd3084a037466a40ab801600542c882b10aaa41c465e84150842419466a8659071216a402a874d140e1d047c3406d8132019c05e80150016331c291806d0a7e335466d83bd138e1084158827f0aaa138c66b84150b2241c42848cbd01560152036c9c7005202cc669816507f6335c05b81ef04ae32f461b827900d902f604c800b002a336200ec29513f5002e04b801d002a2b7c1fd800a803b005400e8add07f6042a00ec591084202f400a81ff003a0fd415980491bbe158c83d86fb0e020a2434987530d0202fc2d4806b076e09ec155824b0cce10cc57088c70b15007600e819883ff0fec0ff40bd87d602f4005810b03ff1644158855504fe419c03380b3002a022405c81b5035e0cac838806a8217002c03380b3002a022450b8d5b0562419c13f82e1006a354c69989ff0cb20b941da9057017208fc0da88470ac60cac33088d1125a376433b892e801700546ac8415021615146bd8015143a019c01a89ff04fe111c158855520ce02cc04480b9052a34040da8e0f00163462085d06700ce02cc044810a81c30ccc07040bd87d600540ff8adf003b02f42c884150a8a00547da8435084625245708adb159a08841de806b07120074548420986f61f9a0ffc3eb0333005456c81ff02ca00a40cc80bd15ea0ad4293871b03de36145648ec50bba2a620ccc01515ba07fc7da8165082600a400a80cb0b222b84559819906460ef456641ff9f6a005456d41f5802a2b7a0f8c02b019501be0b4806e819709cc2ab80cb00fd074e2598116830304041f78181095d01be037836a836b36241048e888363149c11141998a4e18dc255841f00ee03741e68f2882ef005404c8097154505be2fb80de82cf057c1ab40dd85da03720b1c09d19ad04c604e8ce48137026c59d40dd8e7e3f8205ec01515b9029e04c8c228077005404c8cb0802b3a1400a80bd00762e2404b8af08077029c04b803b01ba10947da83f50a8604dc03380a7017a005403b8ad515ea106c3068131150a1b0461a8ae703ea11a429882750ff6060c56441319f6a0fd456a83bd084a150c09b8a9915ea1054014814b02262b9c2278e190c6e14c425885cf0e3607bc79482731b0a2b242c78abb02c61dc2089cfb507ea19c206ec0a7012e02f405380dd007600544ad8aed150a00fc09f8ad507da239437d871d0e82044c57384ab0a4a41e419f8a9903562b22089c95b00ce15143b785e70c3a15543178abb04e6100206ec0970076105400a8aed01ba2b541f688e508ca1bec37f86930e2e02fc564811305762b9a089c5451c0203ec2e98af481bb02cc843806315ce15ac55d40b1807e0fd4211908100b63e8c0ff40a7802a00ec05e8a57008a02c458e811316fe10440b38b610c7e029c2a18c3503a62e32053c0bd002a295c1f9803f1312262c01d8b85027e12ac2928b6d045a26d410886fb033a2cc438e8e83014e05bc26984471cee3b9c06e813082cf005401d80b1163a02f452b80450112059c2a19025171a03ec0a180d716a5059e05e801514ae0fcc01d804501622c740898b7f007e262c5c2813f16da41e40d58b30827f0c8c13e4113807e295c4c4898b210e151422e81850d8205dc2f3861d1f9a2d4c5c6865f028502c600a80b116c200ec05e8a57020202cc1f9811316fe18fc0b3813f170a10947da854307ea04dc5c6865103321dca09fc44f002a04fa089ca571312421c5b681130ce22e12089c3f3020212bc23286ff0e2e174c5c640b1817a00ec1db80b3002a295c044811316fe104422781b1170a150c2d98b3101622e320d8c44f002a295c1f98101027f06d45c64113876e295c84385450316))) (q (ReplayFast.packedGroup 6 0x3b42ad83928517198c0e3828a81572a9c25584c9082a164403a82d3084e2ab432c85270b5a006c02b8aa11dfe1c6c15a80ab2092059a1cac14102ce381c221438f9d7e14121b5c4ab0822330401d42c985920d86742802685930b1c29182c9068321c417642c9858e148c0bd852708260f441de827704b606ac20c8591026e0d6c1b290670df63f740cc42c78592149421382c702f50c7603a8cf885f3104c03a802319f20c2c13442c9884e109411b82c7884a149c213853104b507ee0c5831d1b4207ea104c6590411076e5978b8314aa2e2c5c48b6b03b62dd2162c98f130625dc30b8936858307fc66081b0857b0cb46be81b0851b421c196428b873e025201ec0a715cd00b631b82d0804f0b04164839905f21064146838f06820b142988027051612ac232865904a21414163870907f600ea013c03d058e0b041f98425071e0d041628531051a18dc01680270c1a0d8402e8395021f03241c9403d884a0e3c1a082c1058a0a341cc82f9005a043c15e802707da0d84042803d06d50e66016805b021e01047bc83f51c9615643358322872f1c243bd4395858200b4020828d071e0d0408782bd06d602141f583f307da0f2416382f9024e0352013c2c1058a18341c783410a620a3431b802d00ba08442ad802707271b241c8c91b086623c2013c2c1071e043c1f983ed058e009c17c42118f5a392c219891b0be21b2207bc41701ed07767938fcd1ddd00b616481dd05f20b041f6821105161194016856304c212ac163825105890846160839106c2077417c821107da0e54163810507250e560ee82f920ca09fc1fd8ded051a0b247cc83410bea211c2b182c50c9618dc476439187220a321c9c68b05910e460ee82f90422419c16483d7058d07760ee838f89920e3a0eecf57058e0b041f9834107ea0844146855703c20b14306863703ba239a1c7c02d0591056e0ad86e683a3158c3ca400b801607421c6c00b17910e2e005844c8713002c24e438780160e1a1bfc00b07410df600583a886eb002c1ba437b801637fa148c00b05210de600589a486ef002c4d043718016269a1b5c00b15ed0d860058af886b7002c5d5435780162ed21aac00b14d90d460058a6e869f002c5ff434d80162eb204fc00b013d0d260058bec868f002c5e1434180162c0219fc00b17410cf60058b9c866f002c5cc433580162e6a199c00b171d0cc60058b90865f002c4c8432d80162fba194c00b17c50c9e0058ba68637002c5d9431780162972188c00b17510c1e0058ba48607002c5d742fb80162f7217cc00b15f90bce0058b9485df002c53242ed80162f9a173c00b17d10b8e0058a6885c3002c53142d98016298216ac00b17990b4e0058a5e85a3002c5e342cb80162ef2164c00b160d0b1e0058a40858b002c58442c180162bfa15ec00b12c10aee0058bb0856f002c5f942ad8016300a14fc00b173d0a4e0058b96851b002c582428b80162c0a143c00b180d0a060058c0e84fb002c5e2427780162fe2138c00b180109be0058bda84d3002c5ec426580162ee212dc00b17e9094e0058bea849f002c5e04243801629aa120c00b17f908f60058c04846f002c604423180162eea116c00b17e108ae0058c0a844b002c52d421180162bea0ffc00b17a907d60058bd2839f002c5db41b580162f5a0d8c00b179506be0058bce8357002c5fb41a3801630320cfc00b14e106660058a668313002c5e8417b80162fea0bbc00b1271058600589ac829b002c4cd413b80162652097c00b135d043e005895e8217002c4d540f180162662056c27b01de007417f40a980ea104403f841708ca104429284ab0d221a5c3848eff0e4203cc28285930b2a3a3c15a84d9071a0d242f140a78016029c1d3800b1e060f145f483ed00162fa415883fb04fe158c7cc800b18063c9c35e40a780160e9c53480ad15ca02a4567842701ce15b42b18ae90c1a029c48a805d1b3a2ad42ab8910814f002c5748a6902f614ac0538aa4819f233c33c892a815b002c0548acf015a2b8c1d3846514d2109c24080e70ada10cc68e40ad801602a45678a69084e039c2a183a715d20abc2b685630c1a02b461a843311d502b65528a7f023e03fc21987aa8153002c7378a68814f4004571409b8866236a044c3d109ea14b42328f05206501166c2812e80670114207401589662a42005ce850066002c00a8089005a2dda04bc0870ca101de2b18ad080cb04ec75540498b220f8a022c2c30a2e12fc4f940339d0a00ca01dc71b0e7e34340e782b68067002c00a8045149e025c5b98b7716ea00cc01d8b3b0a5210842c8841112f613241fd8035056209fc05b8315088e01940cf8b288067002c00a8045149e2ddc5ba809716e612ac01d841100ee080c01981a316ca012456383eb013302b413f4097802a002c01d8b3b051a109400a800b0e0a00ec59d8b7708422dd42c8841112fa25ec26482b104fe15542238b790a6a34340cf874516521c842608eab02c238a40a08b591cf60622036c41109623c241f04045802a002c04d803b801600545bb8b750b22104403b803b149e419c12482b116e62d942aa8eff0e7e34345bc403b802a002c5ba841116ee01dc01d8b730956025c03683f50089025e00a800b16e62ddc21085910a462de432c861716ca016c07884630abe146a036c00b002a01dc21a8423008b) (q (ReplayFast.packedGroup 6 0x2c17185270c6e12ac7428027082a183400b8723070a136410f82e108d217740764017833e0004121800b05c6149c31b872d069619f2005c19f1d0a009c20a80750002090c00b831709660664295800b210e0d441a582ef0b2210741de8465071d002e0cf81990c1a0c5c1218e85004e03b40e581df028a3494177908303c2047c005879c802f0664000819f06960d441218e85004e14ac306801701da008421884330a4237cc112800b023e055c110879902fe0b82010c1790016047c3df86230f85005e0cf82430a560d2c25d8545210e05d479582ef0b0e06347ff400180660d44742802702ee001c0558425033e0004171853f110200e41128eef0332047c110853700160b84324861302b900060198351033e16447428027082a001c05586370a6a000413a827305c20b6400b859d0aaa34841128e4b03320fac0424017800e02ac742802702be1d1439081031baa029400b8225089e0662000c6371d0a009c0af85910dce08cc0ad8df50e7e0894223800100421be484083c905de0fac6ef4045882a01d457a8ac715ad00ce01980070156109414b809503820514052819d1b22004c20a8e850e0a0a2c066803d0962022c29184330a1e0f241e58e29088e3a24705820d0e360c94022408b9d0a001c05584250e0a0a2c066803d00660a5c04a81c1028a02946c880131cde019c7b383eb01be022c31b85350ffa192c6ed85f1079d022e57a808b15ad037e1458297012a07046c8801b0026006407381c7000e064c0cb827b1c1e098c20682c306c60d9c1b4823b1e8e037c12a8db8819b109414b8095038236440098e6f00ce071c003853f007222040888e491dde0f3c0c885bf057209ec1334033884a071c7428935026e14fc25a83731e96033401982971b2238a4009823b01ea3bbc15c820d1e020f3a09bce8514b200f47428a570b22001c0558425052e39bc04a8a4d03820ef420c80a500db01e4036412b91d63f34476408b8826022a06cc427081d035e32c82d2814303b41e28230808318341c840078a86109406c9001008210d41f5906707ea0d541a88e8505de04dc20880270832001c18b408b8832001a020d00106c201042a1842501b24004011843507ea04dc1c5808b014208ac13b8329050214c40f740a189620be40d181ab06920b742468ec31fb9022e15d831b06160c9a020d001030e009c01180d90826150c1db85b3084a10d41f583f50082068c15d81ab04560d243068fdd0ac612c40a985310df61c04349871d0d0201fc26a8e530142111c2aa87ad03e901062128543086a0fd48008187004e03642098075076e16cc02f8207050a010402e9051011612c40a9812b0c6e0b0414a83410226035c17942c184ee14c4089860d053e060c3fd42958962104c18e408b86b60d5c18d83110a6218340454207840e0c6c18883d7060d081e011841300ea12c40a9812b0c6e06bc6ea8e19059106be03a871b0e4a0b0434d8f7682570a0467c822c822712c410340f5896a10947028e49087627d206cc0d900ce044a06cd001055a150c21280d9069e03d403c829500be09c421a8e85004e10541fa82e719f201247ee83d70952195c37d81af0a3a1adc10680d7033a0c940958336852b40040acc0a704e103d680081d5069a0dec2608e831c420cdc13882fb1d0a088401340d9a00205641a7900102b20364260834d00f212a42a1842504e2029c7428027082a10d41fa8cf905cd0366800815901b2150c2128289081e09c401990750b1e147407a82950a86109421a83f508e90a5680080a708d60b9c15b804707de158c086415981b20a540338663084a150c25a8e05210e0b5c01c811103160562159c3eb15be0acc3198a90874b2dac52a8b510d162e221cfc41119f10d2e0cf82430cb20d420c7c4130ab9046608c8c59031e2bbc6ab8101046e0d2c6838e6f1a861a2c6b6434b874a063c5778237145e02740628ce8831f3c0c11b4119846e28bc0c7811915dd063e1d3818f1ac20e7c11b84271a8635ac01b8b87081e12a420a807519f235b20c7cd6b074e350c0c78d0707ae35b20c7c037170e355c6b5876f0aaa0e9c11b8427082a350c0238a2f145a063c0048d6d04ea0d2a1d3ce6f046d0e7e6ab8d4307de35b46b583d71a0e0e7c1d2c73b170d0e7e023858f00ea104c1d2840b013a33a41cf8cf90ac612c4086840707410e960bd822d110e08da1d0cc97191a221c652439f882601d46ae8d6d110e3522130c09d004d043e2118427045a05ec212823708ca158c1f68260814b0c5c21381d5014a015c1fa875b01263a8c32140a5862e2a3c54b8a9b084e2a4429b860d07da0ec454c8563072a2a541ce8e85152629142088637010a02940f88a73151630d4087439d8a7e077448a439b877a105c791439988ca03fc53d43958cb20842184c4271c450336135839b01990b4e2b18918838f071c6cd4211883a11942b18ed70e021bfc3a9872b0a0a142c202819d1e4216c2076c0ed1cde0b4a076caa301562a9c5508aab15520b4c213861f1dae0a2437f80950e5606748218aac81572aac1698427128224fc0768a4701562a941b9853f1e96163c1f58aa9082a0fd418482d7154205040f88a9d1e5e1cfc37c870b1bbe2b2c2d540ed8ece0b4a055c41309920b4c2138aa9155a18dc055839503e22a7402e8aa31cde14c43068aa10422) (ReplayFast.packedGroup 6 0x1f41a482ed04a60cb4116808f0a56183432c8076814b36c4045c03b004d01f6832805880c7017c0ac405b804e017c01dc001013a0164007801d0076018c2118059003a00041fa90872106016c21a824f0596047c198851107e6040482582d080c7090415b83f307ea016c38382ad03c23e5a01dc00100b2003c00e803b04820d3c1738617055900ee0008059003a018c2a2803b0692094c176822d0cb214ac3068077210a023a03bce0103160edc6d081f7103a247201dc001003a0164031803b00b208f40d5801d000201dc1f18405011501de11e8659034500ee00e80011fba1c043a985ab0512105403a83f1008e2b1c254804907ae164437f87170d021bec3a085630a8a027403380590076185c27b8501025e05ec0da8db51e5e0cfc2238101094500ee12d807d046e1834803858b0bf600ea031c09d049e0d1c118861705a10166007801d000213d400384251d0a009c1d1809d039214fc7a5813b068e164420a83f504623f741eb80490df601f432b8741092a0442007c00f00ee00047428027003a029402c818900460c2c4f78591082601d412d832307e6094c0238ac70ac612c40868ff30605016605280011d0a009c03b800f003a008c185841300ea001c053806700fa04ec01d8063040a01542588cf900b208c2031c00105960fcc742802700ee003c00e8023061600ec2c8841300ea13240318231008e2b1c2b184b1021a3fcc02a40a780023a1413040a5801e007403b859100023a14013802304e6029431b8233061637d404e803b02a61324053824f0bba0c0a053c00702ce3a1c19840a5801e00047428027013a08dc00382d080fb062400381ce807727bc0038264801f007403b8e85004e0004209807500fa00ec16a82730aae093400782de807701d42c884ab0826045c292807d083a029c32c80a507ea016c266803a814f01f403a85910956104c08b80a509ea02c40da833f02ca07c2052c41300ea06c41398557049a0af4007c00f042a1cfa03ec4ab09ea164420980750646029408b822d00ea12ac209807d014b33e4176407d8cb2149c31b860d0cfa1df438e874100fa0ad204dc183076e0a14166900f02d60e02047c26905e608841164077803a000403b823d095606ac1f9808b0692016c1fa81ab047a068c0f087071f2d022e12881a280ef00047428027000e02741a3401d803a0d82037c037004d00760008077003a09c42a2800704ee0584085800104560a34843804700de0a7c6da85e708ba18741d68fcd03fe197c0a1828080df001c143800104ee0074138828d095e1bec349822b0a8a058405980bf06520edc700818b03ee3e0c1098122803b09dc000802300ea058408584130456027413e8007050e12ac292806f06520edc045832d07de11942578887136a1bfc2c7819d0e2e09ec00e80ef14620a7c0808d0a811709dc00382870a4a08ac09f8323007e0a040ff829f04e60472044c09d000101de04e827c808b06b42d2401781364082005c3f51d4500060008355002e2b940058427038e00f625a85bd00733a14066400b80020d540058af115a62bcc2138aeb15ba14ac1ca401780020d5400b8e6f15a5005e01c86ff0e2e0f44000801715d6001c0558355084e039c56e83ed0a662bcc30683ab150630d4578856d0ac6008201cc00115ba0fb41aa842715e2377c0218d90802f0004578800100162b4c1de841d09563a1452a841306aa01d400a858f0db21bec76b8adc802b109c6c8801b052e025406c8e0f0269002e0008e6f06a900060058e6f002a00f40008017007201dc022895912aa2b541be8273005602a456f40779d0a295c005815f08d20594076895b02122a1201cc017008a00e40b4846902ca256c56482051509011600b8e8514ad00e600084ab0822005c00580752006163c4ad8ad5018a3bfc076871b043a2bd2000c01700022bb200bc00b002a109c0738001014e15b400b8ad100ee2bbc31b803915de2b6c1f6860d025500e656d8aef0c6e14c430684330067245c7e68914802f002c00a8427014e3a1400b8a4d149e14941ca8a58802f005c566800b084e39f400a80a70a4a005c20e819d15ae18dc32c860d017a0e5c33e401780ea005405384ab0822086c3a686fb083a164476b85630b521964570401580160a5c0058001002a03b46bf85fd0026014c00b8ad515ea2bb4297837f08ee11941f6860d036e13ea00bc00b002a03b42fe83b11afe004c00081b7002e2b6c5778ad100ee14dc1f6860d004323ac2198914802f002c00a80ed0bfa35fc0298001084e0ec423b80950042005c56b83ed0ac6119404488d680432b8400bc01501da14bc32c8001001617f421385211afe014c00980170042183423b81b7025224342198df3023e0e643e44021801617f45664017802a03b429786590002002c2fe84270a420ec400b8d7f002608442b180d7086637cc1e48a7d09ca055c4034017884e3a145298a59149a14bc1ca8a4e802b002c0008e85011e17f42138d7f06120254009804300a60fac00b8591002a294c52c8a4d083a19642b1902f1bbd005600b80010016109c29080e70a8a0c241d88067036e00544a68adb15de01dc0d9860d07723e744964015882a0fac0108659002a14ac3164015802a0aca010c04509662a6a00bc54500022b5457a8aed06fe06dc23b8342801706640cf80010486)))) (q (q (ReplayFast.packedGroup 6 0xc781811e804f000c0e28007000a064c23c87910016009c3c687750f1e12147938796804f11ec248878f0f2e11d42df8612802304140808b0c801f003c00180110006001c00f805500ea009c0808c25082612c47378c21185633e46144027800e017c08f801f00f6064c3598027000610b400380e71cde3324670856d03a1009e001800700be047c00f807b03261acc21680e7004e113c7378c210ada074461540278006001c359807b032610b4073805f023e1e345628e6f1e4e0fcc2b787970f161e541e185710f25009600183fb006a012a007c07b001d007e001801d9e060222008cf030001003e001800704d6125c37b400d813a33ba002cf0f0007000c1b080051c2600ea002c05b000601bc2648075082600140d5800f04ee003417683fb0022001c12d836b02f5004602f84130596057c0f8801d06e9003613b80031c2a3fac02880dd05a9001600780050006385408a8031000e13241fd827f01d6161c18a906f186a17140fe4005800a0d1c0448005000600fc1fd82b1045615d411f834907da158c0d18d9d0d790016001803f0992003c02f83fb04fe0ac4034845f0aea08fc002827d0142158c1f688dd08620b440068d9d0d920102002c00f0562000c01f83fb0aea08fc2aa827f08be1164223806900be019c209815f000a007418a906f0b8a0044012801f00ca07c40da401f86fa0c6c01582730935004602f800308e203e411a82e50c2a17fc00f837d050e004401582730151007e2098ecf03e20e1a00ec3fb013100160af832d00ca08b2001c00500b2000c00e8062800700140018058801b00b41a3400380ce001400e83fb04fe0ac4001800d065e0cfc31b8293024e3c9c30680d51bb623c41f682f2801b000c006801f0562155413f8447000a001c0bd82cb00ca09da00fc005000e0fec001827f1e4e00742798067024e03541588ddb005202dc013801e80530b4411886371035009e10c8d8c803f03fc1fd800502da109413f8035001a3c9c033801d158a0ac4093830f081e163c2fa8461087e02dc27980030aaa007c026804f005200bc1228026805f019c003807b0e8e066c0c9826d1f7a0bfc0e1835c805300140038759004e1d1c13680e5032a0692001c27f056217d42aa8447006a0fec0338005084a001c00e833d068e0dc41bb83790346003429a8127035602dc793846101aa03fc306820b086e0d241f683ab072608fc38987190c6218d431d88eb0d521a042b08003060a1632002c01d00b600740078249006a15fc0028287001e0cd4006824904a608f42c88e85004e0cd41588555006a0fec017801d0ac60fb405b874704da08dc0ec86bc800b00a4002802f001e09fc00e82b10bea118421f8249158a00d421c834908ca003c1248349005e09fc2c383fb1a3900a611580058956003c13f801d005e0ac42fa8461087e17541248587024e13cc22380350822001414f832d08ca003474787250d3601c401380750052330c05f839b035e09b4194858f04063e347de8e5b003d01c614f800f04fe1d64141873b042e036c19481ff0c7e1542006c14102ca1d640134005882200bc29284ab001e09fc00e82b10bea118421f843d04923a140138075000a05040b2815305e60ccc10d81390e52067407940059d0a009c03a8591083a1044255800f04fe007401782b10bea11842ea844704923a3c791839b0e3e001400682f30d5606bc11380b90461016e0ac8e8500b500be12d801d056e00bc007824905d900be0178447077a007415b82770526003c1fd81ab09561044742802700ea059410a871b09aa01a629182c7086900be00e827f001e0ada00ec36100fa0074124803a803b0074742808a803b00bc179807104620bb407f807d04a614b413f858708b60fec158801d1d0a3e64013815700e601a427280771f820c843d387bd0af61e8203bc071005e08c41fd801d04fe01f422d82ed04a614b417980ff1d0a009c0ab858705623e64039806909ca138424380770c1a08b203bc54b05da08c4129852d11be2454411857b0342140c4298311123a0c7c6e78e03024101a617680690fd61e4424487b30ff501a61298f27045a183432c8069101501ce176807300ee13947938259045901de3db89010f6615dc481402f80fa09fc2c383fb056200740388f9900ee00bc19a8d23052501de1278d23059500be00e8e85004e158c13f845b07f6055c01783ed1a3a03fc06387ab09ca1ecc46e848511d500be00e8e85004e055c158855504fe11541fd81ab029a03c42c88fbb20e20b54070826e803b01c403e801d04fa0a7c143824904fe0fec196858704ee105c232852d0a0e0c6c017802702ae0fb4039c8d509ca1fa2038c54500fa02941fd8035036e01dc0388287050201cc13b407180ee421c05282b11f3201f413f858707f601c411e8d23035501c603e80a500ee023c6d88027082a00d41fd81b7210e0ac47cc81e704fe15142b180a7028213a40f8808303da0aa403840838106207433081f907ee211a041c08304ae0a941c681b50afa224a041c10f0106088c2c08583019d029e01a83fb036e079c1588db1004e019c2a284ef0b86211c4ff825713ee0e24040408f9b62009c20a859107f615143158d7b0562155401a806703160edc7008f831fde046c317859d0e7e1c2c2d58289088a0c542e280ac80ef36c401390870a8a) (q (ReplayFast.packedGroup 6 0x2d9c4bf859107ae00345a682891fd200ac13c82aa8017000c74280450c6e1044213803b038e071403380051e0600040058965164e2cc41eb83f11fba158c2c88b230df61ec47f48741051200ac7d485a28017000c31b84270002013c5a18b6d07c214d402383f10e3e1c545bb800b0c1a04141af8c350722050c22386211bb61eb45a9404f896201e431b84110002164467c8b3907c21c8c38f8b650a3e1c5400582f5020a1674334835e808b000c0028f0300022ccc5c68b811a3e2dba01dc0031d0a00147818001008a4014028803b009e017c5998b8d170201e4259839e80bf000c20b83bd1d0a001478180010c2e2cc45a1806d16fd00ee0018067084e039c00280570eb617f40498345006628ec01d8d7080a3000c0028f0300022cb45c28b7b00f210442588cf91cde2da2022c0031d0a3c0c02280511cde007a028c003084e3a14022805f0a4210cc7818001049a01440318b3d168a2d0c293812c80c7000c21380051d0a011402f852108663c0c000824d0aae01440318b8d07ae39bc02740638a5e21444238ddb1b3a0342022c0031d0a109c0028f0300022d3c5a98b23166a2d545a680450b221964259852909f1017e00184270a8e10d2028c003084e039c0028f03054209740198094809f2c9c59c8b6716da06840a484110b2210744e8871b056a2dba022cb4f16a62d5430b8b488077000c123854f1a2e0362019c2e91dd500be00183e91442185c512402b854e000c21380e705460c4c71a8d7e805335a47ee8d3e803f08045c2400580520012006c3f1198900160018e6f0006001400f8547001a109c0738f03000215b401581191ab6357466d8d511a6e14a42558411008e0fc42b18783158d00ae001842701ce15b4002801f0a8e003478180010056352c6a98cd51aaa34c431b8cf307ae158c67f80330e76027471f402b8006109c073856d000a007c2a3800d005617940178cd71ab234cc67980d6805f000c002801f0a8e003401585e51e0600040178d351a5e19642938637123e025c018402f8006109c01780e700ce00ac7818001000a003401b82ff060212042b6801f0a8e179430b8d4f19b2149c31b803b0ca2021c04e8b768077000c50d8a191e06000448f8905122e196c233809d0aca2ddc1488dad041e0a741474037942e280c509861714390036001801f005600142f28427005e3c0c006802d0902011417585b90b86180c32580290a8e049423f84f3006e14ac111904f077500de0018547084e039c2b6803b006e2882022c003084e00bc073806700560bfc002800d003e17943b382971b220254009801b035a41247b585470ca206dc022804f0266098c1538223018633cc2958cdc809f000c03384271c520ce2022c0e30336055201bc0030a6e3c0c000810507e6109c073856d0c1a0104022809d0ac635a45c28085006e315a022c0031e0600041f98d3f010a30fc01b809d16d1010682087bc8077151c66e8ccb19ca339c31b8531004b18342b18032801b000c7378003000a046400f842701ce15b4240800d004a00ec0ea8767008100ee001848100762dbc0b88cd08077000c08c803b02e206b45c580950512187a01dc11908ca151c67185250c8d0096001801f000a04640068f03000201d404e80250052338c676841105b500960018f030002008c21380e70ada007c033802f0056284469e8d4719a20bfc1858d8f02120ee400480190026006c621804502e63064320816508663684040400d80063c0c0008d67147e35240c08c5f021200dc006401f8006109c0738f03000219540be81a720aa009401d802d003e00360068b8c803f000c002811902fa19542138481003e01065b78b4508ca158c68e84330de5007e0018005084e120408c81a70b1e1954781800100ea007c6768cd1082a11942b183e3022e347427b90328077000c012842701ce069c82a817d0caa00ac00285e51e0639bc020803a802f19641f78465002d01060018e6f0caa00041f9860d009e010402f8b8516da014402c405f8006183400083f31cde195421380210cb20e5459c810500b610cc0bc811f0f85016e6f9811f0f5d00865b482010ac600845a7404f8c1a0004291852b0a6e05e46738ccb023e309c1eb8563020232d402e87c68083000c000860d07e639bc32a8041009e014402c809d199d016602380f680a303ec0d480fc809f000c32a808919cd0106001860d00020fcc73786550082022466583d70ac632d4010c05d00410106001860d00020fcc7378655084e19641ca809d00820136219804b91e602d43094041800205e408f8c2102021f0a01dc003084e3dc401d800317062e241ca8b6a8077000c781800100760274675403b80063c0c000813100063dc42138f0300020e5404e8e6f1999009600180050caa05f421381a70b1e009478180011cde00ec6a98d590c0a34ca01dc003000a19540be80251e06000401d803119aa02745b9403b80063c0c0008b77013a3362018c0031cde00c401ac61716c900c60018e6f0c2e0274663402580063c0c012402f8006014c0de8090805b39bc001402b8006109c14d81bf012900a67a88002804f000c14b80ae804b000466d809d16f1004600980ba8017000c003800508f200440c98025023e002c013800f05ea10cc3c54011800e003c0084027800e003c01480270023004401280008053) (ReplayFast.packedGroup 6 0xc0058075000a3c0c000802118fd00ae2a283b703163e0c014401d800e002c0028d491a823104306852b029608e4687818b03f61fea004c003001e0c241f58545000e109c290802d0902039c2b68067004e001414b8d91002a166404a80130036010c029840d036e36d40148e5f0676098c015826d003a00244f790210a5619642eb8128803b000c00a840d0b22109c01684811e0600040058023000a00741b78df50c5e18e42758a1100690076001800b082a01d40028f0300023f741eb8cf90092158c37d801d0d2608bc618402b8006164400584151e060004011800500d609d47e4807f1bea1a4431c86f91bbe34da014c0031e060edc2e68e00803b119427b8900801f000c0058027082a01d40028f03000200b400e80550052003c6638cf9009212c4259865719a600ac66a402183a627ba007c003005200740168067084e001478182971b22005404a80130036014c0078481006603a40e6803b059e0bdc1958619004200d47ca83c8806b116c0514021804e002c03d80050a8e00e40108197028e0822007c003002a16642138029003a00b4073856d004e002c145802b001e00d401c403d9cf641a40b78e768073000c00280550016105403a8f030002338c00f8cd0806b000c61a80150b2e16642138d91008600b4781800107e6019c3068035138a332473d86370a6239dc6ed8390806b000c002805500ce002c20a80751e0600046ef83d719f21c042588681139632cc729855501a500ae01c80028053000c002801d00aa00b403384270016009c20a807b00ea3c0c0008cd9199e00542c785990b2e074c6738cef051603344e98415001e338473d8e191cee1c8c2aa81d6804f000c7378003084e039c01a802b1e060004013800700ce011469f8a291ad22d8c1f783b90ada00a408c85210e021bfc2b1860d0d021c5c2c2858b0aaa0934682805d0f5a233c496844700c219cc253402780063c0c000800b004e02740018f03000233ac7ee8ccc804f000c21380e7006a00ac0028f0300021c04340801d00ce33ac6668ce5139e0fbc0e281c705fe33b42b1860d1ca6162c2aa824b05e232040134035800600ac0058f030002354c00381628057000c7818001006a34cc20b8d591fba158c38087531ab6196401585a8806b000c01e84b300163c0c0008035146628d46a2842707de12bc232809d01ce1bec37f8ceb0e3a1c5c0228b631ade0ee429585d3136a03ec080819d03e6316c0c1818505ba0e146b14035800613d4781842701ce00d45048a0b020e0074666804516c60c346a383b90c1a14ac32c804b0083000c2138f03000210cc02b4035800600f4259800b1e06000404e825119da000c0228f03000212bc37d86b70016019c01e84b304a2119427a84270902039c1868a3916c615b468e8563121610cc480852509fe3a5401a403d8006002c0028f030002324c6448427007a1204650809d00aa01142f28ca7002e32a201ec003000a3c0c000800b000e12e201acd6518ba1514018c1851e9d0086001800500aa002c03a8f030002339466e8ccb082a007e2588cf8803b000c00e800b80061d9c001801f0016109c0738f0300022e240108b8b0bb200c400381c70a7e0dcc25a81dd168241542de81050a6e3e841ce85a7052e227a018c003001600147818e6f03b500860058b7d0006002c0028f031cde00845a0800703b50086001800b1e06000400f8005165e2e247378b6b1fba1bec35483c71636158c21380e70ada0fcc0828533074a03243098b8b0bb223ac2198040803f000c3b38b750017000c78180010016001c7378e85007a0084001800b1e06001c21380e71cde15b474280450bca00f4033804f16c60ee400f8545000a000417a8031165a2da45c28b7b00f2011c20885c88063000c005803d0c1a00d47818007084e039c737856d1d0a01142f28067009e2d8c1dc801f0a8a0014000803116da2cc45bf80790ae500d601580028063000c005803d1e06001c21380e71cde15b474280450bca019c0278b630772007c2a285230002164420e86590c2e00c45b384110c6e19f43be83650f123f343c3401f800639bc000801f00432dcc01a8b76803f000c213843507d639bc000860d00a22da45c2801f0042158c0248b4f0ce6017446740518006120429580570cb22db423280591182030407d866d1b563f3402840579f4204a40308dab1f9a139a01ec00300163a1421380e71cde15b40038481008a019c0ea8f030002013c5c68b6f170e2de45b180490ac6119418083b90cba230c01e83ae80a31f0403084e6809f0b144c540458006109c31e403d8d46027a01dc003084e00141a98d7e8063000c0028f0300022c9c0248b308057163c00a400b800600f4016803b0016109c01585211d0a0014781800100622cc45a18b6d16ee12cc0d0804707e23a82018c0010cb2185c0188b3905ea14ac30681051f4210cc02d403d805a00ec742800516662e345a28b6f0966068412f8b788077000c01580671d0a109c07380051e0600044c18b3f023200ec02b875b0bfa024c01982bf0c3238fc5b98a3b020a14dc1b68f188077000c742802b170a164408c8b3f084e001478180010762007c5b48b4f0ac60034144805d012a03a471f8b73020a1f1a015c003084e071c01e800b800639bc00184270076071c0e280671d0a3c0c000800b16fe))) (q (ReplayFast.packedGroup 5 0x3642c782971b22025400c801b0022097400980170676098c13682a7003a3b240a08df5070600bc513401d8006001c005807b000a3c0c00080fb03c6007411181550a560c6200eca3f14221a2c4f14017a06a000a009c00303d607940f48f471d910046001800d0012003c04d8e5e801b000c0048427004a003427980111b210036001801d004a00240078007084e1484016800b004e105403a80051e0600040108591001a046400988870065004e0018f0300020fcc002800b00f606ec08c8d3d0052310a006c00300ce109c073804516c60ba40168007001610547818001004601d40028591002600c4185863713de005c67c83d7001a12c4144902718e9005e001800b00f6001478180350001004e00185910a46109c0168481001601ec0028f030002196400b8299003e166c15a85ad0e46004c28f8d0d0aaa06e200fc0031e060abc306804c803b000c004800f005a001c0138f03000200ac00f801c8057000c007802d000e3c0c0158000804b000c0048427001e001c0168481008a019c0738f03000200945b1861905fa13cc091847f005700dc50f402580060024007802d000e009c781800105d20bac1dc8021004a007e00f80390056185c6a840398006009c007802d0012002c03d800506b2105478180010046032c0628cfa8057000c255800b082a01d47818cf90001007e001800b082a01d40028f03000234c4648801f1a9500960018591084e039c2b68045000e002c20a807b000a3c0c000802b023200c42988637004a00d661f82990226321a018c0030b22019c003800b1e0600046278d3907ae00341108d030512409c4f7402b80063d9c1f584270a4212040058075000a3c0c000802b00624084019c1d3193d00c600184270a4234f4306852b0cb20102015c0030a42002c03d8075000a3c0c0008525110e0a640148c430cb2183402b402980063c0c000800b00ea00140c7844f1ea6040409e83a08043000c004800f005a001c013800b00f600147818001029e00740108c8b1a7635040c78c408043002c20a8003084e00147818001052e005404a858f033a00846518d5f0806315a010c003001601d40028f030002221c0e98c9c803b000c004800f000e009c0058005192a35546ae8c4b1a9e12cc2938637018a08a41398d008013000c007804500ce109c07385450012007450e8b6305d200c46c880150b3200d40148013081a0f3c6ec84ea803b000c0078545003a00846da401d800600240078027003a00862068014803b000c2a2802d000e002c20a8f030002008c03a80d90b1e0074015802104ea00cc0e98151011a0462019c00b000a32ac11c8c1a8043) (q (ReplayFast.packedGroup 1 0x364400a85990b2e0064206803c8003000c007800d186a00fc0048007084e148401680e7004e3c0c000800b0046001417585b90b86171c01586c9098e) (ReplayFast.packedGroup 0 0x18427001e01140338007005a1204006800101ce1db4001803f084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23688 : (runProg 6 (evenMask 217) (s23688,get4 s23688 0) p23688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u98 Z1932 98) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z859 65),(R Z6574 u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1876 37),(R Z7161 u119 119),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5487,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z6759,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2227,(R Z7352 u128 128),Z2227,Z2227⟩,Z3326⟩,⟨⟨Z580,Z5818,Z580,Z580⟩,⟨Z1394,Z6895,Z1394,Z1394⟩,⟨Z2394,(R (R Z7550 u108 108) u119 119),Z2394,Z2394⟩,Z3649⟩,⟨⟨Z708,Z6082,Z708,Z708⟩,⟨Z1552,(R Z7026 u128 128),Z1552,Z1552⟩,(R u52 Z2663 52),Z4587⟩⟩,⟨⟨⟨Z35,Z5285,Z35,Z35⟩,⟨Z924,Z6656,Z924,Z924⟩,⟨(R u37 Z1974 37),Z7193,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z5570,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6784,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2244,(R Z7389 u118 118),Z2244,Z2244⟩,Z3394⟩,⟨⟨(R Z614 u108 108),Z5854,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1429 91),Z6917,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z7722 u128 128),Z2434,Z2434⟩,Z3746⟩,⟨⟨Z728,(R Z6157 u118 118),Z728,Z728⟩,⟨(R u91 Z1598 91),(R Z7052 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2776 u56 56),Z4945⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5361,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z973 91),Z6713,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),(R Z7263 u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3180⟩,⟨⟨Z485,Z5725,Z485,Z485⟩,⟨Z1324,(R Z6832 u108 108),Z1324,Z1324⟩,⟨(R u101 Z2317 101),Z7439,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3491⟩,⟨⟨Z671,Z5972,Z671,Z671⟩,⟨Z1502,(R Z6943 u118 118),Z1502,Z1502⟩,⟨Z2465,(R Z7789 u119 119),Z2465,Z2465⟩,Z3811⟩,⟨⟨Z765,(R Z6285 u119 119),Z765,Z765⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7077,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2934 121),Z5040⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5409,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1072 85),Z6734,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z2166 u108 108),Z7293,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z510,Z5772,Z510,Z510⟩,⟨(R u27 Z1377 27),(R (R Z6868 u108 108) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R Z7477 u119 119),Z2362,Z2362⟩,Z3598⟩,⟨⟨Z687,Z6032,Z687,Z687⟩,⟨Z1527,(R Z6990 u119 119),Z1527,Z1527⟩,⟨(R u52 Z2597 52),(R Z7836 u128 128),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3858⟩,⟨⟨(R u8 Z797 8),(R Z6398 u128 128),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1812 u97 97),(R Z7125 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u57 Z2950 57),Z5117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5190,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z6590 u118 118),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1895 101),(R Z7166 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z300,Z5494,Z300,Z300⟩,⟨Z1148,Z6764,Z1148,Z1148⟩,⟨Z2231,(R Z7367 u118 118),Z2231,Z2231⟩,Z3341⟩,⟨⟨Z588,Z5829,Z588,Z588⟩,⟨(R u27 Z1398 27),(R Z6900 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z7698 u108 108),Z2406,Z2406⟩,Z3665⟩,⟨⟨Z712,(R Z6094 u119 119),Z712,Z712⟩,⟨(R u27 Z1564 27),(R (R Z7034 u118 118) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R u52 Z2670 52) u56 56),Z4731⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,(R Z6680 u118 118),Z930,Z930⟩,⟨(R u101 Z1995 101),(R Z7199 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z5578,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z6790 u118 118),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2276,(R (R Z7396 u118 118) u128 128),Z2276,Z2276⟩,Z3413⟩,⟨⟨Z621,Z5861,Z621,Z621⟩,⟨(R Z1469 u21 21),(R Z6925 u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2439,(R (R Z7730 u118 118) u119 119),Z2439,Z2439⟩,Z3752⟩,⟨⟨Z739,(R Z6161 u119 119),Z739,Z739⟩,⟨(R Z1628 u24 24),Z7059,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2827 u56 56),Z5015⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5376,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z6717,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2118,(R (R Z7275 u108 108) u118 118),Z2118,Z2118⟩,Z3203⟩,⟨⟨Z495,Z5735,Z495,Z495⟩,⟨Z1345,(R Z6837 u119 119),Z1345,Z1345⟩,⟨Z2329,Z7455,Z2329,Z2329⟩,Z3539⟩,⟨⟨Z675,(R Z6004 u108 108),Z675,Z675⟩,⟨Z1509,Z6950,Z1509,Z1509⟩,⟨(R u121 Z2516 121),(R (R Z7796 u119 119) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3817⟩,⟨⟨Z771,Z6326,Z771,Z771⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7084,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 Z2938 121),Z5055⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5417,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6742,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2193,Z7301,Z2193,Z2193⟩,Z3265⟩,⟨⟨(R u91 Z544 91),Z5778,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R Z6873 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,(R Z7482 u128 128),Z2374,Z2374⟩,Z3613⟩,⟨⟨Z691,Z6044,Z691,Z691⟩,⟨Z1533,Z7004,Z1533,Z1533⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z7846 u118 118) u119 119),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3863⟩,⟨⟨Z810,(R Z6508 u108 108),Z810,Z810⟩,⟨(R Z1817 u97 97),Z7139,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2974 121),Z5149⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5214,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R Z6600 u128 128),Z906,Z906⟩,⟨(R u37 Z1913 37),Z7173,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z3075⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5501,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1173 u24 24),(R Z6772 u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2235,(R Z7378 u108 108),Z2235,Z2235⟩,Z3372⟩,⟨⟨Z593,Z5838,Z593,Z593⟩,⟨(R u27 Z1404 27),Z6906,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,(R Z7704 u128 128),Z2414,Z2414⟩,Z3716⟩,⟨⟨Z718,Z6104,Z718,Z718⟩,⟨(R u91 Z1584 91),Z7038,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z4914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z6701 u118 118) u119 119),Z935,Z935⟩,⟨(R u120 (R u104 Z2045 104) 120),Z7210,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,Z3161⟩,⟨⟨Z455,Z5671,Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6797,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R Z7404 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3434⟩,⟨⟨Z643,Z5872,Z643,Z643⟩,⟨(R u85 Z1481 85),(R Z6930 u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2447,(R Z7777 u108 108),Z2447,Z2447⟩,Z3762⟩,⟨⟨Z754,Z6174,Z754,Z754⟩,⟨(R Z1632 u24 24),(R Z7065 u118 118),(R Z1632 u24 24),(R Z1632 u24 24)⟩,Z2832,Z5021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5397,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z6725,Z1018,Z1018⟩,⟨Z2133,(R Z7280 u118 118),Z2133,Z2133⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z499,Z5746,Z499,Z499⟩,⟨Z1354,Z6851,Z1354,Z1354⟩,⟨Z2348,(R Z7460 u128 128),Z2348,Z2348⟩,Z3569⟩,⟨⟨Z679,(R Z6018 u118 118),Z679,Z679⟩,⟨Z1513,(R Z6956 u118 118),Z1513,Z1513⟩,⟨(R u121 Z2529 121),(R (R Z7822 u108 108) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3823⟩,⟨⟨Z775,(R Z6341 u119 119),Z775,Z775⟩,⟨Z1765,Z7090,Z1765,Z1765⟩,(R u121 Z2942 121),Z5076⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5443,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1113,(R Z6747 u128 128),Z1113,Z1113⟩,⟨(R Z2217 u108 108),(R Z7306 u128 128),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3271⟩,⟨⟨(R u91 Z554 91),Z5786,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R (R Z6881 u118 118) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2380 u102 102),(R Z7515 u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3617⟩,⟨⟨Z699,Z6059,Z699,Z699⟩,⟨Z1543,(R Z7016 u108 108),Z1543,Z1543⟩,(R u52 Z2649 52),Z3874⟩,⟨⟨Z822,Z6516,Z822,Z822⟩,⟨(R u52 Z1828 52),(R Z7144 u128 128),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2978 121),Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R (R Z6645 u108 108) u119 119),Z913,Z913⟩,⟨(R u37 Z1970 37),Z7182,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨⟨(R u8 Z355 8),Z5537,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u88 Z1180 88),(R Z6777 u119 119),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2240,Z7383,Z2240,Z2240⟩,Z3378⟩,⟨⟨Z605,Z5846,Z605,Z605⟩,⟨(R u91 Z1424 91),Z6912,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R (R Z7716 u108 108) u119 119),Z2430,Z2430⟩,Z3730⟩,⟨⟨Z722,(R Z6142 u108 108),Z722,Z722⟩,⟨(R u91 Z1591 91),Z7047,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 (R u85 Z2746 85) 101),Z4920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),(R (R Z6708 u118 118) u128 128),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u57 Z2067 57),(R Z7247 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3173⟩,⟨⟨Z480,Z5709,Z480,Z480⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6803 u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z7410 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3445⟩,⟨⟨(R Z666 u69 69),Z5958,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),Z6937,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2457 u40 40),Z7782,(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3795⟩,⟨⟨Z759,Z6236,Z759,Z759⟩,⟨(R u88 Z1649 88),Z7071,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z2930 121),Z5031⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5403,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R Z6730 u128 128),Z1029,Z1029⟩,⟨(R u98 Z2152 98),(R Z7286 u128 128),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3219⟩,⟨⟨Z505,Z5765,Z505,Z505⟩,⟨Z1358,(R Z6863 u108 108),Z1358,Z1358⟩,⟨Z2353,(R (R Z7472 u108 108) u119 119),Z2353,Z2353⟩,Z3575⟩,⟨⟨Z683,(R Z6023 u119 119),Z683,Z683⟩,⟨Z1520,(R Z6985 u108 108),Z1520,Z1520⟩,⟨(R u98 Z2577 98),(R (R (R Z7830 u108 108) u118 118) u119 119),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3835⟩,⟨⟨(R u8 Z785 8),(R Z6374 u108 108),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1791,Z7119,Z1791,Z1791⟩,Z2946,Z5085⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5462,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z6753,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨Z2222,(R Z7346 u108 108),Z2222,Z2222⟩,Z3280⟩,⟨⟨Z560,Z5793,Z560,Z560⟩,⟨(R u91 Z1390 91),Z6886,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2386,(R Z7521 u128 128),Z2386,Z2386⟩,Z3642⟩,⟨⟨Z704,(R Z6073 u108 108),Z704,Z704⟩,⟨Z1547,(R (R Z7021 u108 108) u128 128),Z1547,Z1547⟩,(R u52 Z2656 52),Z3883⟩,⟨⟨(R Z828 u72 72),(R Z6529 u128 128),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u104 Z1851 104),(R (R Z7156 u108 108) u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2982 121),Z5171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z6576 u108 108),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1883 37),(R Z7162 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5489,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1129 85),(R Z6761 u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2228,(R Z7363 u108 108),Z2228,Z2228⟩,Z3327⟩,⟨⟨Z581,Z5820,Z581,Z581⟩,⟨(R u27 Z1395 27),Z6896,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z7552,Z2401,Z2401⟩,Z3651⟩,⟨⟨Z709,Z6084,Z709,Z709⟩,⟨(R u27 Z1554 27),(R Z7028 u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2667 52),Z4653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R Z6665 u119 119),Z925,Z925⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7195 u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z411 1),Z5571,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z6786 u108 108),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2245,(R Z7390 u119 119),Z2245,Z2245⟩,Z3397⟩,⟨⟨(R Z615 u108 108),Z5855,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1430 91),Z6918,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z7724 u118 118),Z2435,Z2435⟩,Z3747⟩,⟨⟨Z733,(R Z6158 u118 118),Z733,Z733⟩,⟨Z1606,Z7053,Z1606,Z1606⟩,(R Z2777 u56 56),Z5002⟩⟩,⟨⟨⟨Z88,Z5366,Z88,Z88⟩,⟨(R u91 Z977 91),Z6714,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),(R Z7264 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3181⟩,⟨⟨Z486,Z5727,Z486,Z486⟩,⟨Z1329,Z6833,Z1329,Z1329⟩,⟨(R u101 Z2320 101),(R Z7441 u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3495⟩,⟨⟨Z672,Z5988,Z672,Z672⟩,⟨Z1504,(R Z6944 u119 119),Z1504,Z1504⟩,⟨(R u104 Z2470 104),(R Z7790 u128 128),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3813⟩,⟨⟨Z766,Z6294,Z766,Z766⟩,⟨(R u98 Z1752 98),(R Z7079 u118 118),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2935 121),Z5041⟩⟩,⟨⟨⟨Z165,Z5410,Z165,Z165⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6737,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2170,Z7296,Z2170,Z2170⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u27 Z518 27),Z5773,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z6869,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,(R Z7478 u128 128),Z2367,Z2367⟩,Z3602⟩,⟨⟨Z688,Z6038,Z688,Z688⟩,⟨Z1529,(R Z6991 u128 128),Z1529,Z1529⟩,⟨(R u52 Z2600 52),(R (R Z7840 u118 118) u119 119),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3859⟩,⟨⟨Z804,(R Z6400 u128 128),Z804,Z804⟩,⟨(R Z1813 u97 97),(R Z7126 u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u57 Z2952 57),Z5119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5191,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z6592 u118 118),Z883,Z883⟩,⟨(R u101 Z1896 101),(R (R Z7170 u118 118) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3052⟩,⟨⟨(R u8 Z308 8),Z5496,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1167,Z6765,Z1167,Z1167⟩,⟨Z2232,(R Z7368 u119 119),Z2232,Z2232⟩,Z3351⟩,⟨⟨Z590,Z5831,Z590,Z590⟩,⟨(R u27 Z1399 27),Z6901,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,Z7700,Z2407,Z2407⟩,Z3666⟩,⟨⟨Z713,(R Z6096 u119 119),Z713,Z713⟩,⟨(R u27 Z1565 27),(R (R Z7035 u118 118) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R u52 Z2672 52) u56 56),Z4911⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,(R Z6681 u119 119),Z931,Z931⟩,⟨(R u101 Z1997 101),(R Z7200 u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z5580,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z6791 u119 119),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u37 Z2278 37),(R (R Z7397 u119 119) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3415⟩,⟨⟨Z639,Z5866,Z639,Z639⟩,⟨(R u85 Z1475 85),Z6926,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2441,(R (R Z7731 u118 118) u128 128),Z2441,Z2441⟩,Z3754⟩,⟨⟨Z751,(R Z6162 u119 119),Z751,Z751⟩,⟨Z1629,(R Z7061 u108 108),Z1629,Z1629⟩,(R Z2829 u56 56),Z5016⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5377,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z6720,Z989,Z989⟩,⟨Z2121,(R (R Z7276 u108 108) u119 119),Z2121,Z2121⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z496,Z5736,Z496,Z496⟩,⟨Z1347,(R Z6838 u128 128),Z1347,Z1347⟩,⟨Z2336,Z7456,Z2336,Z2336⟩,Z3563⟩,⟨⟨Z676,Z6008,Z676,Z676⟩,⟨Z1510,(R Z6952 u108 108),Z1510,Z1510⟩,⟨(R u121 Z2519 121),(R Z7818 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3818⟩,⟨⟨Z772,Z6328,Z772,Z772⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7086,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 Z2939 121),Z5065⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5431,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6743,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2207,Z7302,Z2207,Z2207⟩,Z3267⟩,⟨⟨(R u91 Z546 91),Z5780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),(R Z6875 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2376 u102 102),(R (R Z7486 u118 118) u119 119),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3614⟩,⟨⟨Z692,Z6046,Z692,Z692⟩,⟨Z1536,(R Z7006 u118 118),Z1536,Z1536⟩,⟨(R Z2644 u116 116),(R (R Z7847 u118 118) u128 128),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3864⟩,⟨⟨Z813,Z6510,Z813,Z813⟩,⟨Z1818,Z7140,Z1818,Z1818⟩,(R u121 Z2975 121),Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z6636 u108 108),Z908,Z908⟩,⟨(R u37 Z1914 37),Z7177,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5502,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z6773,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨Z2236,(R (R Z7380 u108 108) u118 118),Z2236,Z2236⟩,Z3373⟩,⟨⟨Z596,Z5841,Z596,Z596⟩,⟨(R u91 Z1421 91),Z6908,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R Z7712 u108 108),Z2415,Z2415⟩,Z3726⟩,⟨⟨Z719,Z6110,Z719,Z719⟩,⟨(R u91 Z1585 91),Z7042,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2706 37),Z4915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),(R (R Z6702 u118 118) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z7242,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3166⟩,⟨⟨Z459,Z5693,Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6799 u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z7405,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3437⟩,⟨⟨Z647,(R Z5946 u119 119),Z647,Z647⟩,⟨(R u85 Z1482 85),(R Z6931 u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2448,(R (R Z7779 u108 108) u118 118),Z2448,Z2448⟩,Z3763⟩,⟨⟨Z755,Z6198,Z755,Z755⟩,⟨(R u88 Z1634 88),(R Z7066 u119 119),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u57 Z2915 57),Z5022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5400,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z6726,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2140,(R Z7281 u119 119),Z2140,Z2140⟩,(R Z3209 u118 118)⟩,⟨⟨Z500,Z5760,Z500,Z500⟩,⟨Z1355,(R Z6853 u118 118),Z1355,Z1355⟩,⟨Z2350,(R Z7468 u108 108),Z2350,Z2350⟩,Z3570⟩,⟨⟨Z680,(R Z6019 u118 118),Z680,Z680⟩,⟨Z1514,(R Z6957 u119 119),Z1514,Z1514⟩,⟨(R Z2537 u97 97),(R (R Z7824 u108 108) u118 118),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3824⟩,⟨⟨Z776,(R Z6344 u119 119),Z776,Z776⟩,⟨Z1786,(R Z7092 u118 118),Z1786,Z1786⟩,(R u121 Z2943 121),Z5078⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5451,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1114,Z6748,Z1114,Z1114⟩,⟨(R Z2219 u108 108),Z7309,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3274⟩,⟨⟨(R u91 Z555 91),Z5787,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R Z6882 u118 118) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2381 u102 102),Z7517,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3618⟩,⟨⟨Z700,Z6060,Z700,Z700⟩,⟨Z1544,(R Z7017 u108 108),Z1544,Z1544⟩,(R u52 Z2650 52),Z3875⟩,⟨⟨(R Z824 u72 72),(R Z6522 u118 118),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u52 Z1838 52),(R Z7152 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u121 Z2979 121),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z918,(R (R Z6647 u108 108) u119 119),Z918,Z918⟩,⟨(R u37 Z1971 37),(R Z7186 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u8 Z358 8),Z5550,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u88 Z1182 88),(R Z6778 u128 128),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2241,(R Z7385 u118 118),Z2241,Z2241⟩,Z3380⟩,⟨⟨Z608,Z5850,Z608,Z608⟩,⟨(R u91 Z1426 91),(R Z6914 u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,(R (R Z7717 u108 108) u128 128),Z2431,Z2431⟩,Z3742⟩,⟨⟨Z723,(R Z6144 u108 108),Z723,Z723⟩,⟨(R u91 Z1592 91),Z7048,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2771,Z4927⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5352,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z967 91),(R (R Z6709 u119 119) u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),(R Z7258 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3174⟩,⟨⟨Z481,Z5710,Z481,Z481⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6804 u119 119),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),Z7435,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3446⟩,⟨⟨(R Z668 u69 69),Z5966,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,(R Z6939 u108 108),Z1496,Z1496⟩,⟨Z2458,(R Z7785 u119 119),Z2458,Z2458⟩,Z3799⟩,⟨⟨Z760,(R Z6268 u108 108),Z760,Z760⟩,⟨(R Z1655 u128 128),Z7073,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2931 121),Z5033⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5405,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1032 88),Z6731,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u98 Z2160 98),(R (R Z7290 u118 118) u119 119),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3221⟩,⟨⟨Z506,Z5767,Z506,Z506⟩,⟨(R u27 Z1363 27),(R Z6864 u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2354,(R (R Z7473 u108 108) u128 128),Z2354,Z2354⟩,Z3589⟩,⟨⟨Z684,(R Z6024 u119 119),Z684,Z684⟩,⟨Z1521,Z6986,Z1521,Z1521⟩,⟨(R u98 Z2587 98),(R (R (R Z7831 u108 108) u118 118) u128 128),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3837⟩,⟨⟨Z787,(R Z6390 u118 118),Z787,Z787⟩,⟨Z1799,(R Z7121 u108 108),Z1799,Z1799⟩,(R u57 Z2947 57),Z5086⟩⟩,⟨⟨⟨Z247,Z5468,Z247,Z247⟩,⟨(R u88 (R u85 Z1123 85) 88),Z6755,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨Z2224,Z7347,Z2224,Z2224⟩,Z3283⟩,⟨⟨Z565,Z5799,Z565,Z565⟩,⟨(R u91 Z1391 91),Z6887,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z7532 u108 108),Z2388,Z2388⟩,Z3644⟩,⟨⟨Z705,(R Z6074 u108 108),Z705,Z705⟩,⟨Z1548,Z7022,Z1548,Z1548⟩,(R u52 Z2657 52),Z3887⟩,⟨⟨(R Z829 u72 72),(R Z6530 u128 128),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u104 (R u98 Z1857 98) 104),(R (R Z7157 u108 108) u128 128),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,(R u57 (R u27 Z3003 27) 57),Z5175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5184,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),Z6578,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),(R Z7164 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5491,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1132 88),(R Z6762 u119 119),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2229,Z7364,Z2229,Z2229⟩,Z3337⟩,⟨⟨Z583,Z5821,Z583,Z583⟩,⟨(R u27 Z1396 27),(R Z6898 u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,(R Z7558 u118 118),Z2403,Z2403⟩,Z3661⟩,⟨⟨Z710,(R Z6090 u118 118),Z710,Z710⟩,⟨(R u27 Z1558 27),(R Z7029 u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u52 Z2668 52) u56 56),Z4723⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5297,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z6668 u119 119),Z927,Z927⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7196,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z5572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6787,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2248,(R Z7391 u128 128),Z2248,Z2248⟩,Z3399⟩,⟨⟨(R Z616 u108 108),Z5856,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1447,Z6921,Z1447,Z1447⟩,⟨Z2436,(R Z7725 u119 119),Z2436,Z2436⟩,Z3749⟩,⟨⟨Z735,(R Z6159 u118 118),Z735,Z735⟩,⟨Z1622,Z7054,Z1622,Z1622⟩,(R Z2779 u56 56),Z5013⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5370,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z6715,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2112 u97 97),(R Z7272 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3184⟩,⟨⟨Z488,Z5729,Z488,Z488⟩,⟨Z1330,Z6834,Z1330,Z1330⟩,⟨(R u101 Z2322 101),(R Z7443 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3531⟩,⟨⟨Z673,Z5994,Z673,Z673⟩,⟨Z1507,(R Z6945 u128 128),Z1507,Z1507⟩,⟨(R u104 Z2476 104),(R (R Z7794 u118 118) u119 119),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3814⟩,⟨⟨Z768,Z6316,Z768,Z768⟩,⟨(R u98 Z1753 98),(R Z7080 u119 119),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u121 Z2936 121),Z5046⟩⟩,⟨⟨⟨Z175,Z5411,Z175,Z175⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6739,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2175,Z7298,Z2175,Z2175⟩,(R Z3260 u128 128)⟩,⟨⟨(R u27 Z522 27),Z5774,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R Z6871 u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R Z7480 u118 118),Z2368,Z2368⟩,Z3603⟩,⟨⟨Z689,Z6040,Z689,Z689⟩,⟨Z1531,(R Z7002 u108 108),Z1531,Z1531⟩,⟨(R u52 Z2604 52),(R (R Z7841 u118 118) u128 128),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3860⟩,⟨⟨Z807,Z6498,Z807,Z807⟩,⟨(R Z1814 u97 97),(R Z7127 u128 128),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u57 Z2955 57),Z5135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,(R Z6593 u119 119),Z896,Z896⟩,⟨(R u101 Z1901 101),(R (R Z7171 u118 118) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u52 Z3069 52)⟩,⟨⟨Z326,Z5498,Z326,Z326⟩,⟨Z1168,Z6768,Z1168,Z1168⟩,⟨Z2233,(R Z7369 u128 128),Z2233,Z2233⟩,Z3357⟩,⟨⟨Z591,Z5836,Z591,Z591⟩,⟨(R u27 Z1400 27),Z6902,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2409,(R Z7702 u118 118),Z2409,Z2409⟩,Z3670⟩,⟨⟨Z715,(R Z6098 u128 128),Z715,Z715⟩,⟨(R u27 Z1572 27),(R (R Z7036 u119 119) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u52 Z2673 52) u56 56),Z4912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R Z6686 u128 128),Z932,Z932⟩,⟨(R u101 Z1999 101),Z7206,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z447 65),Z5616,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R Z6792 u128 128),Z1254,Z1254⟩,⟨(R u37 Z2281 37),Z7400,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3417⟩,⟨⟨Z640,Z5867,Z640,Z640⟩,⟨Z1476,Z6927,Z1476,Z1476⟩,⟨Z2442,(R (R Z7732 u119 119) u128 128),Z2442,Z2442⟩,Z3756⟩,⟨⟨Z752,(R Z6164 u119 119),Z752,Z752⟩,⟨(R Z1630 u24 24),Z7062,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2830 u56 56),Z5018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5379,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 Z1005 52),Z6722,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2129,(R (R Z7277 u108 108) u128 128),Z2129,Z2129⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z497,Z5737,Z497,Z497⟩,⟨Z1350,(R Z6849 u108 108),Z1350,Z1350⟩,⟨Z2341,(R Z7458 u118 118),Z2341,Z2341⟩,Z3564⟩,⟨⟨Z677,Z6012,Z677,Z677⟩,⟨Z1511,Z6953,Z1511,Z1511⟩,⟨(R u121 Z2523 121),(R (R Z7820 u108 108) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3820⟩,⟨⟨Z773,(R Z6338 u118 118),Z773,Z773⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z7088 u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2940 121),Z5066⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5432,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1095,(R Z6745 u118 118),Z1095,Z1095⟩,⟨Z2209,(R Z7304 u118 118),Z2209,Z2209⟩,Z3268⟩,⟨⟨(R u91 Z548 91),Z5781,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),(R Z6876 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2377 u102 102),(R (R Z7487 u118 118) u128 128),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3615⟩,⟨⟨Z697,Z6057,Z697,Z697⟩,⟨Z1537,(R Z7007 u119 119),Z1537,Z1537⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z7848 u119 119) u128 128),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3866⟩,⟨⟨Z815,Z6512,Z815,Z815⟩,⟨(R u52 Z1826 52),(R Z7142 u118 118),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z2976 121),Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z6642 u108 108) u118 118),Z909,Z909⟩,⟨(R u37 Z1915 37),Z7179,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5506,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6774,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨Z2238,(R (R Z7381 u108 108) u119 119),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z602,Z5844,Z602,Z602⟩,⟨(R u91 Z1422 91),(R Z6910 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,(R Z7713 u108 108),Z2424,Z2424⟩,Z3727⟩,⟨⟨Z720,Z6112,Z720,Z720⟩,⟨(R u91 Z1586 91),Z7044,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2708 37),Z4916⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5340,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z945 27),(R (R Z6704 u118 118) u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z7243,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,Z3170⟩,⟨⟨Z475,Z5695,Z475,Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6800,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),Z7406,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3441⟩,⟨⟨Z660,Z5954,Z660,Z660⟩,⟨Z1483,Z6932,Z1483,Z1483⟩,⟨Z2451,(R (R Z7780 u108 108) u119 119),Z2451,Z2451⟩,Z3764⟩,⟨⟨Z757,(R Z6225 u119 119),Z757,Z757⟩,⟨(R u88 Z1640 88),(R Z7067 u128 128),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u57 Z2918 57),Z5026⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5401,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1026 88),(R Z6728 u118 118),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u98 Z2148 98),(R Z7282 u128 128),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z501,Z5761,Z501,Z501⟩,⟨Z1356,(R Z6854 u119 119),Z1356,Z1356⟩,⟨Z2351,(R Z7469 u108 108),Z2351,Z2351⟩,Z3572⟩,⟨⟨Z681,(R Z6021 u119 119),Z681,Z681⟩,⟨Z1515,(R Z6958 u128 128),Z1515,Z1515⟩,⟨Z2541,(R (R Z7825 u108 108) u119 119),Z2541,Z2541⟩,Z3830⟩,⟨⟨Z777,Z6358,Z777,Z777⟩,⟨Z1787,(R Z7093 u119 119),Z1787,Z1787⟩,(R u121 Z2944 121),Z5082⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5452,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z6749,Z1115,Z1115⟩,⟨(R Z2220 u108 108),Z7315,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3276⟩,⟨⟨(R u91 Z557 91),Z5788,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R (R Z6883 u119 119) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R Z7519 u118 118),Z2382,Z2382⟩,Z3619⟩,⟨⟨Z701,Z6066,Z701,Z701⟩,⟨Z1545,(R (R Z7019 u108 108) u118 118),Z1545,Z1545⟩,(R u52 Z2651 52),Z3879⟩,⟨⟨(R Z825 u72 72),(R Z6524 u118 118),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z7153 u108 108),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R u121 Z2980 121),Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R (R Z6648 u108 108) u119 119),Z920,Z920⟩,⟨(R u37 Z1972 37),(R Z7187 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u8 Z364 8),Z5559,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6779,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2242,(R Z7386 u119 119),Z2242,Z2242⟩,Z3384⟩,⟨⟨Z612,Z5851,Z612,Z612⟩,⟨(R u91 Z1427 91),(R Z6915 u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z7718,Z2432,Z2432⟩,Z3743⟩,⟨⟨Z724,Z6148,Z724,Z724⟩,⟨(R u91 Z1596 91),(R Z7050 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2774 u56 56),Z4934⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),(R (R Z6710 u119 119) u128 128),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2096 121),Z7259,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3175⟩,⟨⟨Z482,Z5714,Z482,Z482⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6805 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z7437 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3449⟩,⟨⟨(R Z669 u69 69),Z5968,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6940,Z1500,Z1500⟩,⟨(R Z2461 u40 40),(R Z7786 u128 128),(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3800⟩,⟨⟨Z761,Z6270,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7075 u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2932 121),Z5037⟩⟩,⟨⟨⟨Z139,Z5406,Z139,Z139⟩,⟨(R Z1039 u116 116),Z6732,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z2161 98),(R (R Z7291 u118 118) u128 128),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3231⟩,⟨⟨Z507,Z5769,Z507,Z507⟩,⟨(R u27 Z1365 27),(R (R Z6866 u108 108) u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2355,Z7474,Z2355,Z2355⟩,Z3591⟩,⟨⟨Z685,(R Z6026 u128 128),Z685,Z685⟩,⟨Z1525,Z6987,Z1525,Z1525⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R (R Z7832 u108 108) u119 119) u128 128),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3841⟩,⟨⟨Z793,(R Z6393 u119 119),Z793,Z793⟩,⟨Z1800,Z7122,Z1800,Z1800⟩,(R u57 Z2948 57),Z5097⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5472,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 (R u85 Z1124 85) 88),(R Z6757 u108 108),(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨Z2225,(R Z7350 u118 118),Z2225,Z2225⟩,(R Z3285 u56 56)⟩,⟨⟨Z576,Z5800,Z576,Z576⟩,⟨(R u91 Z1392 91),Z6892,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,(R Z7538 u128 128),Z2389,Z2389⟩,Z3645⟩,⟨⟨Z706,(R Z6076 u108 108),Z706,Z706⟩,⟨Z1550,(R Z7024 u118 118),Z1550,Z1550⟩,(R u52 Z2661 52),Z3888⟩,⟨⟨(R u1 Z833 1),(R Z6531 u128 128),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1874 37),Z7158,(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R u57 (R u27 Z3012 27) 57),Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6580,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1888 37),(R Z7165 u119 119),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5493,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1135 88),(R Z6763 u128 128),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2230,Z7365,Z2230,Z2230⟩,Z3339⟩,⟨⟨Z587,Z5822,Z587,Z587⟩,⟨(R u27 Z1397 27),(R Z6899 u119 119),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R Z7560 u128 128),Z2404,Z2404⟩,Z3663⟩,⟨⟨Z711,(R Z6093 u119 119),Z711,Z711⟩,⟨(R u27 Z1559 27),(R Z7030 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u52 Z2669 52) u56 56),Z4727⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R Z6672 u128 128),Z929,Z929⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7197,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z437 65),Z5574,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6788,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2249,(R (R Z7395 u118 118) u119 119),Z2249,Z2249⟩,Z3412⟩,⟨⟨(R Z617 u108 108),Z5860,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1457,Z6923,Z1457,Z1457⟩,⟨Z2438,(R Z7726 u128 128),Z2438,Z2438⟩,Z3750⟩,⟨⟨Z738,(R Z6160 u118 118),Z738,Z738⟩,⟨(R Z1627 u24 24),Z7057,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2824,Z5014⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5372,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z6716,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2117,(R Z7273 u108 108),Z2117,Z2117⟩,Z3194⟩,⟨⟨Z489,Z5733,Z489,Z489⟩,⟨Z1344,(R Z6836 u118 118),Z1344,Z1344⟩,⟨Z2325,(R Z7454 u108 108),Z2325,Z2325⟩,Z3538⟩,⟨⟨Z674,(R Z6002 u108 108),Z674,Z674⟩,⟨Z1508,Z6948,Z1508,Z1508⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7795 u118 118) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3816⟩,⟨⟨Z770,(R Z6324 u108 108),Z770,Z770⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7081 u128 128),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u121 Z2937 121),Z5048⟩⟩,⟨⟨⟨Z181,Z5415,Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6741 u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2188,(R Z7300 u108 108),Z2188,Z2188⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u91 Z541 91),Z5776,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R Z6872 u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,(R Z7481 u119 119),Z2371,Z2371⟩,Z3604⟩,⟨⟨Z690,Z6042,Z690,Z690⟩,⟨Z1532,Z7003,Z1532,Z1532⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R Z7842 u119 119) u128 128),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3861⟩,⟨⟨Z809,(R Z6506 u108 108),Z809,Z809⟩,⟨(R Z1815 u97 97),(R Z7138 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2973 121),Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5205,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,(R Z6598 u128 128),Z901,Z901⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R Z7172 u119 119) u128 128),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u52 Z3070 52)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5500,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1170 u21 21) u24 24),Z6770,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨Z2234,(R Z7377 u108 108),Z2234,Z2234⟩,Z3359⟩,⟨⟨Z592,Z5837,Z592,Z592⟩,⟨(R u27 Z1401 27),Z6903,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,(R Z7703 u119 119),Z2412,Z2412⟩,Z3713⟩,⟨⟨Z716,(R Z6100 u128 128),Z716,Z716⟩,⟨(R u91 Z1580 91),Z7037,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z4913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5324,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R Z6688 u128 128),Z934,Z934⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z7208 u108 108),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,Z3158⟩,⟨⟨(R u65 Z450 65),Z5630,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6795,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z7402,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3420⟩,⟨⟨Z642,Z5868,Z642,Z642⟩,⟨Z1477,(R Z6929 u118 118),Z1477,Z1477⟩,⟨Z2445,(R Z7776 u108 108),Z2445,Z2445⟩,Z3757⟩,⟨⟨Z753,(R Z6168 u128 128),Z753,Z753⟩,⟨(R Z1631 u24 24),Z7063,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2831 u56 56),Z5020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5381,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1016 88),(R Z6724 u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2130,Z7278,Z2130,Z2130⟩,(R Z3207 u128 128)⟩,⟨⟨Z498,Z5744,Z498,Z498⟩,⟨Z1353,Z6850,Z1353,Z1353⟩,⟨Z2345,(R Z7459 u119 119),Z2345,Z2345⟩,Z3566⟩,⟨⟨Z678,(R Z6017 u118 118),Z678,Z678⟩,⟨Z1512,Z6954,Z1512,Z1512⟩,⟨(R u121 Z2525 121),(R (R Z7821 u108 108) u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3822⟩,⟨⟨Z774,(R Z6340 u118 118),Z774,Z774⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7089,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2941 121),Z5072⟩⟩,⟨⟨⟨Z191,Z5441,Z191,Z191⟩,⟨Z1112,(R Z6746 u119 119),Z1112,Z1112⟩,⟨Z2214,(R Z7305 u119 119),Z2214,Z2214⟩,Z3270⟩,⟨⟨(R u91 Z550 91),Z5782,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R Z6877 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2379 u102 102),(R (R Z7488 u119 119) u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3616⟩,⟨⟨Z698,Z6058,Z698,Z698⟩,⟨Z1539,(R Z7008 u128 128),Z1539,Z1539⟩,⟨(R Z2646 u119 119),(R (R (R Z7852 u118 118) u119 119) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3868⟩,⟨⟨Z816,Z6514,Z816,Z816⟩,⟨Z1827,(R Z7143 u119 119),Z1827,Z1827⟩,(R u121 Z2977 121),Z5154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5269,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R (R Z6644 u108 108) u118 118),Z911,Z911⟩,⟨(R u37 Z1969 37),(R Z7181 u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u8 Z354 8),Z5507,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u88 (R u85 Z1177 85) 88),(R Z6776 u118 118),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨Z2239,(R (R Z7382 u108 108) u128 128),Z2239,Z2239⟩,Z3376⟩,⟨⟨Z603,Z5845,Z603,Z603⟩,⟨(R u91 Z1423 91),Z6911,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R (R Z7715 u108 108) u118 118),Z2429,Z2429⟩,Z3729⟩,⟨⟨Z721,Z6114,Z721,Z721⟩,⟨(R u91 Z1590 91),(R Z7046 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 (R u85 Z2745 85) 101),Z4918⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z954 27),(R (R Z6706 u118 118) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2064,(R Z7245 u118 118),Z2064,Z2064⟩,Z3172⟩,⟨⟨Z478,Z5700,Z478,Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6801,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R Z7408 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3443⟩,⟨⟨(R Z665 u69 69),Z5956,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1487 85),Z6935,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2454,(R (R Z7781 u108 108) u128 128),Z2454,Z2454⟩,Z3794⟩,⟨⟨Z758,Z6234,Z758,Z758⟩,⟨(R u88 Z1646 88),Z7068,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u57 Z2929 57),Z5029⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5402,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1027 88),(R Z6729 u119 119),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2150,(R Z7285 u119 119),Z2150,Z2150⟩,Z3211⟩,⟨⟨Z504,Z5763,Z504,Z504⟩,⟨Z1357,(R Z6855 u128 128),Z1357,Z1357⟩,⟨Z2352,(R (R Z7471 u108 108) u118 118),Z2352,Z2352⟩,Z3574⟩,⟨⟨Z682,(R Z6022 u119 119),Z682,Z682⟩,⟨Z1516,Z6983,Z1516,Z1516⟩,⟨(R u52 Z2554 52),(R (R Z7826 u108 108) u128 128),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3833⟩,⟨⟨Z783,Z6366,Z783,Z783⟩,⟨Z1788,(R Z7094 u128 128),Z1788,Z1788⟩,(R u121 Z2945 121),Z5083⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5461,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1116 u21 21) u24 24),Z6750,(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,⟨(R Z2221 u108 108),Z7344,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3277⟩,⟨⟨(R u91 Z558 91),Z5789,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),Z6884,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2385,(R Z7520 u119 119),Z2385,Z2385⟩,Z3620⟩,⟨⟨Z703,Z6068,Z703,Z703⟩,⟨Z1546,(R (R Z7020 u108 108) u119 119),Z1546,Z1546⟩,(R u52 Z2655 52),Z3881⟩,⟨⟨(R Z827 u72 72),(R Z6525 u119 119),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u98 Z1848 98),(R (R Z7155 u108 108) u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2981 121),Z5169⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5276,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z923,(R (R Z6652 u108 108) u128 128),Z923,Z923⟩,⟨(R u37 Z1973 37),Z7191,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z5569,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u88 Z1232 88),Z6782,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2243,(R Z7387 u128 128),Z2243,Z2243⟩,Z3390⟩,⟨⟨(R Z613 u108 108),Z5852,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1428 91),(R Z6916 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,(R Z7720 u118 118),Z2433,Z2433⟩,Z3745⟩,⟨⟨Z726,Z6152,Z726,Z726⟩,⟨(R u91 Z1597 91),(R Z7051 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2775 u56 56),Z4942⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5360,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z971 91),(R (R Z6712 u119 119) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2100 121),Z7260,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3178⟩,⟨⟨Z484,Z5716,Z484,Z484⟩,⟨Z1307,Z6830,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z7438,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3452⟩,⟨⟨(R Z670 u69 69),Z5970,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6941,Z1501,Z1501⟩,⟨(R u104 Z2463 104),(R Z7788 u118 118),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3810⟩,⟨⟨Z764,Z6272,Z764,Z764⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7076,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2933 121),Z5039⟩⟩,⟨⟨⟨Z141,Z5407,Z141,Z141⟩,⟨(R u85 Z1070 85),Z6733,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z2163 98),(R (R Z7292 u119 119) u128 128),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3233⟩,⟨⟨Z509,Z5771,Z509,Z509⟩,⟨(R u27 Z1372 27),(R (R Z6867 u108 108) u119 119),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2356,(R Z7476 u118 118),Z2356,Z2356⟩,Z3596⟩,⟨⟨Z686,Z6030,Z686,Z686⟩,⟨Z1526,(R Z6989 u118 118),Z1526,Z1526⟩,⟨Z2594,(R Z7835 u119 119),Z2594,Z2594⟩,Z3854⟩,⟨⟨Z796,(R Z6394 u119 119),Z796,Z796⟩,⟨Z1811,Z7123,Z1811,Z1811⟩,(R u57 Z2949 57),Z5099⟩⟩,⟨⟨⟨Z272,Z5481,Z272,Z272⟩,⟨(R u85 Z1126 85),Z6758,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2226,(R Z7351 u119 119),Z2226,Z2226⟩,Z3323⟩,⟨⟨Z578,Z5808,Z578,Z578⟩,⟨(R u91 Z1393 91),(R Z6894 u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,(R Z7547 u108 108),Z2392,Z2392⟩,Z3647⟩,⟨⟨Z707,Z6080,Z707,Z707⟩,⟨Z1551,(R Z7025 u119 119),Z1551,Z1551⟩,(R u52 Z2662 52),Z3891⟩,⟨⟨(R u1 Z840 1),(R Z6532 u128 128),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 Z1875 37),(R Z7160 u118 118),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u57 (R u27 Z3014 27) 57),Z5177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23688 ok23688)
