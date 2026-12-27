import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s31612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 8191246178216592326704) (lf 57349)) (node (lf 88255274414894044026257412) (lf 9150593959243499175976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 16576610346) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642313) (lf 96762392346636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 352267) (lf 3244381) (lf 130849266401360) (lf 352267)) (node (lf 26941055131685) (lf 8855337974269622157364) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 1112516666208354398) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856913457) (lf 738671708118220820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 1080949679992627228) (lf 10671546503) (lf 10671546503)) (node (lf 434227) (lf 8855473108646722584676) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 738665111585325064) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 738678302637850656) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 16576643084) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 1044909887589253128) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 90167201579044) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335429) (lf 3260715) (lf 1071953475720118320) (lf 1335429)) (node (lf 8412526037914533249156) (lf 7084387488397454164012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 135801497911344) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899561) (lf 108857020432396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219401) (lf 3211625) (lf 122052099670104) (lf 5436219401)) (node (lf 33538124849165) (lf 9150593972437638709312) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 74772964802568) (lf 876635) (lf 876635)) (node (lf 141303419363505) (lf 81369766690836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122774184073) (lf 1080987063388209163) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 806234502379896840) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087635) (lf 1152996279987814408) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 6936768493214165762080) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282395) (lf 8855337961075482624028) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 140754065293324) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 738675003700232204) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 891802893421166628) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1220741) (lf 3326269) (lf 9445804919216218685488) (lf 1220741)) (node (lf 1384489) (lf 9371846803936382615596) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 108859637760070) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 122052099637260) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 8486529204579442917448) (lf 11879702695) (lf 11879702695)) (node (lf 117661972979858) (lf 5903651732698609958920) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056419) (lf 720660610022637594) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 8412490000317058220056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 1112511162878771208) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8560136001704948105224) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768189) (lf 891800692518862880) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4362346527) (lf 9150666010240467468316) (lf 4362346527) (lf 4362346527)) (node (lf 68723570745373) (lf 1112485875721568288) (lf 68723570745373) (lf 68723570745373)) (node (lf 61029808365639) (lf 891800691847462924) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482761497348356702400) (lf 96762392346666) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2751668233) (lf 3244363) (lf 999907975236288582) (lf 2751668233)) (node (lf 128104447385737) (lf 8855473077860397006892) (lf 128104447385737) (lf 128104447385737)) (node (lf 56630687899719) (lf 135804584968272) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567638062) (lf 5903651739295679725588) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 91882494649641645491191848) (lf 8855446079352376918102) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122609976533143) (lf 6493974564656153624584) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 846761398515499034) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 8855401009271242670104) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 12012830732) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 1071931485487497224) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 1044923081460219936) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008894837821505688) (lf 8855211866882985787432) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697948) (lf 98417297195044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243941) (lf 999889283538255884) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244301) (lf 122052099571754) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3293467) (lf 9445624775231123537968) (lf 548869)) (node (lf 99517413499043) (lf 9150611973642008690728) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 127555362160682) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205487820872) (lf 1044931877552914444) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1294470) (lf 3162463) (lf 7248511056) (lf 1294470)) (node (lf 33538124898341) (lf 8486367067296275890234) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 1112519965414375528) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695761) (lf 7305703368091958116372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 1008900880973979692) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 9298276037806919712880) (lf 1482931) (lf 1482931)) (node (lf 66526963769417) (lf 738665112927502344) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621024345) (lf 8191093047033168429088) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 846764701413228692) (lf 7084360458003596869660) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576050203) (lf 135804584968204) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010214945) (lf 720657306387382284) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590897) (lf 792723700276658212) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 89070240841860) (lf 3440943) (lf 96764271755312) (lf 89070240841860)) (node (lf 3154452519) (lf 7379562415175108132908) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 98418102730800) (lf 141300197744801) (lf 141300197744801)) (node (lf 9150666052579048063144) (lf 1044943972181000204) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1225023082331373576) (lf 3195245) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 103915728511141) (lf 9150666030031676768320) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1071931485486940168) (lf 7449747535) (lf 7449747535)) (node (lf 140753663492272) (lf 81371108868116) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 101715094446217) (lf 7822122132363240767512) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322458773) (lf 891787497708085256) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255135771) (lf 792708307113869320) (lf 8255135771) (lf 8255135771)) (node (lf 17114833147) (lf 792721501521838112) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966595743) (lf 8265105201110486532124) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860085) (lf 135799618797588) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604255219359170596) (lf 891797393312530444) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304224751841) (lf 999889283538616356) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 891816087560699964) (lf 4764917767)) (node (lf 57727649128457) (lf 9150539918246993887276) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602263833815416992) (lf 1112511167039520838) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788191944845590572) (lf 122052099670028) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 9150620998433449492552) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 6936669400828223897608) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 792718200034115610) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 8264925054926368129048) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 135798813720584) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 891787498916200456) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140754468946108) (lf 8560181050895361425440) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 6509830173) (lf 9372062967922403770396) (lf 6509830173) (lf 6509830173)) (node (lf 106115557187741) (lf 87968916832288) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777095) (lf 999887084514967564) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293443) (lf 1044931877552914474) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370119) (lf 3178833) (lf 1153030364848586822) (lf 110511187370119)) (node (lf 128105521160329) (lf 9372062976718496792620) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821735768159698950) (lf 135805256138832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 693635712649740308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 9150621006130030886998) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 720650713075810312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 891797395863027738) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 9298167903037351002136) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 103366105989132) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 1044909887320686600) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 1044923081460252704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1335331) (lf 8412616109902717845544) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 1044933530847346724) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 96760244813836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 140746078945322) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 1044931877553176624) (lf 548871)) (node (lf 125905692598437) (lf 7084333445201925619756) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 135805658841130) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789404901) (lf 891816085010481164) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214699017) (lf 3293535) (lf 122053039210576) (lf 2214699017)) (node (lf 59927477723179) (lf 9298167921729048674362) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 720650709317550088) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722499121) (lf 8560081965106489327636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48929945329673) (lf 1080962874132037643) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 74770213339144) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 891787497708011528) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303956283577) (lf 792721498568998944) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103364831715476) (lf 8264979100320919928860) (lf 103364831715476) (lf 103364831715476)) (node (lf 138001394393243) (lf 135805256138764) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668512) (lf 846758097832804364) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889525313) (lf 792723701618835492) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 999895881548021808) (lf 2483101701)) (node (lf 11342766215) (lf 9298023798844391161900) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 891816092325429308) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742819) (lf 5906235404) (lf 7315742819) (lf 7315742819))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 12617908397) (lf 7896161336625625464904) (lf 12617908397) (lf 12617908397)) (node (lf 7583965263) (lf 6493920521460625080328) (lf 7583965263) (lf 7583965263)) (node (lf 2056437) (lf 6493974574551758274586) (lf 2056437) (lf 2056437))) (node (node (lf 828746454143238280) (lf 8264898033328603856920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002839869819446395028) (lf 74772159815688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 792708308456046600) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 9445525687243228184608) (lf 2072701) (lf 2072701))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977629) (lf 1112497969947000858) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 999883785980035084) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250849) (lf 1044925280483475492) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 103360267681852) (lf 11208302727)) (node (lf 97318121824393) (lf 8486511174787770613804) (lf 97318121824393) (lf 97318121824393)) (node (lf 1745097) (lf 1112519963132674118) (lf 1745097) (lf 1745097)) (node (lf 69826572574827) (lf 1044957166320730124) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 8265105231896812109908) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416725) (lf 693629115579973640) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 7305703371390492999706) (lf 8389599349) (lf 8389599349))) (node (node (lf 102265185861787) (lf 8412616101106624823320) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564823) (lf 98416222961676) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 891787500258377736) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 87967104892960) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357631641) (lf 8855211861385427648542) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 1044933530578911264) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143526567) (lf 1153009474127265804) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 103359462211626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3293521) (lf 999907976175927366) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 9150593962542034059310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117661167575174) (lf 135805658841168) (lf 117661167575174) (lf 117661167575174)) (node (lf 1144046262788341934) (lf 7305631310497920057364) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5838659603) (lf 3342721) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607917) (lf 8855464099248444571744) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 720650714417987592) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443416757) (lf 999883785980477466) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521685) (lf 9150341751067296202780) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 135802974158860) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 999873890375925768) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 8781650066171335786528) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235063971) (lf 7896161319033439420456) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 98418102239274) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 5905924108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195157) (lf 846773492874969136) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3326245) (lf 96763197980720) (lf 548899)) (node (lf 125906229502117) (lf 7379508371979579588652) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 96762392371248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 999902477677985804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088333) (lf 3195235) (lf 1071984262045827152) (lf 5436088333)) (node (lf 59926672416805) (lf 8855392024062220468288) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 846751500762972168) (lf 876623) (lf 876623)) (node (lf 70926083956785) (lf 846758099175309332) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84628054252200188107210772) (lf 1008916274136809539) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568025198314593337380) (lf 806229004821676040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 999873890375516168) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 999887084515049504) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551816850933027127318) (lf 8855301932278463594524) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1126004372998078618) (lf 130853897093132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106993846205060452603936802) (lf 1044916484389896204) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926084087873) (lf 846766897147379748) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 8781695110963702595632) (lf 10000343173)) (node (lf 11745419399) (lf 8412616112101741101100) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 135802303152188) (lf 141300197695665) (lf 141300197695665)) (node (lf 68727060930667) (lf 7248412684) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161240211) (lf 3260783) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060971) (lf 8265105225299742343240) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396716473473078771784) (lf 666607517815701512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056439) (lf 720660608680460314) (lf 2056439) (lf 2056439))) (node (node (lf 32437539397651) (lf 7084324427007554584600) (lf 32437539397651) (lf 32437539397651)) (node (lf 466967) (lf 98415418212360) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 846751502105542664) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889361469) (lf 846764697050382368) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 1112511164086730778) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 738678302235164684) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 8560289139485441769508) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1630343) (lf 3293511) (lf 1071960072789819452) (lf 1630343)) (node (lf 97318121808009) (lf 9371954890327439704108) (lf 97318121808009) (lf 97318121808009)) (node (lf 15369576581) (lf 16576643152) (lf 15369576581) (lf 15369576581)) (node (lf 69826438324327) (lf 1071984262045827084) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477613) (lf 8855446078252865290324) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 8781343808202534502408) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 8560081968405024210970) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 7896161310237346398232) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023575) (lf 98417028366348) (lf 2023575) (lf 2023575)) (node (lf 139653010940118) (lf 74772965359624) (lf 139653010940118) (lf 139653010940118)) (node (lf 115457138711704186634616894) (lf 1071944679627030560) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863938201) (lf 8855473070163815612446) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971885) (lf 98417296883748) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076843046387410583718) (lf 891802890870751244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 108858899480618) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379454317793297612932) (lf 3277145) (lf 6174736464) (lf 7379454317793297612932)) (node (lf 90068884532267570048622602) (lf 9297996781644673400884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852103) (lf 135805256138840) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926084202605) (lf 8560009907512451268628) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893319) (lf 1008889885857701912) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880044) (lf 9298240000213807661152) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287348761) (lf 6493992579054663139336) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040503) (lf 1153006175592775706) (lf 1040503) (lf 1040503))) (node (node (lf 33537050976269) (lf 7822194192156302082076) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 16576544780) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313305) (lf 1152996279988224008) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023841377) (lf 1071944679627259936) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528357437477) (lf 8265105207707556298792) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 5369126954) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227497) (lf 7248101388) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408153) (lf 8781496952580097933360) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 8560181059691454447664) (lf 90117)) (node (lf 95119098552483) (lf 9298167911833444024360) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 12013240362) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 96762929217548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1946263557) (lf 3277149) (lf 140746079010896) (lf 1946263557)) (node (lf 33538393350187) (lf 8855401024664405458996) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259986953) (lf 135804585082974) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084202577) (lf 8560027921910960783380) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429708439) (lf 774706001822973982) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 9150621013826612281444) (lf 483379) (lf 483379)) (node (lf 53332287332377) (lf 738665111853760520) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638235) (lf 9297933718055750565916) (lf 103914654638235) (lf 103914654638235)) (node (lf 9150449853405299277976) (lf 122052099334156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010280529) (lf 1071931485487726600) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023743073) (lf 6936768495413189017636) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1153018270220746800) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7379535393577343860780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 135801497944112) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803273) (lf 108857557303308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436219425) (lf 3228009) (lf 140746079043672) (lf 5436219425)) (node (lf 59927477723173) (lf 9298167925027583557696) (lf 59927477723173) (lf 59927477723173)) (node (lf 12175328519692063621130) (lf 999873890375270408) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419314353) (lf 81370035126292) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88520954929289) (lf 1080987063388209219) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 98415417835528) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255168603) (lf 6936768480020026228744) (lf 8255168603) (lf 8255168603)) (node (lf 8389615707) (lf 7305703374689027883040) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606352326811) (lf 8265096193911231774748) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 1112485874916261908) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430972003) (lf 84665214124044) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358969569) (lf 8781541981979301953572) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1351813) (lf 3350935) (lf 891816085681651772) (lf 1351813)) (node (lf 26940786647049) (lf 7896161321232462676012) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 135802974240838) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 127550328864780) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 8855464086054305038408) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 6051225685288554807304) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 8781370839695903424538) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 8855211858086892765208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 1044933528968298504) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 846751503984590856) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 891800693055733792) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830175) (lf 9298239962830412316700) (lf 6509830175) (lf 6509830175)) (node (lf 95509714830349899919622172) (lf 1112497970349654048) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214782563847118798886) (lf 87966299193356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162371) (lf 96762929217578) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899282953) (lf 3260747) (lf 1044943972181082182) (lf 4899282953)) (node (lf 101716705222793) (lf 9150666019036560490540) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 127550328799283) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203907735783) (lf 6936669407425293664276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 9150593984532266614870) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951430) (lf 6936696422425988169736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 891797393983979546) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 9150548914451132366872) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639541) (lf 16576233484) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051161) (lf 1152996279988125704) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358756543) (lf 87968178700320) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079196) (lf 9297933724652820332584) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401632412) (lf 135800692539428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500755045) (lf 1044925280483049484) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260685) (lf 127550328799274) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3326235) (lf 96762929479728) (lf 90119)) (node (lf 125905692565667) (lf 8855473075661373751336) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 135805256138794) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 96764271394828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1425542) (lf 3211615) (lf 130849266434128) (lf 1425542)) (node (lf 24741897609229) (lf 9298023806540972556346) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 135805658841196) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722695729) (lf 792714903646765076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945346057) (lf 1035922479140855852) (lf 48929945346057) (lf 48929945346057)) (node (lf 1532083) (lf 9372063014101892137072) (lf 1532083) (lf 1532083)) (node (lf 53332287234073) (lf 8781388844198808289288) (lf 53332287234073) (lf 53332287234073)) (node (lf 66527500640313) (lf 8560027928508030550048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87971467575444) (lf 8855247889082935050268) (lf 87971467575444) (lf 87971467575444)) (node (lf 94905178124558541550665754) (lf 127550328561676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490593) (lf 738671705165299724) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590881) (lf 792723700545093668) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1071953475720151088) (lf 1089541)) (node (lf 6912598055) (lf 7896071249239915102252) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 135801498075184) (lf 106115557171377) (lf 106115557171377)) (node (lf 9150634525732254580904) (lf 108858899480588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 103365905588388) (lf 9298239982621621616704) (lf 103365905588388) (lf 103365905588388)) (node (lf 6375989319) (lf 1152996279987568648) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 1071938082557263892) (lf 958563) (lf 958563))) (node (node (lf 101715631349897) (lf 8264843990133075312664) (lf 101715631349897) (lf 101715631349897)) (node (lf 6936804533563976614036) (lf 891811141637423112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825608357357961242) (lf 792708307382304776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 8191147090228696973344) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365609119) (lf 8855401011470265925660) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064438813) (lf 1112511163684077588) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241507) (lf 84667764260876) (lf 15638241507) (lf 15638241507)) (node (lf 141304224751809) (lf 1044925280483409956) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8781541995173441486908) (lf 4765048839)) (node (lf 97318121824421) (lf 8265105209906579554348) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 1112516664597741638) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 127550328897548) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 9150666034429723279432) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327403610133) (lf 7305604282303086018568) (lf 64327403610133) (lf 64327403610133)) (node (lf 1728691) (lf 891797393312661530) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 8264952076524132401176) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 1071955126732570632) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 891787499184635912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105000128700) (lf 891800694397911072) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6509830169) (lf 9372080982320913285148) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665309) (lf 135800424103968) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407277777063) (lf 1044923081459761164) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 96764271394858) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 3211601) (lf 108857825886278) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 8486340039101441851438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 12013371472) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654084813030) (lf 6051252713483388846100) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1677910035) (lf 3473791) (lf 1677910035) (lf 1677910035)) (node (lf 132503030849705) (lf 9371981935014948159574) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 720650713344245768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 8781541976481743814682) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 6346436651858344083484) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 108856349188108) (lf 3825541145) (lf 3825541145)) (node (lf 53332690018385) (lf 74774039166984) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106334) (lf 1153009474127757344) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2885984291) (lf 8486403086197690269736) (lf 2885984291) (lf 2885984291)) (node (lf 4362592315) (lf 1112516662316040228) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243913) (lf 103358119886860) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490065) (lf 7248511018) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 96764271657008) (lf 155659)) (node (lf 125906229469349) (lf 8855220876281263800364) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 846775148047990832) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835916005) (lf 103359462211596) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288440841) (lf 3318163) (lf 1071978764487606352) (lf 3288440841)) (node (lf 59926403964941) (lf 9371981919621785370682) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012041) (lf 738665108095467528) (lf 15638012041) (lf 15638012041)) (node (lf 70926084153425) (lf 792714905525813268) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 48930482233353) (lf 900825483422752832) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339638464533) (lf 98415417589768) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584173080) (lf 74772159741960) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 141303956185273) (lf 891800691847544864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 12013371404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17181712544) (lf 891794094777597964) (lf 17181712544) (lf 17181712544)) (node (lf 70926621089889) (lf 9445525689442251440164) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 8781650074967428808752) (lf 1409392645)) (node (lf 15503532199) (lf 9371810775139363586092) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 103359462211635) (lf 141300197728433) (lf 141300197728433)) (node (lf 8255283307) (lf 6174670860) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3162479) (lf 10403094675) (lf 10403094675)) (node (lf 12617883812) (lf 8265096218100487585864) (lf 12617883812) (lf 12617883812)) (node (lf 6510223433) (lf 6936642379230459625480) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 6936696432321592819738) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 8855193843688383250456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857884217955877012) (lf 98415418146824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332555767837) (lf 8781442887394336833544) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019293) (lf 7305757417884556427296) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579351) (lf 9298167905236374257692) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311925) (lf 98416626106394) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 1044919782924828684) (lf 15638241445) (lf 15638241445)) (node (lf 141303956250817) (lf 90167201955876) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 999902477678149692) (lf 13355786375)) (node (lf 128104984289447) (lf 8855446056262632734764) (lf 128104984289447) (lf 128104984289447)) (node (lf 1876169) (lf 12013207632) (lf 1876169) (lf 1876169)) (node (lf 69826572574823) (lf 122053039210508) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362477615) (lf 8855401042256591503444) (lf 4362477615) (lf 4362477615)) (node (lf 134154714497172) (lf 8191047997842755108872) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131109) (lf 792718202181648410) (lf 8121131109) (lf 8121131109))) (node (node (lf 102265051635858) (lf 8486403077401597247512) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023615) (lf 135799618306060) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 8781541966586139164680) (lf 123710025162911) (lf 123710025162911)) (node (lf 69826438225983) (lf 999887084515360800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123705863954589) (lf 8486367051903113101342) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138605) (lf 1112516662047604768) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 90162772344844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 103361341259818) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309476966532) (lf 3342673) (lf 8781650087062056714310) (lf 756688309476966532)) (node (lf 8560118009301034107016) (lf 9298167915131978907694) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 126457260597382) (lf 140749501890640) (lf 126457260597382) (lf 126457260597382)) (node (lf 139654017630382) (lf 720657309608706068) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838725143) (lf 702645109250031640) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 9298185957018279116896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106603545) (lf 8781370829800298774536) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298276040562678857908) (lf 1044919782925271066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537319477261) (lf 6641602571436743295004) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 5369126924) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1044909887320719368) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 9445732852826087604256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1017911383462019235) (lf 8265096200508301541416) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 135801497583658) (lf 4228341807) (lf 4228341807)) (node (lf 57731273269289) (lf 6174359564) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227925) (lf 8191201142220318539824) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 999895880608448560) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 7896017206044386557996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288176160) (lf 98418102501424) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789404841) (lf 1044938474622779404) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219405) (lf 3375461) (lf 130849266565200) (lf 5436219405)) (node (lf 33538393350157) (lf 8486466149786613104704) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 891787497707765768) (lf 647179) (lf 647179)) (node (lf 111225898279995991730552880) (lf 846758099980615700) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054252196339615170568) (lf 1080973869248479299) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568025198314593337364) (lf 1112473779482869768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869907) (lf 1044909887320309768) (lf 6241869907) (lf 6241869907)) (node (lf 1121531563521933496) (lf 1044923081459843104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399830) (lf 9150449837458353291292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 130849870561292) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 81371108376588) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148122693696) (lf 891802891542118436) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 9445777897618454413360) (lf 11074084997)) (node (lf 15503581351) (lf 8486403088396713525292) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 135802303217724) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129722712109) (lf 130849266335756) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810471) (lf 8486466154184659615816) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 8191020976244990836744) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 720660608948895770) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 7822194189957278826520) (lf 50031738724379) (lf 50031738724379)) (node (lf 516119) (lf 98415418245128) (lf 516119) (lf 516119)) (node (lf 12839366271999406669852) (lf 846751502642413576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 8191201133424225517600) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214846493) (lf 9298185919634883772444) (lf 2214846493) (lf 2214846493)) (node (lf 33538661785629) (lf 1112479278651703328) (lf 33538661785629) (lf 33538661785629)) (node (lf 57731273482311) (lf 87963749056524) (lf 57731273482311) (lf 57731273482311)) (node (lf 9482770506747171569856) (lf 8781695104366632828964) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 1153024867290447932) (lf 13355901063)) (node (lf 128104984289445) (lf 8486529189186280128556) (lf 128104984289445) (lf 128104984289445)) (node (lf 1876181) (lf 122052099571763) (lf 1876181) (lf 1876181)) (node (lf 69826438291503) (lf 130849266565132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703085) (lf 9150593983432754987092) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 9445426594857286320136) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 792718204060696602) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 8265096191712208519192) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 135800423710732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123160269340830) (lf 999873890375827464) (lf 123160269340830) (lf 123160269340830)) (node (lf 141304358985967) (lf 1153009474127659040) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454621) (lf 6862963506918730334248) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 846775147242684452) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 90165322481676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 1071965570347876394) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652502150) (lf 3490139) (lf 122052099637328) (lf 900812294652502150)) (node (lf 90068884532266470469812234) (lf 8265006135112823734324) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874311) (lf 16576774232) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856946257) (lf 720657311487754260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429659287) (lf 774704902311346204) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880040) (lf 9372026976508780085344) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426882121) (lf 6936714436824497684488) (lf 66526426882121) (lf 66526426882121)) (node (lf 974951) (lf 84668570075162) (lf 974951) (lf 974951))) (node (node (lf 51129237020685) (lf 7895981168451274506268) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 12013207564) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800609) (lf 8560289124092278980616) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023841345) (lf 792723697592254500) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528894308389) (lf 8486466136592473571368) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 12013142058) (lf 12953575599) (lf 12953575599)) (node (lf 66527500738633) (lf 130849266024460) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424537) (lf 891809488611885104) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 891809490490933296) (lf 155653)) (node (lf 99517145063587) (lf 8486529186987256873000) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 122057803939882) (lf 17114325179) (lf 17114325179)) (node (lf 62129453998121) (lf 96763197653004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887652997285959254020) (lf 3293533) (lf 122052099670096) (lf 9887652997285959254020)) (node (lf 26941055131661) (lf 9298167918430513791028) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 1112519964743286878) (lf 57730333810761) (lf 57730333810761)) (node (lf 70926084202545) (lf 792714901499232276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429642887) (lf 1080950779503951883) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 9150666049822886068324) (lf 417827) (lf 417827)) (node (lf 66526426865737) (lf 8191093033839028895752) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023639) (lf 738678305187987488) (lf 2023639) (lf 2023639))) (node (node (lf 103914386186389) (lf 9371720694350722990108) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 122057803939852) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1152996279988355080) (lf 53332287299617) (lf 53332287299617)) (node (lf 70927023743041) (lf 7305703376888051138596) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1335431) (lf 3326251) (lf 999895880608481328) (lf 1335431)) (node (lf 8412526040113757855876) (lf 7896044227642150830124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 1112511165563125808) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789159081) (lf 108857825738764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225005489071423496) (lf 3309929) (lf 1153043558988234840) (lf 1225005489071423496)) (node (lf 59926403915789) (lf 9371954901322555981888) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1044909887320064008) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541480) (lf 999880487445594132) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 88520954912905) (lf 1080990361923141699) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 806241099449761800) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087579) (lf 7305703361494888349704) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 792721500716531744) (lf 8523833435) (lf 8523833435))) (node (node (lf 10805829783) (lf 8412670146501176623132) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504365) (lf 1112497969544347668) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328745951333) (lf 792718200033984524) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358969537) (lf 90165859713060) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3375425) (lf 891816086486958140) (lf 1105927)) (node (lf 57727649128485) (lf 8265096202707324796972) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595480224) (lf 135802974306374) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429734148749317144620) (lf 7248478220) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 9150611991234194735176) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076883) (lf 693629112224530440) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056371) (lf 6493992588950267789338) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 9150359763266782461976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 1112516660436992008) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 8781496930589865377800) (lf 69825498701915) (lf 69825498701915)) (node (lf 140754468946164) (lf 891800693324169248) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 2214830105) (lf 9372026939125384740892) (lf 2214830105) (lf 2214830105)) (node (lf 95509714830349899516968988) (lf 87966299349024) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777123) (lf 87966836064268) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195139) (lf 96763197653034) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 108858899562566) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 9298239971626505338924) (lf 128105521225897) (lf 128105521225897)) (node (lf 98530627489893313900199942) (lf 127555362160720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058031) (lf 7305604288900155785236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 8855464093750886432854) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 7305631303900850290696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 891797394789285914) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069845) (lf 8855446045267516456984) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 98418102239244) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 74772965425160) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824415) (lf 1071944679627096096) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008911880453079192) (lf 8855247895680004816936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298010295745849426076) (lf 135800692604964) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731273498697) (lf 90167201529868) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293453) (lf 7248412714) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 96763197915184) (lf 155655)) (node (lf 99517413531813) (lf 9150620980841263448104) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 12013371434) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487591464) (lf 1071953475719790604) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1425566) (lf 3244383) (lf 140746079043664) (lf 1425566)) (node (lf 59926403964965) (lf 8486403096093294919738) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012103) (lf 666607512983797768) (lf 15638012103) (lf 15638012103)) (node (lf 70926084186193) (lf 792714904183635988) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143619751945) (lf 1080958476085461003) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 135801497608240) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 792708304429465608) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 738678307067035680) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103364831715482) (lf 9297969746852769595420) (lf 103364831715482) (lf 103364831715482)) (node (lf 105016045559963) (lf 127555362160652) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181712606) (lf 81366679191564) (lf 17181712606) (lf 17181712606)) (node (lf 70926889590849) (lf 8191147092427720228900) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1153018270220779568) (lf 872488965)) (node (lf 11342766243) (lf 8486367059599694495788) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 1153019922709741616) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052578913616040) (lf 1071965570347876364) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812111379) (lf 3260781) (lf 1812111379) (lf 1812111379)) (node (lf 103365905588388) (lf 9372026958916594040896) (lf 103365905588388) (lf 103365905588388)) (node (lf 7449731143) (lf 5682263782215928414216) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 6051252716781923729434) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720660063086346376) (lf 9297861658262689251352) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002857885867424759972) (lf 891787500996575240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555816989) (lf 8191147077034557440008) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816699) (lf 8560081971703559094304) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 1112519959777230868) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474425509) (lf 84668301131788) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224686305) (lf 90167201890340) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122439) (lf 3522881) (lf 9445624781828193304636) (lf 1122439)) (node (lf 92919941079177) (lf 8855401020266358947884) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 135802974470214) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 7248510988) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 9298239987019668127816) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 693629114774667272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056518695862450) (lf 84667764391962) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402579759250) (lf 8265006119719660945432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 1112519958971924488) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 8191246156226359771144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140754468896956) (lf 8781541979780278698016) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 53330676293657) (lf 7084324430306089467934) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 999887084515123232) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608413863) (lf 87968178241548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326211) (lf 1153018270220419114) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187370117) (lf 3244369) (lf 999907975236354118) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 8855301942174068244526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 16576774224) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957436235950) (lf 720657307058569236) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 9150666042126304673878) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 8191075019440519381000) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 84668301574170) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 8412471988117571960860) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 108863664209932) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329689) (lf 1071931485487562760) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881521099734106302) (lf 8560289137286418513952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6644129827) (lf 8855337967672552390696) (lf 6644129827) (lf 6644129827)) (node (lf 4362592303) (lf 1071955128611618852) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243881) (lf 108856349114380) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424531) (lf 7305757426680649449520) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 1071953475720052784) (lf 286739)) (node (lf 125905424130181) (lf 6862999537914772619308) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567457) (lf 1112492473865175088) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659625) (lf 103359999082508) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435924489) (lf 3342687) (lf 1153043558988234832) (lf 5435924489)) (node (lf 33538393350181) (lf 8486403099391829803072) (lf 33538393350181) (lf 33538393350181)) (node (lf 127556839325832) (lf 74769609359368) (lf 127556839325832) (lf 127556839325832)) (node (lf 70926084153393) (lf 8781442893991406600212) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 48932092846089) (lf 1080969471201902603) (lf 48932092846089) (lf 48932092846089)) (node (lf 33538661720085) (lf 74774776741896) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 74772696612872) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315284712) (lf 87966299275296) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 7896071240443822080028) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004373065261234) (lf 16576774156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1859683) (lf 81369229328396) (lf 1859683) (lf 1859683)) (node (lf 70926621089857) (lf 846766895268331556) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 9445732861622180626480) (lf 2483134469)) (node (lf 11745419427) (lf 7896107278036934131756) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 103366106153020) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742763) (lf 122052099571724) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3211631) (lf 14161191059) (lf 14161191059)) (node (lf 103365905588388) (lf 8855392028460266979400) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965257) (lf 7305577260705321746440) (lf 7583965257) (lf 7583965257)) (node (lf 2007251) (lf 7305631313796454940698) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635262088) (lf 6641602569237720039448) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516153) (lf 74774777298952) (lf 516153) (lf 516153)) (node (lf 68725987057693) (lf 9445525674049088651272) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 846764696245076000) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966841503) (lf 9371954881531346681884) (lf 14966841503) (lf 14966841503)) (node (lf 35738221912093) (lf 135800021450778) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 84669643309068) (lf 16443547813) (lf 16443547813)) (node (lf 141303956119745) (lf 1071946878650351652) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1044938474622943292) (lf 1237127)) (node (lf 128104447402121) (lf 9150593961442522431532) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646725) (lf 16576610384) (lf 1646725) (lf 1646725)) (node (lf 62129856897071) (lf 1071978764487606284) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 9150548947436481200212) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8559982879317617229832) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 792718202986954778) (lf 8121131093) (lf 8121131093))) (node (node (lf 102265185853586) (lf 8855337958876459368472) (lf 102265185853586) (lf 102265185853586)) (node (lf 1368215) (lf 98416625664012) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 9445624753240890982408) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747998) (lf 1044923081460154400) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677910169) (lf 8855301933377975222302) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 135800424333344) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394310) (lf 792723697592205324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178761) (lf 108857020432426) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803497552822404) (lf 3375445) (lf 1071965570348187718) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 7084387492795500675124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 126458200121478) (lf 140754065293392) (lf 126458200121478) (lf 126458200121478)) (node (lf 1974385) (lf 720657310414012436) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 774702703288090648) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 9298194964217533874272) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287348809) (lf 9445453616455050592264) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 84669643751450) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 6862963500321660567580) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 12013142028) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 74774039199752) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 1044923081728786464) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 8855392010868080934952) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 103366105989162) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 122052099260428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 8560136023695180660784) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1044931877553242160) (lf 1106053)) (node (lf 8412526040113757855906) (lf 8855247897879028072492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 96765009854512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 103361341259788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604681) (lf 3424615) (lf 140746079174736) (lf 3288604681)) (node (lf 59927477755949) (lf 8855401031261475225664) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 74772159496200) (lf 745539) (lf 745539)) (node (lf 141303419363561) (lf 891794095449096212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84628054252200188107210760) (lf 1135017065582231619) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93091568007182266614972436) (lf 806232303356608520) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255152219) (lf 74774038790152) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315186360) (lf 87968178323488) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357615255) (lf 9298023790048298139676) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 135805658841100) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 1071938082556772364) (lf 15504007331) (lf 15504007331)) (node (lf 116061638501487749844697152) (lf 891802892078989348) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1122437) (lf 3244349) (lf 1071953475720282160) (lf 1122437)) (node (lf 15503515783) (lf 8855337969871575646252) (lf 15503515783) (lf 15503515783)) (node (lf 141300197630113) (lf 108857020432435) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930565189677) (lf 140746078945292) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 61027123585067) (lf 8855401035659521736776) (lf 61027123585067) (lf 61027123585067)) (node (lf 14295916691) (lf 666607518889443336) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 8191075029336124031002) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707987) (lf 7895981166252251250712) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123072213014) (lf 135798813589512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 846751502910849032) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 8560136014899087638560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214846489) (lf 8855473069064303984668) (lf 2214846489) (lf 2214846489)) (node (lf 68723570810925) (lf 135800423792672) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616135) (lf 792721498568917004) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770506746634698944) (lf 846773490995822634) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 108857557385286) (lf 13356032135)) (node (lf 101716168319113) (lf 8855464070661142249516) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358554284164) (lf 122057803939920) (lf 125358554284164) (lf 125358554284164)) (node (lf 110621361578709332567834702) (lf 140746079174668) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6641530511650192507012) (lf 3539321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 9298185950421209350228) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 6051252706886319079432) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 9445525683944693301274) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 9150539907251877609496) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 98417296834572) (lf 1515577) (lf 1515577)) (node (lf 139653010940062) (lf 1044909887320621064) (lf 139653010940062) (lf 139653010940062)) (node (lf 141304358985951) (lf 87967104958496) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454617) (lf 7379472340983537303592) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 891811143516471332) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 90165859352588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178765) (lf 5906235434) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3178845) (lf 127550328864848) (lf 106507)) (node (lf 90068884532267569981440010) (lf 9298023803242437673012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 135805658841176) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946225) (lf 8781370836397368541204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 864776894858919964) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564863656) (lf 9298276029010826690656) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426882073) (lf 7305649318299359805448) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 999883785980575770) (lf 974935) (lf 974935))) (node (node (lf 51131384569877) (lf 8264916049926136627228) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 16576610316) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 999873891315466248) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808625) (lf 90165322530852) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88253503491431971867082756) (lf 8855401018067335692328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 7986610218) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 846773490995822604) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490073) (lf 891809489148756016) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 8781541988576371720240) (lf 286725)) (node (lf 125905424130211) (lf 8855464068462118993960) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 135804584968234) (lf 12819226783) (lf 12819226783)) (node (lf 66527500509225) (lf 999895880608120844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11678236806) (lf 3342685) (lf 127550328897616) (lf 11678236806)) (node (lf 59926672416811) (lf 8265006138411358617658) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933703852041) (lf 135805256171624) (lf 48933703852041) (lf 48933703852041)) (node (lf 70926084186217) (lf 81369229508628) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7895918115861830975622) (lf 864785690951942188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 9150666050922397696102) (lf 417811) (lf 417811)) (node (lf 66526426865689) (lf 8560027915313891016712) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 738678305724858400) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 6862999529118679597084) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064422427) (lf 122053777408012) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010280481) (lf 693635708220506124) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023611969) (lf 792723699739787300) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1044931877553274928) (lf 1335443)) (node (lf 1368103) (lf 9297996777246626889772) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 1112516663121346608) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835670185) (lf 999907975236206604) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1225023081257467912) (lf 3178861) (lf 1153043558988234844) (lf 1225023081257467912)) (node (lf 59927477723149) (lf 8855473088855513284672) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 74774038544392) (lf 6376005711) (lf 6376005711)) (node (lf 132507124957360) (lf 1044916484390387732) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 101715631349909) (lf 6346382606463792283672) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460773) (lf 1112485874110955528) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586587) (lf 792708306576998408) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 792721501253402656) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819112095) (lf 8855392004271011168284) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 98416223453204) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 846761396367736844) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751857) (lf 90166128148516) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8191246184813662093372) (lf 4764803079)) (node (lf 57727112224777) (lf 8855392013067104190508) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933327044768) (lf 135802974339142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314407980) (lf 130849266401292) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840616371656237060) (lf 3539313) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 8855473093253559795784) (lf 16040452263) (lf 16040452263)) (node (lf 64327672078421) (lf 6493947543058389352456) (lf 64327672078421) (lf 64327672078421)) (node (lf 1859795) (lf 8781388854094412939290) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 9297933715856727310360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023609) (lf 98415418376200) (lf 2023609) (lf 2023609)) (node (lf 69825364451415) (lf 891787498379329544) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975676) (lf 8191246169420499304480) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4362346525) (lf 9298275991627431346204) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187765) (lf 98417028759584) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608643271) (lf 87967104499724) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227907) (lf 999895880608120874) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001325703) (lf 3342667) (lf 1071965570347958342) (lf 92919001325703)) (node (lf 128104984289417) (lf 9372026947921477763116) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 127551335628880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 693635711844433940) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 8855473100950141190230) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108003719927611542) (lf 720650712538939400) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 8191246166121964421146) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 9150593950447406153752) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 135801497583628) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 999873890375893000) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824383) (lf 999887084515459104) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1008911880453062808) (lf 8486340035802906968104) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 1112511164757819428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731273498665) (lf 1071946878649925644) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326221) (lf 130849266335786) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3490079) (lf 999895880608383024) (lf 286727)) (node (lf 95119098552453) (lf 9150666016837537234984) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222010401) (lf 130853897093162) (lf 35738222010401) (lf 35738222010401)) (node (lf 108807751488355205353373736) (lf 1153018270220419084) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11678236806) (lf 3277151) (lf 1044957166320730192) (lf 11678236806)) (node (lf 33538124898317) (lf 8486466146488078221370) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512009) (lf 693629111150673928) (lf 13490512009) (lf 13490512009)) (node (lf 70926084186161) (lf 792714904452071444) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 48930482233365) (lf 1080958476085649452) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466515) (lf 135805658841139) (lf 1466515) (lf 1466515)) (node (lf 66526426767385) (lf 846751500763217928) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 8781388857392947822624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103364630364308) (lf 7084387479601361141788) (lf 103364630364308) (lf 103364630364308)) (node (lf 138001528627387) (lf 127551335628812) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101313184) (lf 792714901499052044) (lf 15101313184) (lf 15101313184)) (node (lf 70926889525345) (lf 8560081973902582349860) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 8560289146082511536176) (lf 1409359877)) (node (lf 11745435815) (lf 8855301941074556616748) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 1153057306105086000) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 1153030364848504844) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11812577444) (lf 9372062987713613070400) (lf 11812577444) (lf 11812577444)) (node (lf 7449862223) (lf 5903624711100845686792) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 720660605593452570) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 7379454317788934766616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 1112497968739041288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605853) (lf 8560081958509419560968) (lf 68725718605853) (lf 68725718605853)) (node (lf 139654890217658) (lf 792721502595579936) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12819095707) (lf 8855446047466539712540) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977645) (lf 1112485875318915098) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369789605) (lf 84668569567244) (lf 15369789605) (lf 15369789605)) (node (lf 141304224686273) (lf 1071946878650286116) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 103359999246396) (lf 10134560903)) (node (lf 128104447402149) (lf 9150548925446248644652) (lf 128104447402149) (lf 128104447402149)) (node (lf 811075) (lf 1071965574978715718) (lf 811075) (lf 811075)) (node (lf 62129856929895) (lf 130849266434060) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719405) (lf 9372026963314640552008) (lf 3288719405) (lf 3288719405)) (node (lf 14295916693) (lf 693629115311538184) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 6936768489915630878746) (lf 2007157) (lf 2007157))) (node (node (lf 86871888846994) (lf 8265042148516679974936) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564839) (lf 1153019920025387016) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424395685918) (lf 8560181037701221892104) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2089087) (lf 87966836457504) (lf 2089087) (lf 2089087))) (node (node (lf 6510092321) (lf 8486276979910565527582) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021037) (lf 999887086193197088) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143526599) (lf 1071944679626637324) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 891816085010481194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3260753) (lf 1071965570348056646) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 8486403089496225153070) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200129735) (lf 130853897093200) (lf 126458200129735) (lf 126458200129735)) (node (lf 139654084812974) (lf 6493974571253223391252) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 5838675991) (lf 3211649) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 9298239994716249522262) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603593) (lf 8560009900915381501960) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547829) (lf 84668570009626) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477269) (lf 8486258964412544385052) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 108859637678092) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 1152996279988191240) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099733975230) (lf 999887085454999584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11208532131) (lf 9150485872852442087464) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 1112519960850972708) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755017) (lf 5369053196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 846773492338098224) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 1153018270220681264) (lf 548883)) (node (lf 99517413499013) (lf 7084360466799689891884) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 1112497971423395888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803303) (lf 103360267517964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604685) (lf 3514795) (lf 127550597431376) (lf 3288604685)) (node (lf 26941055082509) (lf 8855337980866691924032) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 792708304429219848) (lf 745551) (lf 745551)) (node (lf 62129454063665) (lf 9445525680646158417940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84626873552489231146975240) (lf 1080969471201927232) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93089501971846011145191444) (lf 135798812934152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103972048137830297449857048) (lf 74772965048328) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445854497302812360888) (lf 87966836146208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915351) (lf 8265006121918684200988) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 130849266098188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 81370034634764) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 8560136017098110894116) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1044931877821808688) (lf 2483200005)) (node (lf 15503515811) (lf 8265042159511796252716) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 103362079621180) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960491) (lf 127550328799244) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403111059) (lf 3244399) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 9150539933640156676168) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 666607517010395144) (lf 7584096337) (lf 7584096337)) (node (lf 2007219) (lf 720660608143589402) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 6862963498122637312024) (lf 1269787) (lf 1269787)) (node (lf 466983) (lf 135798813491208) (lf 466983) (lf 466983)) (node (lf 68725718556701) (lf 7305757404690416893960) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492541) (lf 846764696781946912) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843104918) (lf 8486529180390187106332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 135800021516314) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099005867797004452) (lf 1071941381091704844) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141303419248833) (lf 1044925280483508260) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1368199) (lf 3260743) (lf 103361341423676) (lf 1368199)) (node (lf 101716705222821) (lf 9298167914032467279916) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369674953) (lf 12013240400) (lf 15369674953) (lf 15369674953)) (node (lf 62129856700463) (lf 127550597431308) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703087) (lf 8412724220483030745172) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 693629116653715464) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 8191147086930162090010) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 135800021008396) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 74772696924168) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 87968178634784) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954585) (lf 8855446048566051340318) (lf 123705863954585) (lf 123705863954585)) (node (lf 103915996946589) (lf 1112519960582537248) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266394278) (lf 846766893925957644) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211529) (lf 108857557303338) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900812293645844612) (lf 3227993) (lf 1153030364848816198) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 8264979113515059462196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 135804584968280) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 8191075026037589147668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 1008889885857349643) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 9150666047623862812768) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769431) (lf 738665108498317320) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 1071941381092147226) (lf 991351) (lf 991351))) (node (node (lf 51131384602653) (lf 7084324429206577840156) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 7986610188) (lf 12953526441) (lf 12953526441)) (node (lf 53332555800657) (lf 1071931485487595528) (lf 53332555800657) (lf 53332555800657)) (node (lf 70927023841401) (lf 8781695102167609573408) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 135802974158890) (lf 8523341855) (lf 8523341855)) (node (lf 62129454227529) (lf 127550328487948) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326229) (lf 846773494217146416) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 96764271722544) (lf 1204357)) (node (lf 8412490009117514285188) (lf 9297969755648862617644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228420168508112928) (lf 135801497845808) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 132506789388457) (lf 1071960072789655564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436088329) (lf 3178857) (lf 1153052355081388112) (lf 5436088329)) (node (lf 59926672416781) (lf 8855446067257749012544) (lf 59926672416781) (lf 59926672416781)) (node (lf 876611) (lf 74772696367112) (lf 876611) (lf 876611)) (node (lf 132507192074417) (lf 8781541973183208931348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929301) (lf 1080981565829988363) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 1112477078017802248) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 1071931485487185928) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 1071944679626719264) (lf 2056315) (lf 2056315))) (node (node (lf 10805829787) (lf 7896107269240841109532) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026797) (lf 140749501890572) (lf 35738222026797) (lf 35738222026797)) (node (lf 126459139874978) (lf 720660604922314764) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304359002353) (lf 8560181053094384680996) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 1153018270220910640) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 9150485875051465343020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 108863664291910) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68727060930661) (lf 6174736396) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567662002214) (lf 8855446071655795523656) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 8781316786604770230280) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8560009910810986151962) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 8264916047727113371672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 999897532694511624) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8191201120230085984264) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 8781496943784004911136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749209) (lf 9150620974244193681436) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810909) (lf 806241101060374560) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 846764694902669324) (lf 57731273252903) (lf 57731273252903)) (node (lf 9482770504547611443392) (lf 891809487940616234) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1122313) (lf 3195211) (lf 108857825820742) (lf 1122313)) (node (lf 128105521160357) (lf 9150611975841031946284) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 122053777408080) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 1153052355081388044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583834161) (lf 8486511197877514797142) (lf 7583834161) (lf 7583834161)) (node (lf 122609976631495) (lf 720650709988802568) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 846761397710192666) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 8265105198911463276568) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 135800692178956) (lf 4362543157) (lf 4362543157)) (node (lf 139652943757470) (lf 74774039101448) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304358887647) (lf 999887084515426336) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 864779649745649816) (lf 8412490009113151242280) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697964) (lf 1112497970618089508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 90166127788044) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 6174670890) (lf 3195149) (lf 3195149)))) (node (node (node (lf 221195) (lf 3195229) (lf 7248478288) (lf 221195)) (node (lf 1417261) (lf 8486403092794760036404) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 135805256138844) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 6493992585651732906004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642899) (lf 1008892084880957468) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 9372063005305799114848) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 738665111048454152) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040055) (lf 84669643849754) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569869) (lf 8855211860285916020764) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 12013240332) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 8781650052977196253192) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808609) (lf 1044925280483098660) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88255274378863047984037892) (lf 9150548923247225389096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 16576544810) (lf 17114341567) (lf 17114341567)) (node (lf 57731139051561) (lf 891809487940616204) (lf 57731139051561) (lf 57731139051561)) (node (lf 3522841) (lf 891809489417191472) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p31612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c82182e1104620fc0cf8ecb1b5205ac7124ecb82fe059c772483f9046055c8b7849922d20224011883f1c56191c45388df10363b2c0a78da89d9745dc046483f812605fc6a5482385c245bc24d8499092e20fc0c9819f104638ac6d48647114e237c4008143070e37b2411c49b0932024c4118ee91996191c02688a7115e022c46f8893056e3b2c40d87e504ef09dc00380849047024c24c916d0c8e35444118fd9809a022a411c49b092e45e44118fd911260e1c4048142a2db126c24b88a7115e237c44988010fca05040028084907f45bc7e7883f1c41459e24d849922e120fe04682b722d2126c24c80931aa2191c45388af11be224c40d87e5010a001c13b8d109057438c45342e1a2de459c45388a911be238440d882b23060134044808b056e101c41f917b231212bc8b99187035a45b4208809702de0b845b68b711c5a364c12082c700724614039516da2da37028b9c15d22e520fe8c1804d01160adc8b79167115e224c3f288ad117620fc45488e11056229c46f881b059a126c24c918b1b8210441e282e1056237b4188824104ee07a40f58dd90076086a8c5c2b70936126404b8085000e09dc78951899e8e025c71351879d6a025c6d4518582520d6a8c1d1831b82024c6725183812e027464d51678932191c8b380971c5546060928074a2f746040d8917b1d6a059c6e0518182ae46046e0917b02de43bc6c9518182e645b60bf8f44a2b722ec41f47e790861f9a7e7d16d094e3f3c0d4809b1c4d3f3e8b68fcf094e028405191671e8e3ccc672915b114e013446f808b103645ca8bfc69d22fb1d6c337517b82e605746d4487f91c221fa8bcc49b09320adc8b88fd8a2ef126c24c82b722e237b28bac8ad110614f28b9c49b09320adc7899171870e09e27e7d16f20920a1c7e7516f853a0a0c7ec516d813602848b48c9aa2d705dc29e5169809a02228b3c4991e963ccc14e8646a2cb1c14380855e8ab31c143808558a2c70d2c36485d6a2c31a7c336515f84ba01e28aec2c50115456e0d481b11d69201e45d8806a2b306a40d88ebaa2af1a8433751558ebe15728a9c03d00f145463a087430d99453e029848f08e5453615482f2a297191c8a4d12f110910a6214843b06b5451e187830d005142e685c8646a28b45142bb85851ecd4516850857f1ebd450e0958074a28339242bb8e40a27f15dc6b3513d8b921234239513ba27644f42b58577214d44f689d908d0ac6425289dc56d0b0615e4842513987a211ca89bc07700ea0df40975135834a069c1ad513380660214898d0b90c8944be44988aea25b010c22e512b86fa04ca894c0ff09c91dbe380876ea24f02cc0145125899e1b32433c8670945448e3f3884310e51c6637f871893ff1bfc4ff47d991a21f62311c6ff0c4643b238ec6ff0e3944861bb8072a23f238445450d78dfe435a424c849063544761c090d687170c0c1c5444786a2111a88dc851114d44660a09117a1761f724ffc62713fd445625d84e6a227030418d511182d23302887c2330bb11a1634c868f0d0a426a886c6ed0661442e5c680951685236e0be8dae86370c0418d411b91b6046a46bc8d911ad236e3e788da86670c241994e9b905a2352731c1651b3d213673181691d351f463e8884c8ff71fec08e48c98dfe1b9c1ba87168fa71f4c46486ac9ceb20b43fc48e58b361762424c847105b239441647fb8ff623644244e6182ea39823fec16902b639d23e7c7cf0ff90cb6184832c86630c241985109a20e3f2c1528de8a20f0a2c1468e0aa20b0a9c7de51039f223754880c2931ef51fd614986350c8d14064a28501127508fe0f7823e8e9b22ec3fa432b86120caa3a4c74d0d621d2287fc70501f612ec27250fd8dfe1b8c4ae50fb8dd21d2c87cc6c10b6d0e4e1858392a1e71bfc87950f78dd61d2a418c3ed083a0cf4418884493e31bfc4f844498e0608dc2ce85d6826b1ac436184d2825b04d41a2812c888b11241a08444a1eb004400580010a3205fc862c4a3010a431442e50f386fe1b9438d50f1954a2bec3ca8afea1df02cc0a748a586fa09c2213c439084e0d6a3e5c7cb114943b61bd871c90530afc19e882911b220d2875c6ff13ff0dfc38e49f986ee0df40f249f791522384450496381f604ca139c2330bb509b6136834304e525761bf871a92b7256c4ae896309da259a4f9c3810e3927c61c0871a92bf257c4ff8a0109da27da4afc95f13f213c44f9495f89ee14044f8495b92b2257c278895a92b313dc2808958a1d31b8c38a50e78112022c03b80750206101c1be83d0a1cb020413b50e391be206a870c53d21bf1f8c441c8bb110543763e58822a1b7049406e48179126205a40ec8e11039436631b82b904ed435e3708718a1ab099c03b50d380ee01d4868c37d04d5214646f8850a19f204c47087d6a19b00940108076a19718d4322483191ce20c2864c25900ed431e40d90c591be1f72861c26100ed430615b808aa17f16f451d50bd82460d6a85dc8df100142e645788930fc920563f0833b91a2205219cc5a70c89034e19c833b0831032606480d300510f46381823306b508561e88190840f081c10a8028a16f08ec2ee50b5a1662c1c2fc8a0ca16717842f38a0e8bcb17842f28acaa16308cc2eb50af81f61392856c26504a60d6a855c35f073a105a854c5970b85083e101820f0051) (ReplayFast.packedGroup 6 0xc340f950af8e0a42ba271c70509c513ae38284ea89cb1c1427244e98e0a13a235fc6bf22c5188631090fca35319842a688b9111f22ec447511980fa058405691190109469e2478076a34b0d6c093832301b9464e2478074a31f067c8b44425824a27cc1318251226a10940ef518d89b2128c232885f11c2214a45ec2c1047d224e160835a8b63224c45e45ab8b5616c4366518780fa18d41499132a2ab1d4433050b7858a19b2212d135084a0ba41ad8055010d203e03e827f101d412615b865e9e73013c028835a904318bc330481b85263f423edc8430fb5203e899879b8c6a3f42258c73d0a790b7607482dd0962410c82b84ab095a1a3c829905920b6465416e880f096303a4252869120910b7607482dd0962206c79c879b095620840cf8ee3032627547108167216e022c026918ca16f0adc24d8fd4904303a416e84b110363ce43cd84ab22d2351c25580931c411e6e85b8193033e1e6a24dc49b092e20823cdcef113aa38d40b382df0f3542de8b491551ab5089612f835a843b0894010821c9e730b7407484b11e7141d602b82c70115206e07482dd234e41d23cdcef110361e6a83bc6e90e9541d62588f41012e3882838c1ad06b53ce68c984ab210a1cf484849f9a30e12ac256909289631294253869120e10b7607482dd035245a42589075094a27e4049907693f3358c3478d5e89630b740d4808900aa015c04684b1232a162c07486751e7212b4637909b18e21a2c84c855d0b1610a40f287630eba0d6c8c789f907021d2c35986e9216e18a28c8c19322d10b7625882dd02ae066c8cc42dd81d212c44ea82cd056246940da81b1031a0b7c16e919112ed46962588089009a469404b809d19394696044804d0962370c8d1c09319cd4686134835a896312c40744fcf8f7a3f3c3df480391c2200a8ccd19902d605dc75b51999ea20574777519192d60ddc21f50779c721a3c71e5075a0ea419434c9076a0eb1a3c34890689e733ce483284a920e93ce633e869120cd066e0d8819a9d673acc6df8da702be385a759ceb302b605d47704eb39e7205a47595175853e45d23efc8e10fbd01ee026807aa2f708441365175850e37aa0cdc19b029d3bf677e8e4902d636c277ec16702fe3bf28b2c73d0c8d427e2d0822093e7013401c807291db1d84164866e915f22bc0b9815d02ee36ba457c8af02fe05ac6cf48af9b8e059c75d489d8932125c39e88ec90031bfc4f943978b0214f21cac30b072d0b86185839484ef200406288df0fdd03a617084a504ee03a470984a50956414c0d49169107f024c69c481b870e3f82273c70509cd1d5646c889c84ef03a417084ab094a126c24b89d504ee064c0d4819f1c6a3bc40b380931ab6013404582b710423f8213bc2e1094a09dc0ab87551c6605ac0be8dab21de36523aac15702ce05e40bf875484ef45a417084a513aa126c24c883f193a357c6ac873d0c8e229c457808d11be224c15b881b0fca09dc689483f85c212948b282e1213e12944ea849b0932024c044808d1c66008c15b873d1bde191c41f88a71b56237c0aa881b070a09e2222c01d0889427e074916905c2129484f84ab082645d46ad91951ac545d617084a50956455417080e9213e104c07482e1094a024c8ca8e3ca2cb024c71c49d5853a27528aac0931c69427e25684ab094a38ec84981a922d2024c6b04a3389761b324e6c25d025201ca454c69d115123be389835a91db45d432348a98e261ee2074c2e1094a03a4407cf35012e384a3cdc49b092e23ba3aaceef21de3a8a38fc025043d1116012821a838705540cdc023011103a617084ab094a464417084a5213e1e6c17084a5213e126414e80e9032606c40cd873d1151066e04b8e3281d30b8425284ad213e468414e917b082212ac166808d05920ac40e180e9088a1d2451887370e7a4232074c7750ebe03a44bb87b712fd03a60c68191026e02cc8b2855f02aa0c2c1ca86c30e3e139c0748345087e273451983f70df21d540cd88ed112e203a0e1c4a5095a427c8d09155038545ee0b981771c65427e24c8f571ea2370c14e873d0c8e024c673804d0112064c0d891a293ab0a0c7f248ef8786050c85d883a8f37025c71c41c3894a126414e81c3032606c43cd87371153191c45388df100246923cdc0971c79070e14e8411059a111425684a5093202342ae874f213e1cdc32388a911c223bc3cd91990386199c4ea509f888a45ec84f51a7895612948c851a58936125c04b8dab02ba050c1c38deea347370c75b816722d9466625684a52331468604b8e3aa33f16843225199a09a38ea8c8ce35012e3d4a826c0971eb1412e07b9136a08f14ec822c87f10d50b868c890430952129c823904905c2411439a904d209646548cc519d836243ba8cdc8a911c221aa8ccc0a31e65465e26a85108fe323843f847f391a21fca88ac7052229464617091910136464a8cac1a922ed464e832873d20bd464671591678e7a3892410d167070e20844038142a31f10a41ad87130f8146360498d46a317026c715518984420c8c1ad5187a306419c2579060a30712a42539072a2f7199c1588a2ea2f3043401780ad018545de2c59154a2e71da42ae51718d661b043a5516f8ebe19ba7e7c6e10e953ba639583949dcb0e1c1e14ecb86f210fa41fc38722ce0f0c40d88df1075208e2b3853c85c3)) (q (ReplayFast.packedGroup 6 0xb82908c0250441483e351876ca41b1d7c2c952038992480a905c4c301c94826090835aa40f01741ad5205815a0312901c10f018948062b38538a3ff1d343f148058fe620128edc6e723b547f626c91eaa3f70ddc13551f981ba1bc406f51f7835245a28fac4d9186647948f551f1a0ea47c28f9c24d04ba47c689a9168a3df0dc419651ed8b7a29828f5c4ad0b7a118a8f4c6f10659479e0f58fd0a3cb215444051e389b211928f0c6371069477e41a888aa3bb07c42e3859ea3b70dd438c51d9804e087a073c4d508c90386073801f01c1475e4fc82c520ea069c0d29135215a10dc17d48cb833e232a8eac1612151470601e91c0a3a7003c23341d1809a07440d381a523a3234403947738f821efc39487729477125451d51cf811201541ad51cd897613928e5c8070945472628c853aa17b04ac85e4c338a3230ca8e1c54b2327223c42b41f98c1a07e430447d590a21f522cbc5971c2544f625e80baa23b02b40b28140a1cf0adc87250ab81fa040401450a9815a050282dc7350d1e192a829c02300e9410e0f590e4986f17242374c338ac614ea4acc7350d1e191a462d0ff08e11f3631a81eb0f9a219a41fc8771101206e43388250f9a439402291c28d5b1ab4872479b9e7201ca356c82510cd165e82b85970d5a1e6c40d90590352414c255904300b245747f7868b227a415240dc4af0352414a3cdd0570b2e1ab43cd905913f23fbc34582dd11b241523cdc67d118a3fba356d05120ae30d461c883f0d5a206c3cd91b91d32069c0cf8edf02d20214016803520ea34e47ca91351dd209744f9479b907e064c3cd87dc8d5b20fc2cb905120ae416433e8fef12b21f7440d819f23723b7c74c81690d5a02124acc83f03261e6e0cf879b1dbd20fe854883e91970604877483fa0ae41442cb881b00fa30d461c90590cf218bc33e905b1fde10f441f91b91d321ab4042815703be0224046805705863ba241fc7e50fba43740468089056e008c02c8fd1208609e422583850fda147c0aa8ede9073123422e4597a0a2415c40d8597092e126441c81a9033e414c76f84af095605a4465905920863a6402c915d1fde20fc0428093005634e40929192907f067c76f81930fca1f7486e90bb0282005404582b7215520e68738597a0ae206c8288c351872165c0c9819f1dbe05a43cd87dd1196021474c802b005a00d43568d391f2a3fbc026812500e6256412e91348f3741440b4905700fa1e6c8c14597a0ae414441f807d13f2416440d859723723a64356808502ae05a48778ede8d5b00ac01680351a723e54026911c8b2f18bc6198c370fca1f9c89785b121ba191c32287330e76023415b86610cbe3f442cb90e504f200641fa88670a361ab428f88390715471e28c8866a38b01648e1c2b7011d47060299192a37f07bc01451bd8a3e050a8ddc43d0d420bea8dcc17b00660212470c18111c146de2d785b50d9946d63e886aca36700540ff51b1892611728d7c52f0c8d469601f91a4a35b16c432f51a7807a014c8d35183a176147c8c18140867b0cf447451aba176147c0a29183802e1fb28bac0ad0289458e2de8466a267119c894c65f0b62216288cc03b22314476092911984b201ca883c1d701bd439e462883fa2d220fa86cd0ad05f542ce29288a2a15743947e850a9a2d234e44fc80931fdd3ba608f812706b527e6162808c92b30b3483a822f049a095482c82b50d4e284c15c8fd091cf016404748e18166037a46fc5c908e5236602c913c91a30944131835a919f016404448cd84b60bf241fc83f1fdd232e0c981a91146149482948c5811a0224162805920b212b482148bb809a439a459c07d2265228e019911891330a748ba48978502441a3fec1610ff92226286895884eb020413a427b810209ea37dc6fb2151170e37d85c284fb020413e4279810209e23acc08121b11c3e37b870e8e1b1bdc38646f98df21d623abc6f90ead11a62258468828f01fc0a3413f80fe04fa0a2c07f0289050e03f814288c7112c23144678896119a2f2c5e321650c5e2f185e4828301fc0a0430186020c5a18cc30106310c76180831c88cb112c23243eb87d642aa042c07d0109217e1858ee8909f27e425291829073213c41c47ff909e1ffa421c8d910bd0cf646c833c815f236405747cd90861f32420c8431081209642188249033210c40c480b9086202a3fbc8430fed16664708598906b238441a401b91c2006a409c8e1102514ae44b852a8fd7225c3f547e9918a1fa2413c8e7104d2036473880c90f322ec43c47c791a21f1a43dc8d1114521de468887690ab234442a47ed91be1fb23e1c8df0f85219646f88b290c7237c44446ad919e1ab2430c8cd0d59217e46586ac8b3322642cc452b90f614aa251c8630945217643084a2906b217c251483390ca128a3f6c85d09450cf641a833c8f8b20cc19e40af8fda02ba00dc7c500351f363e6801a8f931f2400d47c78f8e006a3e1c7c300351ece37f911c8c471ecc311510f8e06443a87ec4bf2251239638188e4a1d31bfc87450ed8dfe43b24aec6ff12b909ce38182728ed71c043b5439986160e623b9c7010ee51db6380876c8e371bfc38d47178dfe1c5a38ac6ff0e291dc6380877081770c3c05d432f86120cba2ecc7030bb1177638185dc8bab1c0c2ea50b18e0642c22ebc7030bad176e38185da83e7) (ReplayFast.packedGroup 6 0x12dc1d083a7142d27be95c89ef0bd227aa50ac4e508e912de4ba8a150762288214dc28f053644147e544b38966294c25a8a36896712cc25b8a3ca5574aac6ff52c7944e4b1c9648de5051237e2964c28f05423e02963ca2705460a441538dd2944f4b1c5188a1f073a289a963d2c714420ea450b52c787460ecc50a524581024912882c293220903d607c80f500514b161228a06a5871f9404252c181fe00a295fc2210d660cba95ec5cf08e93e6638187010ce53e4615382a51f05375e6eb8ff705423e426ebc29b052e3e62418c0fd00510b461688229106117fe253856b097117e62ff85f892830a7c14c829d1bad18fe4a389430c7e2502919c6d724654aee46b88c2a573180c2f68ac8941b17ac300860514194ade38187010cd54ad602d8472a56700fc06e5251816203724adc47908fa35a2444c88912b611fc2418d5692b7222482e848b1a8d222623d8489090a352227cc95b1112494427c84f315b5494656a850315c52226283888909fa2b424f4c03f01c2037c18492508bff27a42ff86050bee28222ffc9e9141e17fc58249e98c02181c2fd8a068bf327a42fc8ac30bfa2b2a2fcc5f90c062b124f4c9ed13de17d44f452ab9c0e1364701529f8c5e12a43f651578ebe455a91ec1690a3e050285cd0df0a753ee628c84a710693ede040923c8203040407b80749f6301d403b822f21a1039e0738f0b1bc602647d54f9f9012437413c4f8f8fce22fa073c0e71f553dfe1be826e9d0742e40424d07852642ca5f4c04d00e9039e6f18be9012a341c073844b1f3e384e01e8e1281cf378c04d8f8f012a341c94f8fbb1efe47dc7dc8fb70a3212a403e80e71d064aac251888321ea3ec2958c12b11253dfe31b8f7ea23b147c88e50f5899230ca7cbc80b110d039e6f180e71f552fae3ee808481cf4ac403e8beb17d2026c04a80991f1e341c785929f007204948fb804d030e3eec0e889f300ea3ee40438fb71f2e12a4467826304a211dc28c82c31f3e0d6c7bf844b23c202c431b828f10a6041c87a80e6a5632fac5f48fab0136025404c8f8f1a0e109478552af8956136476f52aba556341c6f180951f554aae6f192af1e164aac0ab8beb17d23eac04d84251f1d4abe6f181751f6d4ab60cf8088a557378c741817b1f6d4aa609492a786420372952c63504f54a8e0238464a543149491b529f812a341c4aec04d22b9189e313895ca53b199494dc23b0bad08d60149147046a0d6a94cc38102654a5e00e802504454a5616481a701194a4e15c82788923124402988dea5231884879845c8e43016404544198e421d5a1f8c3f108314a3e1f784188233030408c528d8e521dba411c519104549962259264a517159425c52898c161f2c42c52878afa1a0c25c52858fda4a0e4538646a3af1a7c8eb528180aa109a892c4d1224949fe0c0919ca4fb128c4418538a4f71bfc3145279808a49d293bc07d051607ac04287c70fc149d60d48088a4e730cc28c9216a4e306a40f1526f856e0232936c111018949ae3f68868a4d302b428f87cca4cf0a3434486350b4e19149308819903222c2932d1630c5e48fa931c7e50fba205c42884670bda17840ff526183d607fa92fc85510d949668ae805724b1497628f8834a4b706a44fc525993f20b1489a843704ae0bca92bc0990b2d457e094915ea4ab008c03c525384ba0934107925181620d6a8d6d1ad1065493e8ef854aa46f01fc31a88671016209491b43f387e620a28f0c4ad23c14936449924b83660222924c02301c5491e401881d246f48dc0a052458c6a0a1c322912f1065490e11a81f2a48318d43f6523f90aa217291ec635106948ee31a828721c948e631a90e49177014c45d5237802a439291ac7350b021502919c3630e191cb6056921e880b1cb4202876ca44b06c48b452179106128a709c0531c25412e8258074a0a313fc27684649f2b16cc1104f3589b22af2709c48f1175203e026889311a23e522cbce130b2e3cd4407817520a1203e7098597101e3cd28f3c4e32343136452551978fce021282cc1ad035e23447e8c35b1f2b04a44f94d39820613a2407cf95101e479c709880f006a34e4026808b1fa20a2c04290c720b1415e12a91a08dd31ba42db4fefa32e11d27cac0971fdd30e625787ec986b0134912922a917711c445d8472901f34e47ca804d1c26165c79a8c351872025c7f7922b244a203a82ac0b3005207bc827c35b035e0b0c0434edf82b614940ca854b1116223440188550282003423248938112224c045480f9c26165c79a80971fde203c76f4e9989821b32407d0571a72384c2cb8f35012e3fbc74c816d006600ec026880f005207a47e88293010a1f9486e90590115203e69c8e130b2e3cd404b8fef2192124c82a8e9902da48ac12c803b004e02dc097837306f2088410d85a1101e19d433b921705f53b7e74c8edf015a384c2cb8f3502da00cc69c922b0212413c828851f099215ec29d9231818a48be3fb8886a45b009c05582210622030a915c04d223148a60479227836606d41ad52258112022c09481211127101c44950c9807601348645223897e139a910c193011147262b491c89a73384c2cb8f35012234e290fc195243b14940a05059856e0b1482c8fd1243718dc872521980aa015c1ad5163895a458a838c1af20e1485e1629058a42b0554909c4050e5a))) (q (q (ReplayFast.packedGroup 6 0x17349b0c8cf26c21c829e9c2b70e414f4615c865e9d77013401d91469cc30b0c04683fd05f11ff63fe8e6102da05ec75d4e618ffa398473451d9803e47629e7c309061a088a9e6c257064608729e5c17302fe3d429e4c19126fa06329e3d0df0109492e02a924aa78b2ccc0488bc6a787147c0b4853ca783023c0118154a77f1c0438281a90abd0f9e192818708620f9a9dec05711254eee02c88cf034a224a9dcc7030e0a016423a53b789521a0c2c184b8a76b18dc40e883502764de29d9c2c3034e021a9d8c51f0a32334a9d7c4a9094a354a9d6c43704ca0bf29d5c12513e53dce25284a71a9922ee2b2857d1ee520c67b4817b1cf10f46037872105860b04467804d00724bdc4f991470252203c9bd82678e0611d2037c7210586233c4ae804d04ce098c418806f08e611c435f810307a120c613182670e420b0c16088cf12ba01348a388bb26f611d438184491061486e0f5921aa75312a433f84b8a74f12b495153a59e160a2c78d53a39f4a0a2c7ee53a19f560a2c7f1539f894e4e7629287eca737087494b82eb01154e666898d5b1ac230e628c863718714dfe12b937ea0df12a4252906ea72f147c28c8ef0a72b013492653938a4a06540a150a78ae616248535391811206b4449538f836202229c6c7e301094e2e12e8072a71302cc0c2803f064a03929c3c04d23014e16384851690e720944395383835202329c0c4e70abd4dfe18f821ca6fb02cc0aa51cfa26a473a9bdc70502060d6a0a5c3df02960f9a93dc70324f54c6e0c38ee903bd09be17b82f906ee09ba983c86510d14556257915490630134468806f10614b0e86e92c2a5ef04844f95287864a087293bc16b2635470e15392f685a30d9416851ab806a49da76fc4ab1dbd460e03f91aa837f01fc8c140ed837e03b225bc4ab23850e8625b83a0a3c302048f04e9b89524a1a1b1c3631d35441628f9306893f006424f495b88f6256a14dc39b05353e4614f8f90941b0a7c88249ef941a27ba954c039255102be18380ae8b33113c2cc46fb8bc21bea97ec03925f94d2e1b1934aa6730fd499c5177834645da87ec70521f90c0e181830526f318dc13d53098c6e4c229bbc67d0cbd4dd6130807aa6e714642a5537185161ab29b7c03f26dd238601c812511c142c62cd861521614c0e01f9302a6df0c947e58ee925654db62d9912ca6d71a2c3225369894a11f4972536783060e340d0814ca6cb068c0c1814ea6c715bc26c84ab0a95460601c9180a233049488c5361880e0b2a861c03b21854d7e1c08718a6bb069c82b535b809a435601e849321a904067ec810122d14d66264853aa6af0cec40f40cb819600a2471c5190a791cfe3e988e30e7d1cb60ac872ca40b0564902534f80624d3a9aac6e50e294d4e225851909561fb29a8c48324c94d3e1239266a69b12ec27152eb8a3230e2947c47b22c548ce24191629d374d2c74d9232a3c7159494f887d25d546fe059814c9f9701748df4eb38956478a36ec17b02f234f218dc6dd063522be4578eb28df708ac32a86fa8ff70db47e540ed81da0d9c3fd928e902b205493046278dca189a9a5c6d706311eae3d5837b21ad4d261458f1ca68f147c4514f7d854a0a4c7be53458dc21c529a1c6891c1110262048770a6830f8499fc4010731288609a8a20a67b05a491b5269806e49a213ad0e3217609e413a84a1002a0512466c6a311993ece14582931f654cee8a887baa6731c9c37c433186e21bbc1098330a6670f5c15846e78dce4cca99bc3fd08854cd609a90f6a6670dd438d504b86ea1b9c1964efb9df63ae40b48f5c9df7056c0ba8efa845f0a4c0424101880e01d403b8101209604a4117835aa6631b944f8532f900243ac03d532d86aa0b2a995c37d06b54ca601d831f04ba086a312c0750c4a01ca993c1eb0eb14c9602c802884bf0c7c12f821aa52718dc949532380b2233c238819309aa152a990c7af03cd4c7e1b9832aa2bf00ec8af531d8c6e07ac145865f117e439298dc07f070e18dc8d553198992144298bd0450a794c561628720a6270a84042526ba4d612e238fc01d0e3d4c46012844908e54c3e25692e4a25312b489492e4a61b197c45fc825117d4c2e2cd85d48fab1f54032482987da20a224fc49d002e127c983838710124c2686e827aa60f0e1c0b58144833b02dc0ce814ea60b0dc41955303864a086a46fc05911bd4c060c2919ca5ff061c21a83e6a5fb02c409080e2a35302240458193056e46a297dc1d3119d4be601e845ca5ef1cf43178e82a5eb07bc8d243d587aa1d228b0c2c522c14bce02c85cf08e50c9e10f821d03e20c9c36652f180fe18d41488387094620cc40390dd028a005495251c38902011c26c91c308c94bbe28f815f02814bb60bb856925d7146425852e9832649ba973d19b0c894b960238466a5c70fec16544298112079402a805708514b860cf88cea26f01d423880fb226d130605c84c0a17342e404252df8dd6134a96ec1a9119d4b6e215825705f90fce1f9827aa40f026473e411986c2046202dc05b240d4b660d88154a5af009c01080e2a5ab0ac410e52d382da05bc70e52d180b211c2967c351068204ca966c01d24214b2e01f80e32593009c11052b9a42201ca924c039249201ca7e5c5070daa1c3a510c6eb0e8912de1da83bb075629d21d3c4b7074225cc1ce89768743) (ReplayFast.packedGroup 6 0x7a484f4fd1a5ee3f42aa0cfe105163ea2a9fc5b10cb954f632e854723d52f4604c81931cf23db48598bd0977702645dd53a182aa053c0c182e097a32f4c5e890711d7d22ce152862f0cee22ca7d5cea71eaa3eac84c93a11fc654ee0b69539810a431c90d5537a12e3a9c7aa8fab1fc605b411790c727f154d60aa814f07920f3417e551f9efa547a853c57f214d54be2c090849ccb54bc0b6815b1cc954ce0ba8ea2aa633c547a88f5318723d62a97ceb502c239c2a96c3b3130554ae026808705f654a607b8379025d549e0c3832507b94446888817502b63342a92c9ef15962b1c2f889ecaa4704fc0a18015094209eaa90c3d701c54e162bc9384aa3f3eb41458fe4aa3b095c125835aaa370d541a1812eaa3300347594239846a08e41ad5513aa260a3c1508cf6a7270e1ca8c51998a0e140c52a47b38b2e3f54771906123324e4a3d5c7b30f56079aa8cc497093205160a2801504f554560bf93c72a29545e0c3843103cd545639c8822aa2733ec1458d0ea6933c141458f149e1b4d24786551182d23bd2888d11119d5543e1c0812eaa1b0adc7ec5421a842466c9db550b82da0212877c18521dd5426184830d0435541e21988ccaa0b0a9c1498d0ea9f301541fe94f8aa0742b417b5501858a3c7aa7fc42b05e553f61239260a9f349eca7c5189807e503c0128055231153ee21582faa9f30884a3fc30928fd52867f3862f294153de2d094dea9df1a8ca7754f585524c0a11fc057047d53ce0b394f1870e4a9400a813ea9df10cc17a43c58e6e10541e24cf5812a026467a54cb85260a9ca65541d8d5e1ae4380941ca9db067c0aa54eb8306077aa74c0951695539e0bf81671ddd539661c817f17d51b46368873ea34b06048d254e38e620f7aa70c52502ce4bc2a10c7372841537e154937ea9bb0254590514d88624532886c57109710f8e1f1910d07b9536e39a9420a9b3220c29f4b458d861d125a1cb4516860d6aa6bc7010ce15356190835a8043009c01080e4a9a7128429c54d18a3234fa8d2c0b32349533e33c862f0e6e05e474154cd8b061a3425c5123a24612e2a10c6792841532e9438d0ea99305e4042528785524a1aa63c86b223e52f2a62d1472179530e31a8d12a98306fc3ee43e785520f9aa5fc4d926e552f6317867b0c8d52ee317867b0c8952e61498d1290bf217c90987bca18b147c86251c382fe470aa5bc4a90cf612e213ac38702ce09d45f543978e6a0e5a9eac32527a952d60268100988f4ee462354b3812a34caa34d46909c952c61498fc0a95f024c6ad54ada7fa0cb627186b50976501c97e8187065952ae0b0947917d552a67538ef32166423aa23c04d271600ec8fb93b91d76511a471c56911c5529e026938b23e152960488d26a94707a487254a19fc251e47665429816250a2a4fc17b293b1cd4741549b82c20212a4cc4ab2739468e04b91a2a92f024c6af5495809a430aa49c67d0d164262916c16d245952460f88028a91f3a1c9fc8e80a91b05b40ad8ea50362399aa45c2b129130c7c1ad5487812e3d5aa42c2b728db12a4a365483812a34c2a40c095013233827d0c2971f4151fe1b7835aa2030a94880547d81323cba7c0c297050a3e02a3dc72104764d82a3cc4af273951de0888165018951d61588a3ca8e70e1c94954718e620f82a37d2130ab951b6317865ea8d7452432554698976037aa33c193119d519626a8855274d518e044802301ba0dbc0ef546186460382a2fd19b097151762bb851f24d5516e14e873d0c95516615c863703d61ab282bd057217a01eaa2bcfb71bd149060409240a8ab16f43055453830e0c9407054518e7a05ac29e544f8c6a3252a26cfb719294a2e253928aa897151425c544990da17faa23c721119e069c89a8235047643f423a538b807604ac9c55445a336192aa21d135119d510631a8fc0a87f011c759543da39a258aa1dc803243d50e6089810d1d4150de26a94358ac2156aa19c62f095a1fb2a18c62f095a20d2a17c29d0e7a4a12a16c3ff0ee150ae2e98474a7270e1c9c95429816606da4b1d0fd01ca037c1b989628b3f07c42cf54278c6a0a1c3234c39810230e2a0ac07f2829509686e9042a8471cf4a10c62f0c8d507e3b2872e91a71f4c469541d8e961ee2a0dc51926c550660d888cea3bf01fc8ef53ff82524ffa8efc52523be4f6aa0bc3d7044142a625090a8a82b147c94f53e1a7c212e2996c3512659504e40e9238a82302dc014540f86120c34110540d894a129c800540b868a09aaa04c80325dd501e01c81210162037aa02c25d049a0d6aa01c18502a5500626c93daa7ff0c8c95953fd824202c408353fb864a4bf29fcc635051a410a9fbc51f02d64bc29fac6890cf640e29f9c51f27ad4fc62b99144939b129c2b984b88597100416541b3807601340d989cca7a318dc9e851c5832647124e6c9cd06b54fbe0da82c911cd4fb614e9164838706c40e153eba1fa00a2865c287219542a60ac90a8a7cf147c9f352858c5e19f494253e9864a0f7a9f3c15f0a754f9616481b5011d4f8e43e92eca7c34a7c43453df863e086a112c24f04494f7605b8154847f172c11f53db832a14942a553d980fe14948e5872ca2974bb439e914aa367229c45590bb067646cc97753d782ba4bc29eac0b3030a4aca927c5190ad2493a9cec07f2739237e46f805908e6)) (q (ReplayFast.packedGroup 6 0x64c0db81f7069e176a7d5c0871e1b0b041618fd09df7112c23f93a31fba3e9483c8efb006a3eaa785c07d009a4354256844b1e1a3c2c9d28f551d7e3d8478d852508f215ac26c863703d6217425186ad10aa223caae4f0d809a435404c84ad08963f8c83e8ef30c6e15bc26c91de912701340378f0d13e64bdc09488929faf423c04c8f6c95bf19fc22586051eba3c5ca62928a83ef16f456f8099089607dc9d18fa520f200d40ba8fab98722faa56fc56f15bd07de7ee8fdf0a3207da7c7c44b275252644344f0d84c601349c84adf89b22b7a783ce131b253c067098e9c9d5b064c043804d27660b0485e8eac9bc701346f14eada3a20d148e74e6b8b624122037c04d00de378e01e8895912a02225e8c0810c6e07ac9b84a5b88c6193c2ff4895809a4ecc0d292b123a106ee78a8f170c0a3c62037ce13037622540378e2a945b384c71049d39c2638a244ac8951fb1273e72286051ca522569ad806f0376373415b8e391cae11ec33f85bd095a37e472286370b0a197c2d88871097121ce40588948a9b384c7cd41bb837601bc2a680991e191536a8f81ba838314940fb41bba6b6013470981bb095215340e08dd91bc611ec33f808b0b7a0adc6e9863723da197a0e0c54d037601bc9ad804d0116384c4ae82c10bb6395c715867f056e12a4026895d0b7a0b8c6f88d8d1b7607040c98585095219fc2de82e308f6181425c8df510d621c49c78803103a16c452d90a90cbd15360dd854d009a022c709935b009a257415b80e710e619fc23d80991cd63c1c7808033271e0724a4d8eac8a9b06ec037854d1c2602647a5454da6b601bc0dd8fd9006a12a402682b70a9a19fc2de809905c63c5c3028f19271e022475781931cda20c6451816109423e3a302c47b0cfe27444ec454d81323dd20ddc1bb00de38e20ddc1bb00de3eb20e4c6370fca1f7486e88511fad071e871886321ca196c2a641bb80de1814026935b0116384c4ae82c10bb6013415b80351c2606ec7398f151e823d3c31b9043103e437442a87e513b202147a98161271e3ada0ddc2b7006a384c0dd8e9d2a763f520ddc2b7006a384c2de88311fca18dc821881f21ba0cec42a87e5039202140e381bb2ac6274c17289ce93b311fc8fe48318b7a12b415b82e31fc9070641882e705da273c0e08a2c906329844ec82e503822a9a302d35b009a022c01a895d056e3eaa174c4a90fca1f743ef85b10fda21aca25865c85c718dc986921a83ef13649b1919323d507262fb860524c101be9ad804d0c5e384c03781c903ee12a433d82e91bb236e46f1847b0b7a20c49d488710b620b8a418c5851bb90ba614980991e0107de7be8dda8393384c02682a5051a37dc6f781c90115072e039952905e5072625485a70cee0a3415282b71bda36346dd847b0b7a00dca3688b5116e16c43f8885510f621c48b18bd1097200340fb81cb0392030a037ce1326b6013403780e705d220c46ec808b0b7a11ec33b862f056e51b46e991ed916a22dc40e88551faf43947cec00f22c520c6709804d1062022a783cf092a863c1c4e8c855289120c615b8831090a11ec7ce4831906221ce04c8f02906319dc31785bd28da22d445b881d10aa458c007809921ca3c02174cddb1e0a3a047cd803302da02143f285b10cee18bc25685bd05c7430432f406f8c5e4d6c026895d10e60904131825100de09cc9ca82e90cee169c4188645114e22ac45890bb21c6214419d887b0fce0b8c043907113a22f446d48e271b261cb46e04bd188f651524e8c035010a07fc732800f251d0b8e15b82e305d6410c8f68ded01323c4a418c2e90b4e19dc4ae935b10e601bc131939504a20904317804d1062021c0c9907113a236ac6e18d951c4238d4292872d1006222c9b18e3093a300d432288a711560cec93081ff00325282418c2b7291d0ba64ae935b10e601bc1319395109e0944317804d1fae19ec4188d991b9638a4225955720e2021c17182e905d627440e08a2e9063098c9ca8251009a20c45e8808690630adc4184fd7a6b621cc131939500de0944317804d1c6e418c753908f006a112ca558ef320e2021c15b953690e700f4026807708ee123c4398fd70115558e0b6948d1d4247f474e4fd78b4e19dc31782b7291e52ec453912f21c62194438904328da4ea42de8fd70b0a3c4aa47c5a70cee18bca478def1c42486c25685bd2619523e01a8645114e22c487187e7291e410c042816d1e2921ce01e804d00ee11dc04582b72a6e12a433d88311c86372c4398df6906300d404c8f1b243643743f28831010954de71b80352a6d3e3e0428f8f0cbd55862d389de9167169c45948738b0a486c43984b8aabf136457040fb81f613a29bcc1eb26f15576231865b0a91556e1469260846b0b0c11a551989b206549ed852502ba222c446880310aa54640a054f1852253c2aacc2e70c51555e7288dcb27b236caaaac28d1bdd554e5ab8b5506b555465b18b6106b5553e01d9508a3db19fc8f6554d9b9214646e3554b8afe15946e4553d8b622144a9e55498952129c72a5547a63e01ea52fc04d0586021c1fe82fa94b7368c90d8db693bf296c4ef85f114bd3b860b08ee0aa8b15bc95755439e0e3c0c78491fd1e1d53ae0cf94eaa98b30e44344a158d961afc50a406d80da5312734c04d010e075417d484d909a059c0bf8e68a13f) (ReplayFast.packedGroup 6 0x11ec5f78c111126322a0e8c06f038e25745ce809918e1071e03793b9009a017c86a81d123ee07e40e38b7d16e20ba65c886051711071e02f806f2772013486a81d123ee07e41748c4b188a1214624867f0bfe21ac40e88690ad62f7c4ae884f007a1af435d835706b21c0c0f98bf7005218dc0f5828b24360adc0438193033e2ec405d852528f24eac0e3892505de242a174c05f00de4ee402690d503a247dc0fc895d109e00f41748c8118ee11ec33f85bd23ee2f9c01a844b0d7a1aec1ab8359009a07cc603802903d60a2c98e82b7010e067c5dc80bb2756090420e885310d6228423193a909ee183220ec07d0fbe4ed404242e983a201bc02f93b9009a43548fb81f9083a18145f2847b0cfe16f4225807d12ba213c01e86bd0d760d5c1ac81f3180200a431b931d05d20adc043819f176e02ec7c787cb024a1584a8b8c3a883b017c03793b9009a43540e891f703f225744278c790ad611e42258c0b083a12e433d8c86883b18dc03e83d190d63ee463f41f983721c0437f87030e0a0b346218c6918c216f462a84d915d22bac054870b0e121d4c3f58c75109610f420e8a9a83a3013486a806f2772074425481f916be2dc45c885bd0cfe3f645b182b705c60a345ca41f983a201bc9dc81f901322f0a0fcc1d100de2eec0e881f90cfe16f4254806f01322ef4a86931c83f301340e890d500de02645e941d180de2de40378bcb17c6013401a81d118c24e3c7ec8bb517fe0adc0ad828b2a71074603793b91886150c256844b00fa00f402690d500de1aec1ab835317c62f2c634803503e62ffc014863703d60a2c05581d1175250a4059881b0a4a2ed20e8c28b006a05b404287e107a23152037c04d03ee01bc4ae81f903a2384c71641d183f201bc026895d111a47dc0e8803d1c263e8c8398e9f1fb6463c145854d1dd5223644681f900de257470980991e9922360fc806f12ba1096709906683f301bc4ae8425101e225472a895d00de109440781d1112a38ec22f884f03f2373c4ae8e47009a43544ae8de3038b136423c857327b6222c446888f1006215443b886f1d66118c2ff800d243e071428a85e91cb1378e4ae8db6912b10940e8880f00de257444a8de301323dc26f1c895009a10940e890d500de25740fc8de31f763c3c7da8ec708f615cc9574de3912a10944ae81d100de378c0fc889512ba117c212880f109e074402690d500de11e42b584d901323ddc7618de72a02224c7bc4de78a4a15ac026895d010e064c2a5888f10de17fc3448f789bc702647b24895809a10940e8880f21aa01bc4ae90991eb2424c0fc90811dee11fcaa241f983f2109601e804d112a1094037895d1bce378c756895d1c8d3ab675684a508f2013486a895d1cb2373c2c28e5b11270a344494ead92ba37ea6f1c95d1c7510966f184248a9b3ab4859442580de25742128faf01323c3a212c06f12ba10942a68035009a25747848f71271e3f640448ec31e3e0adc0c981611e053c260b68099006a01344ae9093271e3f640448ef71fce0adc0c98f038516021445187e509425092212c06f12ba10942a6d2071d551096037895d084a15341458f1e8a9b01bc212854d12ba3d6402690d51eee11ec2558f650ad6224c7bc48d182f646e486f90f4912718d42d3868925ce12e22a6c06f12ba3c7a1e8c33b10aa21dc1e8442581322574212828b1fcd109602690d512ba42640b68035010a1f943ee87e1102e214443b8fe721020f46255810f0ade11fc26c84630a2a17c42f1926080df013403781f7807a451a037c06f03a207dc40783d1084a389c7a3809920c1109603781d103ee0f4402684af084a370471190d51c5228b433f8485112636a40ca8e2502be4a2c43481bf0c6e37b2212c06f03a207dc1e8804d21aa109404c8f031e923d0c33f84850bfe21ac40e854d1e251f2e0b38ade8a9b0a2c860921a884b01bc0e881f7112612bc1e88f411dc6065403781d103ee153401a83d11e823b8c0ad8fd50c6e0a2c82f8263837e2faa0fccfd922d20b0482c41d1901e00e41e8804d27664eac21288d104c60744a5641f7809a4354449844b00de203c0fb8f0b03f238d46e48e411b6211ec2c28e490a3e4ea443591e11be907e6037880f1126013486a81f71e1616f47d58f091d7a3d4c7af80350cfe11ec8a28f672752147c0b4886b10e221a43ef887f0f962144042853b03f213c48f54fab813201bc407889303ee3bc40ad81f700de203c7d4803511263bc403e84ad089655047f08637218a4212785cfd71ca107de44984ad03ee3bec0e08f0b0c0a3712785c89303ee12b477d81c10ae611ec3028dad1be218dc7c741c19c6236ac6e1847f032a070277dc04d21aa372c71b8e431b6615cc23c84d9032a4f6c445888d10062154759800d25de392a407d24b272a0d04407464f80fa12b42258f551d7e3d8429284790ad613642a5888b111a223c41a885510de118c32784b895bf00d498941f791263c2c0fb825184a211ec56f425180fa12b42258f4f1e2a3d444ec86370a3248fa0fbc8931e16013486a825108f607da128c8931e16013486a8efb03ef150c037803907a201344ae858f1f5609441399049016200a40f986c709c64ff40c981f6a0933eac2a1806f07a201344ae88d109d20b0c82480869f57150c03783d1009a25744f992f701f63eac824c5430b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x16f4225867b0c5e12a430289cd1be221ac4388869010254f4a1841c18cf601bc864847712ba0adc16082e705ca51b42ed8aa70b62073c43893a88187112c024867b0c5e01bc864804d21aa12a40dd922b021211dc5c58b8f1c8637dc6cc8585010212e4435887110d221b440e94310b62214443b8fd9056e51b433085c1018639449c78db3282a392a061c725089618bc9ec84d90a423acc3a98511001e132c13e923910860a44025c837071501260dd8dc3037638e40dd804d03ee28b402690d5037607dc71b80490a9a203c0e08e348093013486a81bb03ee38dc33b8def1c6218bc6ca804903a238d2024c5bd095a2ddc5b9806f24560424864847703ea01349c793951fb202246d5835d056e064c05681590cbe22d445b87f11006215409f916307120e1c000804b00921f1406280c3105a132c18c41d1809a43540dd8e370b7a12b433b8e310c5e276442c85b12a1a197a0ddc06f219206ec247840f1e9607440dd804d21aa01bc864848f081e3d2433f8f431e2607dc23b825924560a4c26b880f024215342ca8f471d6a021c2ff8193036e21ac1fe8803103a0bcca7982a91e65135e03790c9091e06ec2078f130526074402690d51e9219fc0fb84a904b248ac738803309ae3d1c9c793951fb2022475a8e6506e60e0415b81931062461c2f285a105ce4e6a26bce711e8623447a24251a23e2074a5d909f247106ee0e884a900de48ac08490c908ee013486a81f70376103c12884d70b7a19fc7b7938f1fb20adc7608f1d1ec618dc32f88b5116e16c43f8885510e247ac9d4880f1cf602b40b084ed0066031226bc04d21aa3dd2128c2511ee9133615b81ca837701bc02681f721aa117c0e882592456257420784cd101e04842a6859501f606ec0438193036e0d3c52f840307fa176c35282f30eea0aa426b8f5f179e2f347b68ebd1e7616f41c38a6b151e279c54484db05a1135e22584a90c9e181475c94e11e6d133620781d10cf618bc03790c9009a07dc86a84a908ee1334293829309ae4e547ec82b70a5639e42de865f116a22dc40e88551f3a48e2295c04d0112064c7ec82b700de4e3c14990d5219211dc019852b0b7a072441891b922b114ae01982931d7e058413a918729ee3cf226bc44b1cee00cc26b8ebd02c208bc3ee94151ecd135e73b8f6d179a2f3c7af813709ae05ec7b344d7806616f4149867b0c5e112c254807d230e08bc74185a30b4a1f743ef8851253e21ac23187232752135c43085770a55149e254806f245604248648477009a3c6478d8f171cda4e3c2de80331fb23abc15b80ad02c2197c45a88b70b621fc442a8871018a118c27693a8899b09442a181bb05263d8473c88d11ed106ee0dd8f1a881f02640e8c06f21920744247906500de432424781d1009a07dc7ea8637081e41849c79395101e3f647718e651e020adc181c0330605103e03790c9091e074402681f71faa0a4c82e8f41245609642a184af081e3a74090854d0b2a3b8c04381b707fa0bcc15485970f6653841c3880900324c22207c29311a2417a0e8c1d100de01340fb840f1e2a3d4c31b938f272a203c7ec8eb71ce60adc0b0803306063d5a207c1d1099a01340fb840f1fca153c293880f2121153e0e8840f1fca01bc864804d03ee0a3c2cb9091272a114ca6f452780de432423b8fd9056e072420e8ea8881f074426685bd00de01340fb90d5095a112c22f825924562574293854f101e04842a68c5f18b603ec7f0907b1de2056c2ca8087036e0d3c1f48a5f0806102c1fe85db0d4a0bcc3ba82a90b2e4bc41c3852914d62a3c5448a930df20aec26d840f0679165603782591e19149e33b862f00fa01bc8648477009a257413f8293054e3f845fe8bf90b2e4e3c9ca94df26524b6c7ec8ecd0b4207a435282b70eea197c8d688b5116e147c2938529223e166443d86430da218222a7c6770c5e16f402681f7095a01bc86484770a9e1654752938f272a3f640448e67056e5234181865f000e504c45a4595883a43040e4454f9d0e10747ec8e6b0fc9133602681f721aa01bc7aa8fe3211e18dc9c79395101e3f640448ef31d4e523415b8033212e0c0e149822f04ea1f942cb90dd0552528c99441d183a209441818fdd099a0a4c83f44cd809a07dc037830303a230d4266454d80de48ac0948121009a07dc01d9054899b3f7431b85bd095a112c03e806f219211dc12c922b1d4210743f287dd039216c442887ed056e47ac2a3952b0cea1972181c1d10b7a01bc86484ad089648ac084847713b213642b7885310b2215c76f85b110f214442618303099a478414985192111133613f806f04b200ec0268ecd1fca18bc33b82a70cbe165c15b93890397072c043430380de432423b856f09b248ac08481d113b2215c43c85150dee144436a8853103a1f7c2de845f0a8603ec02690d5089609644ae841d0a9a18dc18191e10a32148429184cd10ea1f4c2ca81ed0b3217542fe89fa8a9b01bc02681f7186a3a1a0e8c06f2192013486a84771fc641f47aa854d1d4e0744149909683a315bc0e8841c8a9b01340fb8c3500dd074631b87e50fba074486e885103263acc043800f21cd1076019950a83a318dc26c84ad0fca1f7486e885110c63acc231854f001e071e32d90e480df01344ae806f2772071c62890d5191231c40e88bd723ee321463e856b094a) (ReplayFast.packedGroup 6 0x132e0248403095a19ec1528099195e10966748ceb083b11e4207c577224646e2201c09919e10fa60248d5f0092339c64e8cb700fa112c152841d0fba50cc1e8c049196e327467382a5083a1f9486e87dd0c5e01f46ac92eb0717147c6ad8ccd0362344c1c4c1eb27f24a9415b838527810d9625684d9287e1d4442b888f0a910c0e14483028633344c03e84ad089618dc14580850fca1f7486e87ed26f2147c1c2831919990cf60d8937c863302cca014303870e4de2174c8a70c890b9632a92e48577011c256935083f3465c45841d18896146491f943e839f16f433b8483048e169c944930e8397120c02382470faa458a0e2c51f239644720e0d2eb10f906260409268827f05f4090c73d0a8101be61c887d11c501b628c84b680932574026806f219248ac23b8109009201b437a93b918a22c3c86a8c8918fa31c409091f7223232145d68c110ad606ec645412180da01244ae8c71173a02645eb406d809201bc864895d00da048409f848f1e9a0264716413f82420124026895d03ee1092090c06d009225740908e5b027e01b4090804912ba02647bc413f80da0484024895d21350486024804d12ba048425290d503ee06246e78e47027e36742a6880f1b6e071472a413f82421294024895d009a435403781891cb21a2486484771b9e391c2c284b910d62074401911f1bf618d45cb8b9b03ee48ac0848259007606ec72a938f272a3f640448db706f20dcc15b8193015a056409f83871c3e0aa415d41bb894a1a2425c886d10ee21a4428844b10d63edc88f863501023ee4291852109b2118c28885150b76132c2f187090c8a190c148873e831301bc02681f721aa0484024895d03120a4c0dd938f272a203c7ec82b701323ddc73e8ec30d1200cc0b08275230e53dc79f41bb83120a4c31a806f2192013486a8121009248ac084847712ba02642528f771eca3dc434484d90ad617fc435886910da447c42888770c8a118c2f1851483130484024895d01323c7a090c04900de01344ae81f71eb23f9c71d86350242150c9c79395101e3f640448ef71d560adca468302824301244ae804d00de38ec14990c92102435484c845f2456042423b9093109e15bc26c8edf1dee1534755816d083a1f743f0885110ee118c28a85e90bc6461a024c06f009a01249dc812123ee44640c48bf7188a31245d28b71189a0a4c4688c46831304848fb8049009a06ec0c490d5190e31ec3028c82837704848fb8049009a062486a81bb05d22df20ddc04d21aa062433d862f095a112c0378259024248ac88c91f700921c0437f90c908ee257403e81bb0b7a070414980c3056e021c734819f03ae075435287bb0e621fd445388b110a22194a1987e722c647ac32e80010a8e08bc5d58161177107066038605180106ee03e804d21aa062433d862f089601bc09091f70092432423b8c7919020f442ff4189824247dc02493b9009a017c86a81f8824301249dc812116e22f0c04c8c42824301240908c6d17aa02645ca4121895a012403790c9009a435423b81890cf604845ad8b7d172216142de84b910e23f642d894848243013403790c908ee012486a81890cf602645e98bbd0b7a04820c4cc6917fe2de42de867702430a4c86080c38c5e12b432f88b5116e207442a91d324710126024806d80de48ac0919447009a44649c593b304b200ec864895d21aa01b445e82c103de4c2c2ea914d257d01260dd80c31b9a06ec03780c31b7618dc024804d21aa372c33f90c9091e37042de8dc503ee096401d922b0c0a37249ca8fd906f20dcc15b946d116a447c40e825104fe0a4415d8dbe818701bc864848f0376030c71580c3009a07dc02484a90376048440789cf03810486061806f2192123c02690d5009206ec12c803b024206240e58121056e012433f85bd018601bc86484a9037611dc6fc8e450c6e161432f930727510626026808b00de366c15492d30cfe16f4026895d05820b9c2ed89bd03124e3c4e741218186013486a81bb1cad030e03790c9009a07dc24790d5009206ec23b8259245618bc06189d31c4637b42c28081275221ac4348803039e04842a6880f0b2a36a47138087032a4e7c29281b7002e051c1fe838705e60aa470841cf80de432424781bb0186388c02681f721aa274c024847704b200ec0e781cb00de48ac86484770376012402690d5091e030c0fb89d31c46073c2c293a910d6207488f8ded0cf618bc12c803b056e0744713939506f20dcc12882bb052238420e8c2b700de48ac86484770376012402690d5091e030c0fb89d31c463c1c0e78585275221c42d8886b103a200c88f8ded0cf618bc12c803b0e5a45546d48e2f03a210cc15d837327210aee10d821d03d2168413e8643070a538a0e8c67b0c5e3844148914b1c49073e2c293a910d6447c13f82a9297a459c70840c3809201bc864804d03ee123c86a84a9037611dc12c922b12ba112c06181210a9a203c2ca80fb010e06dc1a783e914be100c20583fd0bb61a941798775055207042de81cf1b622e1c5c18e411bea38649eb83870a5229ac54789e715122a4c37c82bb09b60d9419e41c1809a07dc407854d21aa3bec72840c380de4324247804d21aa012412c803b0186070426681bb009201bc86480c30b7a19ec254847728da16c443884b90afe161471f41c18b7a01340e0808a839f)) (q (ReplayFast.packedGroup 6 0x356c66687e703622b7c67f808d271e096c16082c3231101be025816f00de026413942bd8b66096ca6542738092329c02484ad194215fc33d84b910d60af464c827309ad0af602482bd192901be0258049193a01bc6ae8d591abe0124a5c867700fa148431781750b7a12b4042800122c6499442c85190a3e16c46ad8ccd0cbe06c493741ed80020212037c049009632740b78d5902ea01bc67f8d5f006a01f4024844b0c5e0a9404287e50fba4374a199353071501be02481f5099a344c6ab83890af6357c689859702ea2cc459a84ad08961cf49f9806f199a356c05981b102aa0e1490981ed0abe214c1e243898526357a15ec6370102112c8f08fb90a3e328c9808c8e84e70a4464a40f184e64c2c224821e8097027c02540afaa7e2162025c0911bde02440b783890a9a38e46ed8e3309da011c018828d0a9e214c0f5839b0c6e020405e84ad08964e9c2a390e30fda1f0c90d93790a36147428f80f1015e0af40254547808e00c4146854f095a1f5c0e78e3703d618dc040844b114e536c71e86a3086638c408981d100ca38d412082fb056e1ab428f85468a9f07ac040844b103a478400d93790a3e02ac1c294031b55153604080911c7238cc2668e370576146428f8e350a8f4c046d544cd84b616cc94343898122133471c8ddb09da165c148816f095a112c71981770e7a01bc9f98e351b5606c49be83892426207ca32855e899b05bc04881f50b2e12b42258b7316ee38e4719829127e61cf40bb8dab00de38d40d8937d070a484c2ae855f0ac213540f6885309da4e9a0f6c637089621fc88f881d23c215043238649254a146c28e86db0cee07b4266452baa12096c5c64235807e4f3410f871f23b207bc11a92288a533ee4293c86b2515135e33d857f0e7a1196a6384b8878b4e3c26a804508c905be02483c509ae32740b78e371c6638e46f786370102120c2de8047095a19dc93291290a3e146415b8dab1c6a06c4046416f878a135c0248c9d02de13b62408e3082df0f1426b8e3302de38e46f78637010216cc6e18d9502e2096c0248c9d021a12b40968e3103a2132471a84ed0552165c0c8873d12524cd449644ed9b2a38c42648171005e0434225871f043a0c4406387ef2866147c9c78daa89af0f1402484d709da339c0248cb71ab201246ae845f1abe2224019816d00fa01242908523845e344a290c6770c5e16f4256844b0fca1f742d8885128664bac32f91630a3e356c15b8045199a145e0d8808e89db0f1427680911ce513b626b83c509da02440168f551ea2072c0bd88530fbe08bc78a44ed878a02447ab44d782de01f41e2844b0092135c6738cb702da00cc6898d5f045e1f74a19804919ce32dc0b68d13006608bc3f188830fc21fcc3f2912f0fba0a4c2d9804304b601f43268d592732536c28f8d63199a1a8c0d8812d1aae043c2bd84c9245a15040aa814f0e6206441e6863e89af02441e284d709023d3a26bc3c502de3d5c2d98e7304b63c54149807d095a112c3268f5123721f943ee912f10a250cca9894db25ca4e9c28f8f5b0b72135475b86a30c5206c42ad87a30abd132e6df82911b75119e0d8855a878b117c3268049078a132c233809f191a32942de867f08f604b464f84950b0a043c4a7895312aa09cc98586a50f6224bc4a885fd12ad119e26583c502de012426b846709b711e464f44678092329c33d85b3191a096c256844b193e161425c886b10d221fc6508171099243d4a0a85411946323c39e938f0336070c2338c9889af027c265c3c502de01246488d8908fa132c6e585bd0cfe072c429885910aa200c2d8886d1b9a51b49d482b71b8e552c0468193036244746cf44cb8092324423e825b0b66373433d8dc50656132c6e444cd8fa6226c2d444cb8cf612b42258dc70aee12e443494151b3e066c0e1938f0322119e1e6871e878b02640248095078a33c2212c29319bd0f1633d8049195e12b466f829308490c4e154950682df01240b783131e0a33fc0488dda862701241898cdd0132324a189c095013e36e20b7c313078a05ba1f4ce9b2336536a1e2c09f078a02546e6828d1b750f1604a8dc51b9a00c46c4811108fa011c256844b0cf60cac6e48dc7099215dc25c886b10d221b488f87f1282a1f64a5d8d9f00ca07ec0cd8157018d0cae23e89d1287d072e023923282df05bc6e18e73062600c4023864d1e9e120408881cb1eaa4d247a8817b11a213248dc8f530fba1f8442887d90fe64e9c03280c7018a13541208315015602b42cb8eb70362070ca9a855f071a0e44907416f862601240969439012238c40b78e311c6615ec6ca8171287201240968e392aaa38cc01881cb1c6e0cac35185931c7a24ac49f873507b625a2195c62f1c6238cc2568def090200c4023844b010207ac0c481d11b5638d40d88389103e1f643e3806501560904a9a416f890200c40e58e371b2a38e42cb816f05460c5419586750d4638f41e28587082a1cdc420883d10b623c43f993a70f3a13c4063432b862a0a8c22f864d06560acc49a432b86661bbc195431386260fa2195d04b06660cac1b886290d660d0c2ee43138092132c6488c8d194e2c4458a8ca1193e15fc0b8867b006e12b423c810f099212e4435886910da21fc3f8885110ee150429d80c5018e145c39d87330e6a146c006831308ce458c38685c111a5) (ReplayFast.packedGroup 6 0x333427684cb10fa227c26a853b08ea13c427785b9089218241c485a719fd0f462b480590166061401488ff0892233c23a819309aa493a15ec0410092016424692d108e6356426a85c70b9a132c66680b3057909de2cb82770092355c0b99419199a356439e857b2786221443e90dd084a344a13bc0491ab63564153817300fa18bc976887d110e4bac3f3824b801202120b7c0630c5e19340488b7502de09dc71b867709ae0f4413f82352aaa376a11ac05904964c0c988844908ea092c9dc84e108a608d2125c0592772092c12b846487a338cc9808dab1c6238dc245811307a2376c01885a7048e1914a3391b287a34c046d58e330a3e057c0208059064a0f441548e310092138428a937f273604cc4a1451589be13542bd8b75277216848db8645115622b443b88830a2a14f41cb87070e6238f4219875d0f76154c46744d78122018c71882771c6e122c0b7811300820164317864d009238d4257856f1c66163c28c83c51b56132c26a8475089200a44678721058650a21e2c0b3030a00a4224847509aa258c26190ff0a2223e447b887710b909de0b7809100c638c40208059091a133496884731bb638cc2e385cd0af6135c9808dab04ee555428f815f0c5e144c6ed80591bde07cc1e280ab0051144e453887d0c8a14ec2d084c308b90f1685d90e325de4714821427789be13845ba93b90cea19e471e8433078a454413b44d780b2123423985cd0b8e018c0b792d1008243f415ec319005105be0488e310b2e0af471b86771c6615ec0bb873d02de135c71a416f8c5e05bc8a544eda17651e400b921e857b02447188e330af605dc39e82bd09af50646d5851f0a7a221443e90dd1bde109685d8291272649da15ec09100c61234719805908e616e496884d50c5e193471a858f095e10942658e3d1b561a8c15e44cb8ad206548ef93db002e5024445449d81660e44a014465a44e02221e8c47508920e221e2c43322a207121c4c2a9064a4c0c8588222863313340f942bd80b2010424684730b9a451c9dc8389068a4e4213bc5530aa2239c3dc82c311dd07163e087bd0e261d8c1ad41c185524fa2031c06f0092018c0e082770631070603184a90c5e012402c8277038204b404c8c8d193e043c15e88cf271e064c64a8c8f0102062c65088f303890af60248159119e06c464741c184ee018c3178049025a026464682731946327c0878ca10b1e05c40e04277813e018a139c57f0ae63922031c04900c636540488cb680c7018c037864d009209dc64e8d471aba00cc0b6805904e622cc3f08cff0fe621dc0218d57021e3564264857b018a02ac0149311089211dc7f7427780de0af4017810d012238cc0b883c51c6213244678193036236ac056827722390f1671981710c5e012471a8569025a38c42c781c1a1ea23e447b81c0818f139408188ce80c701bc02485df00c632dc64e8d47006605b4246827325a21f843f184d50fe621dc4418d591aae043c264857b0a76031c2898541093a1cf439a83d106c5018e03180911b29018e048806302e238ca031c049012201bc710848d25a20f145ba8b79021a233c3908103058642b42328553025a253c031893088cb2dd40378e21091a4b4446781030e420b0c326805908e617342dc8e35036e38cc2128e3d0d46163c1c444258a3212bc31786790ea20e5c32e886510f90f16719857b1c610e2e846856921290e0e3898382871301649dc8427209e1c4c3b987bf0586102c47343198132326a172cd47057b0244710427382da00cc024852282df0a446f740f18aee12e2037c04b009201bc6738c91057a33bc0788cdd19e211ec33f85bd095a0a942d394bb114e22ac897885110f621c48f5860905ca12e2078c06f00960124678806f0092012c22f816f04e6193402082bd055203c46738cef1922109423d85bd08be28ea172c4f719d10af6024804b00de3244673816f04e633ac66f8049095a133466e8cf1054a19ec317803508960af443582e508f233a2172c67b097215dc67442bd80fa1f7c88f8835235e08ba139c049009601bc6718cf10092012c0378c9119ce0a9c33d84ad19d633a439e84790aee1192037c27300de0254025816f1eaa0b942cb8f5700fa0aec15e8f5085cb012c7ab8f55005a19dc8e18f5084e701bc04a804b17962f1c037802d00fa05bc256844b1e2a18dc13984cd1e0a4d247ab8f5103d60af4a1988330d5a229c3ee90dd056e536c11793791eb6055c0b483850d4610cc75b82fb237e094c1329070857b146428f8f5326023ada139cf571e2a165c1478637005a12b42258f512796470ca72822f1ea61f943ee90dd10a249dc75b80b3036205547a7838509020b9413c406f8096370c23e816f095a112c6dd8dcd0cf609cc6e3806f1f6e21ac25c85771b8909ce6df8dbb08fa12b4225867b0996371c39e94bd114e44bc4289415187221c49d38d9f1b9212e426a81b1286901be6e3954d0a3e4c046cf404b809605bc037827308f202640248c9e84e711dc22f8049193a09cc4448d5c84e701246af804904e60a9415e8cfe84e718bc0248d5902ea01f422582730b4216cc67f8035010a1f943ee912f28664d4c324851f1ab61cf466693010b2d09ce31780491ab205d402084ad089611746ab84c30af609cc2cb84cd19fe00d418c427380fa012459b873d24fa150428c851f110e))) (q (q (ReplayFast.packedGroup 6 0x12ac1da8e970ad611e445e80951a6a0eec9c390410c0a124c81d43bb876a3a5c6168c2f275647c4a5382691f2640ec7e68893207d0ed681683b51dba238c8c7841e876b238c1da851f2046405c3ea887d21760eea471cd35202e025470748d38fe2479487a48c5a23a21cc9b947d9815a147c01787d8917b0264798441f9c1e3cc41e0c099202d0efe29284b68777464488e43b98592023a1dac17b1c1d0ec61d883b507820eec53e43b5876228c41df8a1687630ed41dc83b1143d106e3aa88c2877b4aec34d43ad86120dc41ad4335883e0cd420d43ab87560e941de83bb13250eae1d58987078229e21d5c3ad0756263245dc3bd075a29d22a3c5432276151a45bd10922050ebe1cf83b7075e29e2459c34306aa04ca304c7c7128218246fe479d898614e22ccc03d091e014c03c424384860924073429b85361e72127c2970b31012e0dc804a847f093c11f48a18896526244fc6912925226e04d91a2912b026ca40488d853e440243dc69127e921de0dc93f090eb15fc45d486d82de4f12430d3b92775217622591e085030a04993431d8dbe0c7242ac0c71c25212602793fc8da3040c36840ff81fe488a420c16f178d20f62768c6a9037020440d4837895e46a2418c18726dd1f3604087cc903f016c89c46ad81021ab2193d40f064d203e2569264901718dc91f81ca8fe31204a1f47c78b2e1f1c6a180951c391f6626487d5245e51da3eac57726b11f1e70e809b00923fda3e2c56326311efe83a9295239d1ef633d946c8f6718bc257937683a312040e847a3889650ca3ceca0d1fa60a147fb4785809a450c8f8473f8e7e1e140248ff28f0b165c04d8e188ee7123c02982610b66454c3b1c8c525f11d7605a91b68e7f1cfc69f4753a2ba0154162869f1cc2540a39fc597012a3862396d15d20ea4a02392c6c70b6d1c8e018804702261c2e03290cf29f91c1e86e90bb24724ba488e46f98d8e1acc26946f7a56a473236dc1e103c60de409846d18aa64732330c29f1f41197600f90528cb70a7c7c0464f86120dc489a41df824a061c0ef463f82f643848dc46138e1211fc565460d82fe2b7a002c0052479142626c868b15c1141633b85bd0c5e12b432f44ff88fe47d227dd417043d13be27f84ef0a0a2b8a27ac4fb09ea2ac42848ad489eb13d427b8ab68c133e446eb44fb95a22acc27d8ada8bcb0d3436584e487c70d04211840107c5177640b81fe8bb73acc8c9936280c7018c43e45d5858a46ea2e3c6730cda1d7c35445c1870a4a4a2ddc62f0cfa4fb22d4c1b10ab9168e026808e8b2b08dc2ce85d8874f0a04a2c432d865a13a218ec36101820c721d0c3a7074216544c3839f131116561d783a5131d15462a8859515421e1457f459985420a2c7de45958f061e6455745518f2a1e4c3be8aa48a9f15c40a440f9807e0c9411140f781ee03e4044454d9c2e36440b28da68a8f151c85185652105151e2b3857120f1052689d90a520f615f485040cf81fa0524067913c880f022c20380888a4700ec9088078897f12fc07f80ba8a431b9438c4145901620940a2451d82de1b1435b830b061210c4154851b8e8a0f7a15ec04304b60af228ac05908e50536185830f033e06040a644ed818e2e4c04a8b4689c32d940508b1289af233c5b644cb8072436a1e2c30b061e0f12232c4a9189d0fae186830f26490f461358072878b068c0aa438986160c3c0cf8183029901ae5c982851819019e035806700510c6626c8ad082df05bc051809b16b10b96250853e82df05bc02482e5163a026458942e5813e02545ac42bd861a0c247ca425984b2553a13ec28b05422fd213bcfb710a508d61af81f7873a21241f541c5933a0ea44c7416f977e027c59280c7809a07da031d0bb22090046008816f00de012404c809f193500460b7867b0952018c3178049038a031c2a1823500222c4458a8ca50082327c2c28485275221ac438886910fe20742d88ca104ee323ca0a851f02be113c226853b072e14f48c181bf098e1ccc0c9884311ce23a415b93390cc109de02c8049016606c49be802911ce0e140f482b704fa3252139c489090e390a11ac09902dd031e0e2816f0cf612a4031862f0c9a012404c804104e608d423b80110972328c64f886b10d221fc2c78ca125da32640638277191d031e28c8041046a11dc02c804901660f140c280290212112406f84750986031c8e4423580b208d213bc15f09d90946a688d3c818f055c020804912c6133c0634235a5a24c449f541c580b205bc33d84a90c5e012424684730b7202640e29419013e3284647851f00fe233c3908193056e51b48d688b5002e50220e2c06302de026402c848d08e617342e392d109aa01048a393b9095218bc0248273013e328c65085190996323c05980290e424e449918319056e32540f982650646222c64c829104a1004604f816e8017002c008929e82df01bc02482e500c618bc326804902de32745998277057a4c04666815b1aae35642bd81c51aba19dc11a8cff006a0a942d39131010908d61548234838b01249808ccd27722ccc6ac851f0082016424684cd25a211cc67f84e10b9a00d415280850fca1f8c897888329b64f0c29d8d630e62130c3518433038a11742a886130f710af613b807d00b218bc32680491ab612bc02082bd1aba19dc6ac81750a3215a46ab858f07a2) (ReplayFast.packedGroup 6 0xfa64b881fb06c6012423e847916710d8e4b889c913a225c402482ef16660bfc5f080310d462724317898f0cea0fa42cb843107120bac5ba8bb305ce1c849c18bfb187e213c62e844b06c50fa60248b33006211645ba41fb92e2272417786a307d22dd44b8804905de19d44e486a305fe0fa45998be1006207ec2cb8459a386315a0fdc97100920bbc33a89c90d460bfc0fd83e916662f840188c3f00de12b4225862f08620e245d982eb05ce4e0c5fd8c5d06c74e7445387dd13950bae36286b706160c2428d41fb92e20bbc1a486c5131e1a8c3b685df06160c2424687210a2a0bac17682e70c2e18444ee8a23143228a45208a3f147207ec1ce878106c50fa602483e9169e02545cf43e980920fa459d809516fd0bfe4b882bd05df25c422c82e70e420bbc63289cf187d0bbe4c786a50eea25c422c82e70e420bbc17886bf009227240b793832216274c4f789b50b7a1b2c1a684eb02de06e417f830b061226b454a89eb157629bc53f8a8d05521bf4168839d09ba1cfa4f7c48908f62caa4d6c6b70d9216dc4d689b50b7a2b024e9c971009211641738721092926d64f38b6c935b26b404a89b517192746008884088b325c4024834b06920cfc1a6845913a22d0c04a8b8c93a3263c22c816f137625c402489c913a22c4c5b681cb039e214c5ae911f134a1684a5d49d1931e1afc4b88049139227444e989e7812a2caa4e9c47b217d27464b88049092926ee1a68059137511664b8898f0d7e1adc19f8c65139e30fc1f587210a2a010c175845917c21c6cab049cf92e2012459989c90c5e19d40e581cf10a62f8488f919f1349272e1858309045e1fd4159815728e1269602189a505de4f3a4e4c98f1392031c5a549c9931e31bc4dfc095173126f61f58721181e010c15b93f917d926ee96e8a149373169c47144cb86120c3c26549b78c6a18bc60749b58b4e2d724d6c5a106960d2419f834d1686169c59089a58086503a4c7c0c7131e1a84270498f89c226944c786c90d8a0d2c1a4915d058a2dd402c808d10da17640d4876f0ce526964c786c90d8a0d2c1a4816f0d52496c8ae82c50ede01642ec8672931f1a7c4b8c0c709c125be185830f0a3e4b645d944e189c225b65b28c1b012a2c92270c96d013613824b6cb7501262cca4b1c4790971006e00d813d2549255e6958c9702f632c2498c05100ed24b6498892c8ffb0ffc3b741598ffa255c6d78d9702b2371a299c29f0a6524c64988bc101362f2a4aec6bd09a5153601d854c8b031cd42c08a5692af255c7318d8892af05c40af8d86926b05946d248b7916e0a6449a47b78f6e1aa24a9c3fd07f6168a116c22d04d5225644a8779113652924a8c78b1e52026c7a8494f812a38124a0c0491c0914ce1498fc48a6314cc2984935850e374a498c0970132307a32dc65b116d1536126854c925f00ec38f8076925b2d6c5b380a316f10d5e1ab93bc91b754cc739484d992e38241238dd48f93025c7aa478b812e026480645319376269429889ac8c0717c430189b88be317c44b685e312dd17c62f885fd136d1de63bc889b112a3c923bccdbd192202846e145eb8f161de44e445378f8e382c1418df8862f0c5c2f54535a28a21dc2b58f5c8a6714dc299853515b914de56b853715e5151e6688ca102ce34f213ac28f04e905262a381488c331dfc4e54607936226cc3bb89b48c030174a15454d83de087a0b1c1630a9a21340bd8ee08a9b058c2a645f780de33922facdcf00de37022f9c5f32a4a27bc2f78607141517cea9289ef160e17cc5074317862e17dc56485f5158d035606a819082c718040b18d8702d6365a0b1c16311b518060bc884c8bd718642f58b010c022c0a2f5c5ef0bd62c1230ccac5158217a456145f78bee17ec5834603937e179c4b845ed8c0642d458285ed160511ae02b8088810f015c1608086846311ac27340d98c321a9a065c0d9019508b6118822c855700bc264947683ef165c0fb8d23012a37f20fbc92d1e4247dc0fb804d0f92123c24982ab1fd91f2601e8076855707dc39f85971fea0aac01e8609809a01ca155c92d1e423054609812b1fe218148f88ff883ef24b47908c15182647cc3048dfd0b2e3e0c39f892d1e423054609848f09263fb47f88ff509b218147fc929523e245a48c7837706fe0dc412782ab0726064c69c8ecf149e286c5158a2521661c240fb46098b2e013439f803d00ea3fc442a8fed01f6136423c82b50c1228d22eec5dd0f9124b692b8dfc925715e439a93c2924b1cd441146ab9a721aaa0cac56f0329242e40e8fb7057223de00c923a91e7013483a807500ee101c07b932a845b08b401446ab919e1aac0444723895654622edc47f0e450656292819508fe12aca0085db11160034a1d48f18d6243e246bca85073a2a8a391c2470e45230e01894fc8eab5364456470d8c6a074625581d08bdb17b450446038c061c3450385e314151c362fe85f116010ef61de870c8c07180c2f485f5140907de1b486d703ed11b687e802908da1aae08284e88b871a6c461875511ae170c355870c8b3b08dc2ce81f291df051445848e3aab6206486543c1828a221a1dace0f07823cc480b83b5206a02548fb8d3487830f0470748bd8cde19ac11d85d8876b383c1da9009117a215469a48bd812a405a20fc5190f464f8a1ddc14510cd0ed670790172046)) (q (ReplayFast.packedGroup 6 0x438c43891d727f2336415b94b70e4215b2010c15702c232b4668817f1992335c2958cd5040203e413d8cc30a3a2c6c58c843105520f9ca9380210e5613443a2427b8d1201f42d3864b114e438c662863527f20adc9c1872119a64d4c66540f999aa1a24295807d01f2330c01a85a70c96229c04d8cc7198a438c93393f904820adc2ea93830e4233649d887a3199503e607c82a90a3903e628e832525fe10d4a93872b16362c6401084cf22a246dc0f880f8840333440bf8cc902c232b40ab87310e6a336c100827f054a4bfc1928cc284031cd466d873119aa08042d38cc307ce1472100c611114e22ac871833b0a3a10d41f38cc3006a331431a81eb04f608041c2831107c1184666a86890c8a18d466245d395ee2be43c68a9e8adb11e4665452b8526331228ec09b198d146e33187ba89db06949ae416182f6058477784ed19a2026c0248ed4815f16f405781ca88df1c14381846e89db05ec04a81611ddd13aea9080de89bb12142bb93a889af18d414686448933146439a9200865f1bb4197434f869e0d0413844738aca146493542ab815a0aaa232c73528d6249222cd51d05f50fa614c81f6878b025470a438f8ef22254700809f192d008619280410042039407c9303016a02c48db951d08420e3c1ee4389853e0a1478e41b7880e06da1b2c7f123ca30ca1b1ca3d22f627b202ec05d0ba611ca1a4d04709710c762de82b901850c5625284d90ad6152a097cd9f025e3ac404d8eb6825f0c7418a40f581ea04ba18ec31d1b3d0cfe31a829122c90c7604a8eb6862b0124660430f818a0034032423f858a08fc34f825b22ba023417d801d004a53e217bc08b00aa0bdc730951c861725ac03089268613110c99b83f902a10bfe372935e82330c7473a811881a70d9c3fc80d2822f0d9c417882d0f9e034e42380d3022d041608292c085db1cf4a5e42bd81be038c192818c84ab1364250849908f215ac12a888f0a92194432c85ff24be118a12ac47909b2126442b886f14b5014612a8051009e415a12ac07500ee095485e413d8ada04f212cc0810c6e12b4433414d84b6087209cc1fb009204e209ec48106c904e612c81fb02720d2c1a4833f069a053409e8095168504f60fd8259029a13b409c82bd027a0a94176413d83f604e415e8259029a04f4a6e42ef833e27e213ec5b90f7904f60fd813904b2053415e82eb02de13b417782ff04fa1f9486e85b1027a279c02c8721091a457423982b7137a26dc2dc84a90cf6197a13ec085012a05a459d413d894a112c276816f027201f43f287dd21ba04f492d9383136e0adc3f693f90a3e300a09ec7dd10a213b409e8b23180a4da445085b922c226da09ec7e521ba1f74252844b09da01f40f58635254a4e7c3f68b3f027a04ec02391aa829b319415e8be102722ccc016886d18ae2fec0a68bb302d20a2c04287e50fba437413e8c6f058a496c3908c5d187e228431a883c84fb486c31b82b70e424e0c61f88a118b9053618592e1038605340cf8389187e31745d389f918ae09f422591b918de1f7461c8bfa85d700b401a8b2084b3177c0fd806b0d920d2c12c82c50e421764336425983f609640b78c6f13a220f212cc1fb05d6177c4dd813908ee01f441e825906120c3c18a94e913ce18bc344807d08960254407926b008a159493a8b3e862b1294232430f8a3e0bbc17f4309812a2cea17fc09516310bbe185830f29d9096662b825912de146462e42eb8bbe26ec35f813900d620f41758b33187e31bc24185bd0cee2b1a175c5df0d7e01ac34489ef158e025459585bd169509665998c3f057631ba0c4c1931a0d04e65ba813909da05bc5b683eb00b2457493a872116c2010c5cc89bb2a920adc5ae867b091a0a3426e8514827304e401e8b13003a13b40b7915d24ea0bac5cc4139894a112c276816f00d60c2c18482590092451c0228b5d162611f45bf813916aa070c0a6819f07122e145a889f916d2159428c8b99062a19ec48893e082730124589803102de129422584ed06120c3c03f851f16c20a3431a81eb03121f3443387ed0d5a2d44412887d056e4a949c1838702722e145b48565030e482c29d42eb8cf62e141958b7a84b3451c02282bd171a2d845bf816f04b2146428f8b85078a2d5212cc4ed0c6a020423d8689094a112c0b7880f24d62e642b2925b170907ee063896c80d70bac12c81fb00d630a41498bf080d70bac0fd829f00d50bae1a58349067e0d34aa8883d04b207ec1438b6484b3096441e81fb05d60bb65ae829317b10bae0fd883d051a0a945b04259857a20f412c82ef05d60bb4350851d03f60d2c1a4833f069a0254aa8829116d10bbe41e81fb04fe010c295829318110bb6352825905d60bb44df4259907a07ec13f825916260a4c59142ed907a0bac0b7843d095218bc0fd827f0cea0d2c1a4833f069a0c2c18489a50b420254aa8808105222da41ef83dd16fe1cc40ab81830c86554c45381bf0a3e064c15d84d685d720f40fd8b7505262fea0fdc83d12e201241b183e9136a25c417786a30d6e1b140fd839b0e8e0bfc18583090e420bb417392c683f70fa41b1816f05fe25c417786a303f62f745ed872108620b9c17541fb87d227241b184a903f611dc33a845918621c8428a82b717ea13762dc82e288b30fa44b882ef06c605bc351804908620bac17387211369) (ReplayFast.packedGroup 6 0xb9688f887f0e7a4fb40be82e48d7b00f4249804d231e45a40638785270e069483a807500ee1aec35e80bb03e6019a50dc883278528661c292a493d311e451e49b78b4226da3b4c7690cdd274611b85d885db447c17649c9856e168a2bfc57f02011006200805092e751844f448bf82d6274241ac0491a01196e45f915487e71a444b9401b83d60a3431a807f103a006c41a43e980923f22182c081060a0fca176c3e905da07da315c2c5139d17de39e916a8beb0ae491d4473803e49520aec15d1dc909de03f925c820304042fa8ce5009204046e0809b1e4506d6a6687370cb504062fb8101058a02340c985f504ee27240248cf10d12457402a8025163e11ec315807d094a112c0b78ceb1432337466f82930c6a11cc67681b50362547409793f70a3e228c67194f5195d286608080490bea33ac6788277139211ec31584a50896337c296c6350a5927260248cee86730a9419c452d852601f401a88930672229c45887ed0fce14b4042455fa41a157a32dc86b223e1fd213bc101009217dc080823f0bea2c7c08085f70d3e1294225816f19d211e43a9907522ba0b14022808d19be196c1598265244e41c4676812f1d66149413b465b8bea33c2315c1010bea012464845f7820217d42fb460b8e061bfc31541018c1628640808f2d1e223cbc34482930c6a3c9c23c807d094a112c32d8f2924d6282c239840f0a3e07dc79589c91cdd040650c85f519c2013401e8bc10201286604d860a940f05a4097460b8c1636f46e686910bea324401e8b5b02de0134479808908ee36ec6e280810c6a371c252844b0aee11cc9358dc90a3e281a415c63527f220ac19c4a178ebe163a305c60b1b9a373c6de86910bea32440268a151b96274c6dd4a158926430a305cdbd1b9a373c6dc860b142a372a305c2990c5e1a4423d85bd0672169c12289f70c1528562fa8c91009a00f45ad810182de124c0804a0b81e2466c19f4a0990ea3daa503c1b1025d28169c7812e93f74c14aa343398d120ce24f7c47901e127ae28c85650a79279e24f93f693bb11dc28949d3850e11ec18e47c3916a4f422fac16f00be02544e9877916b617d483a82c522ba023402a87c31b7236ec9a78dcb0ea61a7c159826506b6102c337426584ca53ea3e1c05f0ef202542fa82c5011a41d44e987c3094a11f42258dbb047e372c3448dc70c6a02045ad816f08e6372491381b104ae04bc9fb8dbf055253fa11fc5b3047d274e04a8dcc93a318dc28f8387028a09624e7c70329ad272e3af86c887e707ac146863507e64fe24e4d301025d12c60bf84b0937f1cf4323889d28bd26f60c981b1223a04ba4ddd51d27bd1f0e04a8dc08bef01242fb8cf2860f02cc0208028830306048df4305860a0c1c3e146158466185447243c5878a34ea4dbc4c325f126d682f856320c108f604d80951ef6012467b4237846e08f401449ad8bf223942f949a58066058404247a5889614648c6451b8a361f0213ec0590e420adc13e84748887123c96843e985460fa21ffc3ff06f61e9422146d38a32158c93e44178da6046a16ac2d5082d263e158822286a70d1c1a9843e92e719ec7064271868a0d54138470f86da1c3a230c46120c510960b5842485070a0ca3948bb86c2444a12cc44b04b10ede1db88ba8fb305943ec454f8eea153a47bc03311ed16b62d691dc837715ac0dd41b3836a06ca405c081101525c6093946292df00cca55496d8a32478a1d3c081074d10968718424928300cca4f493580ae4622488c171240500460dc801091ef0a9ca6748b78dfe5072450c44b2861225e1548e1a90ef0dfc86b486da78e14f2417c803103a53c2407c3872a451fe63fc8049076a028c04d8dd08ff333d46e8809f19550cce37883328f9f024c1da47cd853a0a447e042178412085c014411b81de0db427e811b0e1d1e3643b90790ad241ea223c345088d1e0e6e380a312810e766d58d9502ca38ca0e2c1c5073a0ecc4c9477d92e654b44bb44f7946e28d427b8a3e8edb147c0b287d48a23132408884870aee14423a3c1830335068e0c181a302a11c8e2b787228dfb484c2d446fb9f2e4752376c4a722191b9634983b48d97024c80646c98a56239433546c58d8a1b2452c877d14a91b263c1879314d11b165318a670efe294a35fc48d186d1ade88f887f0afa1cd4a6989588cdb12b4899465f82c224d4702450d8e561d2a280c5010a061434524465b9e523c9c2bb8f248cb3363c0b88e048cab3aa41498e868ca33c541498f568c8b013ca084617a03a01246b445e1a03e01246b545d98926123c2ec43fb87fa0fec046441b8bc2106a308c4a927c1105e1f684168837195437d841b0d3515b631a926a8a5f4864047423b8e0608ec1ad452b8cd608ec337451d8c6a02043f287dd21ba23dc3f643838b2a00a2032c0470222019219dc2010cb637e444b8de484f70ea44b942018cb622da07cc091025d00866668021013204ba010cb1b1632335c010809b198e03e433d91d719b103e6668817f1992026c663802102c232b466b84cd1986080466d857d0e6a333c07c8cc4840333440bf8cc90136331c0108161195a08046678cc519a205fc664809b198e00840b08cad19ae1334661807d0aee03e42978b1b1632475c66c84a910c2332c225847927c108062188321024e09941c140f996362c643fa88a7225e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc078861110e2147c2d88ed713921ef250bc08b143e3f1a3bfc9530136394c4a9877f12a61bdc5138a16945f121423d906c944f026c0638e5110aa01347138a231bc229d472a89d31be9288e0458df5143f0adc1ab4a11806632ea37bc9531422287c8188e07012a34b424986bd14b221548198f8d2036400433d82a508f20abc51e46bf891a172437b86be943f254c50f877e8bcb17942d9912d097613941a28351034a4cb4297477f81361dfa50fc953142200f4249809b018e2e245124a1792a6285c05180a119d9285e42a8ad09427203c7954a118ef2254c42a880f0201274652f90510a7d254e4e88953201e38d4a578c6118ba00f42498a2493a32744848900f1c6a52bc847885520c241ec23f831d1fc127464e890929413049454749d1a01e27444a98e35295e31842f449d1a122403c847868b1f5209142d38e35006a238c7f049c78c7e3a2a4c3c9870f2915d64e3809b0ae9271ea598e0c8ef711ac8e747178eea1c5ca1690ed0dad1c5e3ba877b0e2e174a4dec34b239d26c62c686c48f0f1e1c04c8095009233ca3c3c7871b9d254e7a98e35012e403a407c0990146381a3cbc28f101d1e1e04f8a568eff02846514771946a3e32220c04d2716110232fd3970a4a3bba204c7710812287a2bac0a1195111064a98440854300d415095148aa3197c74845018a0215d21dbc551076e1dfc3cb878716151dfe1db8551155a1dfc5544151830605423c0ca9715961e04567476b829216341db47178ee21dac1a086b10e2d1da616487688dbb1b7455249ad807a27424cbc5df135902be25680ae925f06a44de431d850e0c72405c4ad1015162687485889177150c558482b84c224ba36fc47d15811af652c86bc86af0a344154065890201921a5c34b06ad17a675d94a6857b1b7c45d41bb890a06ea01fc03f0579170e2f485c283673aec0d9431d8cfa0c72308c67b0c21202e225880a80cb00bc032435786aa0d5a4c6c8d11d3926260ec807a930f025459048d784ba3ce492948c9803e034451140cd819a063a43ac1011e811e6e0d493808de7007c37994911d311e660268089080e00ec1a2835901ee42ac101879a8f2b2c747104589919243ac10e4575927e4664522438b871616242ba952f1ea51e4e029826700ba42f403c46d795ee1b5c57c438b94120e2c7ad45758aea159c7a845898b1221d42b88f668f1f1e3c3c989c10f2e26623c9c7990f251e3e4d889af0f2a265a3c4c19f029d1dee57d8af90ef62a7a3bbc3a10b2d1c163e08a170f711b5e3bb8afa8c3305e42cb40fd81fa022202dc05d00b5181e25f80288ba7174c3038afd0f2a2a8a303c7910f1e1e2455041c5838a261c4c683a3131117ae30385eb0c32271a013c02725e90ee601f80b31f96469216dc20500e50b660d783b884cf1c1413342d7928628745318a4d0dae046a167c2d705b60b641678a6c85af0b5c50982d3145d0b5e16f82d714210ea61d488d715210ea651383b307522a1a513ca77074629ea4cdd075239d2646580809516490eae1d58596930700fca078221004e07bc06e93ff241105e60bc8e3302fa36520bcc17f02f23a8a1d5d4e7133638ca13dc3ab130609ec4ba43b78aa243c457b8781153d0ebe4c8897d073e265a1d2c3af144e0edc53e83a51515103696b92fd23090ebe20683af144d016e9bd805b08e128268538a0896630ed4813870920312cae1da857d0b06406229ad1450aca14d2592c09b1a5d2c8e2c68af69643026c6924b1f8132040258ecc9b014237fa58dc09f02012c6642a8100836f06dc0444b15894e2c462b288c4961f38dc71887091c792c0e2488b02960f00e489346e58d2e1b92582c4e528161662581c48f2382469c02e90d080c702b4031411f807e0c940c3811f24a12c0670480a119492bfe2c68abe95e72bfc426caf3109a2c9a57fcb79183e024c59b4af38142026c58b484d812a2d9a421c84d1949131626384c51085018e031876c95d73f7c4688fe095d31ce498b86938afa1a4c25c46cb8d9638ca3bcc8950ef20e3c04e80a319392b8e28f816921712b6e56d80a10136323256ec7d91c052b6e65880951b1d2b5e65b80931b292b5673988d11e9d2b46051810095933a8c77790b321092b1e6ac8d570a32158c29e499b82d636aa3c9c79313352b167ee87f11a252b06240848320f92aee08284e8956f49fc7694ab3835645ca558c56f0f192136426824519252abe402911c954f2a9c5578d5c819707c401f89352922088406580cd01a225ca557caa71a4e091467f4aa7848640441238f86909b090c4264aa5996605fc65c4a9b81660b3409c804305520c9454494910b5e4a5a010c02102d2151a54ac16900412a4e11c852e925f124c2d9892e951f0c940c392b2951b44d40ef4a89893a44949c44a85824a4f5253fc73b0b4a190a53ccb7d16f6529c64f4a759712529a537c47b08f2390a535cca7172a529a534cb63294d299e0c380e094bf147ca284a5b83060e440a84a59892652524e9c68913a5007e00f92c88447088c13883ac872f057c28f839694af01246544a418092342251fc0491a1528ee0248d648817102c1dc4a398b1610a2341c67b0d06397251bc2cd0272397c5d091d6946b01246824a2d8d3e0b144e791d6945311f423c8d289393067c4e44a25809a101c0284a238de2134a50fc1a70b45) (ReplayFast.packedGroup 6 0xf4463440d3873613644b08ae504fe017c0dc8117017a133c0c38a8f064a132c4648a8311ae0d8418d8423105a034c54e411794da254c18e85e914ad01a613f8477007a045c095812300d20494038914704321be4077895309b22b944fe808b080e179c11d8ae6822f09fc08b905f20ba26d410c85190232514c2cb4119988638842588885225e16ec2f49066822f017c0dc80ef09b217bc4b08ad30dce140c5418ae10b1a1ed43d48117153a0ecc57740efa0fa31547ee831d042503a622b85b5042216840748a3503ea017c0dc8a4d148e27840778943024a0af410c40ef86d613cc077811d02321ffc50e88dd0dce1fec53140e98b4209fc07481250432112c25586f914da49148c7865e843338843bf905e81d3086413f85a100be06e41bd90e90e3610ec074839b022e17cc15ec4d905ad045e4b08ad315062a7415e80c1022d0b5e255844b082d03a62cb80e9072a1bfc22582d709b225845698a83153a140c1d98ae10f522bba1bdc27f06f6178c2f9ce2120be41744688a671d39178e22584ab0bde105e83c87c91fb90dee2cb80e906f60e56710905f20ba26d428c945b229212c21bdc44b0bde315416bce3120f201f428c942f042717a4840421180be01c4310821104260b5c14f8e210bde38c2198cd3922d1013e03d80750dee2634198804f06f60abc52685f920c6136483e437b80e2263402f83950c4e0dec05e82af14ba250c526841714c50dee4c6866106f638dc6ed8e310b4e136457243d195da178c5734395931a0abc52e8a471286293453e84f30b4e41f21bdc953055e297452685a714f9013e01e84e901f60d141aa804f07a10cc603d821700ea1bdc22b84d309c60cc409280710c290cc637b84d309c60cc447885f30dce1b8c38d837b0682185447080e1030e165c15a90fb0729185633086f9131a18544a945f389a6138c4c686f70be6185615785f993c229341228a7c8663263402f8621066202f41578a471286298c52686d5023517ce831907d0bdf13644b08aed0a0e2b4a198c621131a017c198893089a71ad4392407b842e01d437b8a1f0bde01ec97c934d09a604949988a350bf227ca269c5230dce284a03dc6f700ea085c50f85ef007a16d403d812513e2185426984bd11be17cc71b48df853e134c4a984bd0be717cc11b89968c2b049407d85b5007a185471086f99c6222ec26c8ad28c2b27c4092829f12a6237c2f945ef807a4a4453b80fb024a118497c86f9221e0c5c71b907d210e3a9c14f88d088c34a441088615146a28f45308a63149a17bc2304a138bf2284a1cac3950749284e8318a1320f92a1e71084d91c6129de01e8be8943f01d401e888893e738dc4a9d07d210e23447534931855e0b5e5238943143a030416b48bb9c6636542648e30911301347d8808a82a306841c681508dbf22246ae86df20c51f2628c92448a13169c96240bf817e2a0210bc77910aa1de403a86f7042e163c9a688bb12a61f2471b8e210a1238c23e4d34d1176254c2c787c90d162b8404b887509b23d3a45dd0870d1629da10bc58f007a01d437b8931042e254c45d89f31c6e3884718868b09b22b6457080fb09c613a44b286b5068a141c38d8af693e7013414f80971eaa21d47a7868b09b2294c57080fb21fa083c4f948bb8dee085c4a9858f131a287c45d8e36943f263437b821712a6163c04b8f5511771a2c4e44217809a163c84390791c663d443458a1f053e22ec52980fb09d243f427592fd042e0ad2498c58f1262254c543829f151529b65368fdc9517025c56a4a879c6e3654718868b09922b62498c58f210e41e47a88ea30d16287c45d810f01f6259246fc8e50c2a24c23bdc92d29691dde1ee87768d7f14642b1873d0a711796155922f21e911be246846f0b6644b435f85e525a101d603a848d11bd13860b48e82810743fc06e407580ea1bdc5438a8b0b6613845798a971a8e35642558c9d053e01f46ab804311a22a4456b887d0ef600040418c330986344c896863508ee1e92545ca8700ea1bdc5458a9781263884718844b09561fc442986cb0a323edc6f74a8b95e613844c68c9d1a8e33fc01a8a8b008235643bdc07d1aae14642b18a910fba21f404284b102ae05a42cb8ccd0166067c9b389710ef52a4642893530c6a2b12545cd57193a263456b88d11ab12a1e03a877894fb3e6c26c8fa494ef163c50f907880eb124ca4a8a7700ea19f471d8b7916ea00f453dc49311e529de4c680750dee29dc35e8a7a94570abc5154a7b8cfa420453d812514ad29ee01e849317d129de03a803d092629ec0638a7694f719f48264a77925a23ca03ac493292a01d2536caeb1d0d295e84588d11d551986330905e9427136455e89610a1e2bb203aca13007a124c37b8855009a01d407d8493270e1af442a898d14ae29dc536866094ef417c536c4d9055e293252bd0791c6241748408ea10a3201f43d18a158fba46e2509c03d0926284c2d9826125f218b450a9375219a4b341c080db01e928d614f82871bdd287e7a8905f1176557a509ca131ea21e2c7194a178f46144a509c98d0dee163c4a989c9855e294a4c6c299053e376a4a9c8bb0ac63d3a330ce210cc21dfe4c6905c8def254c3bf86f7139234b404a8e06939340c47038a1300fa40bc3448c2510aa0134a069001203628bc2258a171f1a17a481985bd204a)) (q (ReplayFast.packedGroup 6 0x380450681f7201a05fc39e8519202207b415ecd27005a02143f188830a7a158c80541ed82fe146442a8ffb2016158c23f84b110fa221c42887e703da3aca138c677238501d639e817f00e909369208fc0848716e428a4237895648fc3f8421988ee4a2a10bc54b09aa09f2109d0fd28d101ee0928ea0809f084c01e821700f620f437b804f094e0864119849301362e547158e4d1bca23cc22585191cb60e9c6fc4233a316026c7268e570d2e11ec28c84a71c8a03c4434886323220c5210cca5915a2017c41e809b1c56395c5358e5b0c0a391210bc8550427013c03d809b0142329a108c6af12b907fe2b5856520d5039e31a852880f7013c0738ad110aa01ea073c07b009e1bdc073809b10aa046c01e8691055e0cec71f8e2509b229342718d3915761b1c92185a282371464063803d0d22129c157833b121e243408d81ff09261af451e84791bb237b41d38e2c83ff1a4408b85ff0a5221ac4348635102621446f68dd31bee3acc12285a7001e00040ff411b8a321a442538b7d1bba37c431a83a70a52391c23b88f281cf1bdc027807b10aa026c0638a590236026c42a8a5901ce045c34885ff10d22144435881d001614947128eb3001e083472786050bea37da106c5e9231e2d5a0bcc4791e69046e073811702331464005411794de1214714400b8d2217fc434885110d6129c08b811908963acc7db800b1bf504666f6890b1c59045e2f48a6916e203a62258fb681cf017c7118a791c86391c4e98df080f71de402786910dee03a404d80a1193e045c2b580a10136129c4678721033e0adc647852500f6123446c8515264615d42dc88910b621eca03dc09b0142324c14c869104da01ec07340e9809e1a4437b80e90136028464f846f022f1e5422584790bfe21ac08b85191941045e253944c81df15ac2b28d6481d3013c34886f701d2125404d80a10f2a327c4ad84d90d562af2074c04f0d221bdc253809b014226444678c9f0e4212140cf85ff056e323c4358525103a32541438fb7003248e203dc243108501d6945904513d5013e0278e39290e013c03a909d0dee422471c8fad052e525c03d849320fe23449c38ea880f738e403d949720ca3eb414b909720fe13644688ea901d2049471c8fad052e20f463680ef0d020b7c84d91f1087628aa077ce39149a0ad421a818729d654444d54075809e38e403a948681cb0a147f24075809e01d471c80931abe296471c80931abe31b484b868101c901d60278075211103962f4909a80eb013c71c86f701ca16cc03a84930ee603bc13092f920ca41fc9a684d90ac62b844c489aa81cb146403a807b01c903be0bf817b02d21f1c7548a851de90396832909718da17a483f909b13b2214c42e8fe480f7215403ad4971c71013e03a804f022e01ea05ac49b13cd01ee077804f042e1bdc08c80b50b2e01ec64e8d5902fe1cf45638885225e0cfc689407b8dee01d410b804f01de046405a807b0126165c719851916f22dd4124829d1c62122c2b180e505622784529834f04e24bec1dc83ab12fd03967188e330e7a05e46ca88bb0a7a044401782e511021f5c3f9830e816b046c36585190236010c9dc805907d60834192818701064b4423a85b9012638f46f7843501ca38ec95e86010e4219a416488311dd202d405880e122a208ec22b88c906fe1ee2106c0931c6236544678193033e36ac08ecaaf0555046e1cd804303ea06e46b18c9d166e2ccc6ac8435053e146402c8d5711a232dc19281871a26020c23a85b901ca35842e78a89199a05a44c5899901160d7c3348301138a20b442383f081cb12bc48587c2810743f404180e482331bdc03a804f01de04642cb829d092a1b7ca3a411980f6010c1cd84950dbe046412489ed04e24a442748abd02360a7c543411b959627b40fa8a3d06c60834561831715021694119934b114a20b44aa88d509fa1c3a08ccd471aae046426c8325157a4d3487e80fb01c5046664e8d471ab232dc03e829f23721f74a61935281df013c03a80ef022f1a2c03d40ef80ea013c553826d131a039e15789e080f735740498e36809f085c03a86f7009e1a2c44f8c690bd2227c0738053091e017403d847081cf1a2c83e80e71c6e00d414c9063210e1a2c2b180ef231e3bca077c07d02d202143ee87e326a6220c31c93c281d313a41a2832c809f01d402780d3091e014c01e8a3501d24be423890fd21fe1664948820f147a297453189430bf6143c83e40e9891e014c238805321fa081c8d340d3891e014c01e8471229e43f411b807b80f612ec26992f880f742bc5824069a0f23bb44f38fdc809f1bdc03a821700f6013c19880e900be01a407780d320c6388482f905d053e23445268a5d0432169409289430236298c37390f30439034e261844b0956034c26c891f15ca293431e8641053e1b4c71940ef81de388482e829f149a291c10c84f3024a250a077c0d309b228d452640d388ee03ba034c6f700ea085c03d804f066203a413f806901a641a482f905d136a086428c84cf022e04642cb4117824a310c61f8435151e2324126825d1519034e37b8075042e01ec027833101d201a413f847701de1364572811d01a60494038933113fa2bb408b85fd1c6d034e03a86f7042e01ec027833108ee03a403482b101de1364572811d01a638dc6f7831d0bd238ea08ec7030dfe) (ReplayFast.packedGroup 6 0x8ee26c847904aa112c28c85291f72214c44584630ca61522052c04f014a404c705947d014a013c70590130dee40a40ee809510aa34c20eed01f20261594705807d1856401422584d92906463c76d816903ba40f412a860525d640dc43e84930eda4e1c74941dd8bd20cec15791691a72292c0e9897a837b121c244901c8377248c93541798ad6224a054c7f30555029602786f7015202940bc87791b7a15cc09c8855255606f42c781ba837b00f45b3868907e629ec70441bb95c203ec69c8965037a275a0bcc0a50ef20294054804f027200f458f848f0ef5029605486f7094e07740278139014a05e40dd8c971c0615ac2438059057a381425c851910d2218c4678721080e4c8c0c981a5033e152c6d284d50fb211d456d823b030e0c8409382a388a203820ddc07d02f2029405486f7094e07740278139012a233c69580ef1a52064c0cf8519198e05a40dd8adb03af1bec87a41bb8546233c0c380410376075a151c67b0d1215d446c899083af061c42689af12020d240eb8611098603842ba83210f7d06ee4678477096a4b444d790fd0da2441a0bcc0a501521bdc25381dd009e04e40bc8b67192e37fc70192ab0ad61fc4195885707e621e444787bf1c0a14449b98adb0326061c020897082f3029437b80a903ba013c03e83b5086a129c09c884d012a261c69580ef1a52112c51485190c2215d483a92950f7e05e44ab8adb21ea1324468887d069218ec9a941798a32061c0208ee912e20c84a7580dd0326331c055831510e648f2052c8550dee013c1da81dd015205e470280a90dee013c1da81dd02f2017c21a81b9073604e470192ab014a1fac42583350376363c26482a30d120fcc35e8e0885472a749a68a9883774aac5b381df275634e42769343153905e642a803d02720c040dd8fff1d1e4064131902709261af45f4902b01f619ec0bc42638ad611e42538689097221ac8c787df0a6626920ddc03d0a3215940dd84930d7a29645f480fb04c60a8c7c28e89054a2342151c5650a3201f422584d908f22ae430881d91d2a05ec4cf426380fa3ff47468f89204205ec152862f0cf6285a0ddc5650a32013403e805f04c60a8c9c581bb08ee4a2c435887f065a47c418d82df1d12228474a432d9746308416fc17b0fa906ee15185650a32017c5f4810901f606ec18d81792006401c16f891b0c210c6e7fe86172042112c16f8610837717a437a8b0d1746305c6138c2103762fca131c565094e222423b8263009a223404588d1056e3a4473f83571d090c0621a813903be4eac9c381a5034e124c1808c231ffe406481394050c0a0bb48154301a70e11dc21a81df034e06940cf93ab03260c041518a09280a4a2c0558baf10d6200c91e43018a324e1c23b843503be067c092818703ce15840c984a704c60bb443d928b10d2218c18a8ed1200e05a431781be85db10d40ef819f275601340c39075055e09ac045832125fe0f743a0933e84c7017c30b8f8911263f0a054c1dd009e1bdc054877910aa3fec01e8f251c0240340ba856905da11dc24990112016163c0ca84d91da6098c745810f21ea20fc3e242ed807a04e43bd4263830a02cc4d480fb269a037a054c04f03ba1bdc054900d1c02402c693802d00fa0c041768ffb119e11bc46c8193033e3e1c80a8ed3054a12bc317816904c50c0628c8d271c0201f41768ffb119e064c0cf8ed302d20c04745831785560c3e40291d48603233c0cf8ed3032601642038e011a4e00b460f8139030e0c044188fc1015608bc88b921c860338047c38aa704da0a94157896a85db14642259441046d06860c381e68153013c70081dd0dee403480580a9091e014c8c08e8b29622342054d00b007a0ed421a8c1f02723fec25584d901524044249805103423a2c468827f054a20ac7c341a18ac61464092818703be19740c981a101be152c76984c3111605a443f8c328153402c7fd84d900be0ed421a81b9183e0e6c05487eb10960cd41768e8b02f6234426484ff054a40542f48f8685db04940c381df29d634e476981691329077602783b503ba1bda15ec68907e6236470442a38d1221ec61385e8849b00cca6441dd83ba093415187791b7a07dc70292ed10fa146425388551bfe112c9208de885471de404c8b18849b07dc8068f250a324bb43bc887d10aa3fec22584ab0499077615e84a70602077470285190aca0a8c64b830f0f2a123499188d908de222c2ba82ed1ba90c3e7028519094e112c70187f128ae214a151c1f70926380c1518a590d7a215415a83f313d237fa151c27f054620ac6ea41dd86020af40fb8a0d03ba025469585190e7a15940bf84b1110a21f4443912f10a21f9c69494bd010a34cc00088d91a4a28a475941dd941a0c0415e81f70272124c01e8a59270e2fa415a89fb096607740ec81d7116e0e8420085a286030af40fb80751c0a382434482e5192e1224945886b223e0cfc6f442e59c121a2470284a703ee215470182df141637a203ac4a703ee025416b8d2b132214642b28689096201d443e847708f6218c991898685af129c42a82d70d120b7c03a8fff0896463c76a94e11f890b7e242847b1ff90b5e2539027200614642b2844b096221f492083e8857b07dc8068e010a321cf40bf8a0d05ae0af40bf85190926402c2b188d109623a2c44381250fce4dd456f8f8685af))) (q (q (ReplayFast.packedGroup 6 0x46630090fd1f9503060268039024a189203dc2451371014642a807b00a202fe81491f703ba40c2028c855072a014434c807b0eea47dc04d8e451c56394c23c823309260682028c07b072a014434a90970d7a1a12028c07b211200f41ca877500a241fc0918579212e1c240ef811880a301ec71c908918da20f401e83950eea3eb414b80bf0182124c0288341084606ac29087190dc64be20d5c07b107a00f41ca877523ee1e14204876a81830e5403d908920fe15e43ba9097048a1c2408c880123b643ac9aa924913ca24cc4fa80c11d5104661ca877503c102fe3ba87c70e720fca03dc07b007a0e543ba80bf024604643468b2b03be06ac39a8b3103c3078457b41ab872a1dd403d81190d1a02fc0d58749040e014c24791a723020802103c3950eea00f403d812303be02fc08c8b2b0d1a081c7fe900323ee1c245914207872a02fc3ba807b02460464346803d03be2cac25291f70b1a2bdc4908b31040e1c24613902f0bd20c02103d1f700be308480d85e90a320c6a0d5c3950eea2cac0f08af882330e543ba807b024602fc01e8e01201a402c80887350d0e1c2408c81df161227043a483db1f820a4c531411982d205ec0bf8ed31d162a142cb40bf80f600f41ca87750356048c08c873103be0e543ba81230d1e02fc8fb858d0e2e1b5c38085e8823321541ca877500f6048c0d591f70136289c08c8117822e29bc7114119818e1a3c376886b223e509c6f981191be10806247805314424be42da820708e21d1487e84bf0e56068a091c493024506ae1ca868f00f606ac39a8c59040211dc247849320be421c7ef831d0bd2422a100d0790eea048c99790870e122b2c23f885520bd06ae0d583950d1e1dd4100829909264d1451a804d23ee05242c68a5307aa0f6c3b584170816102214cc39500f60804347803d0eea048c51a8855009a47dc5f4938700ee05242c680fb14a61184107845d097a4b7a100c68f0eea47dc0a4858d15f1077e40091db21d643a495c41ab872a1a3c03d87750e92165c39b841308822aaa091c2610b664db431691db05fe148a08dc9bf113a128498b84b8817f47dc2a7407b90aa0e5405f868d00f61dd459581231c0637547028dff07fa21ac43f911f04021cd4346803d0236192c3238e090b421284249879d08b9048e05f807b072a1dd4595868d02463e2c7c48f8507fa21ac43f892b231e3b12091c395017e1a3403d877516560a948fb858d1391046e252847b080102fe03d8395017e046c33c868707d2405208dc39500f63e1c70080bf201a123c02982a51606460480a8e8b0c5e250205fc07b072a02fc33c8687202a1af480840bf80f63e1c7008ffb201a402c1ca8735006a0a9401e8775085a02fc08d84932022169c32588ad1162220c3f3892b23723b4c745812507a1046e60f81fb072a014408d40bf872a403480585790e6a1dd41a88423017e0d840d58e8303be12844e340bfa0163fec05f900e8237402c3ba9011265e184a03dc12300f60a646ef885523ee046c6f0429990aa0a64091807b072a1a3c3ba82cf09260f8c71f8e4b23ee160c384858d090a27fc57b43e380f6048c8fb811b144d0b3e091807b072a1a3c3ba82cf1c4a38fc23c91f703410b3e03d8123072a1a3c2be82cf07c621ac1fe91f70236389a1fec4a512c50f8e88f843b0d6d0b3e8fb811b1c81048e04d807b872a01ec09184930d1e38cc7d39087006a09142d388e31fbd06860a48afe824701ec1ca868f0eea41e453b812310aa47dc82f9085029202fe2c684e92abd01ee4c683950d1e01ec05f847707f902fe03d80bd072a1cd44c6868f0eea068445d80bf159a288455a40bf872a1cd403d80bf021226340d080bd117638c42bc8ddb006e0f8c5bc8b75024604ac347842d059e469c0a8881e859f38c45bc8b75007a3884167847f00a238da1f1c0bd073a36ac2a080ad24610b3e2118183055e0f8c16740bf80f60e54347898d085a1cd423180bf07fb124c24d83f1237213243f28fa520fa44bc2d3905a817f255451e80bf1599068634783f12372130c3f292f9225e168482d407b872a1a3c3ba846f0342049403d8e810af20ff424980711d4e1c2424243fd872a1a3c3ba8abf03c347dc2c641a188de0e54347898d085a06847508e8114ee124c75382450e1212420d0c735131a1a3c01e8775030e0f442398493093611942bc91f7030e1dd42c68af903c2294c0d083fd082d11967d28eed20fa05a42d391f708ca41ea24dc98d0d1e1dd46ed8e37161e0914248c5a70c1e27dc82d4485848a14248748a0e88e700f43ba8a3d159a0f541ec80dd01c211cc26887450e5221dc3c0446f872a1a3c3ba8463024a01ec2bc885523ee03ec74e858d2abe3a92231c47714ed10ee4db905a817f0f6c1ec80bf134110b63ba85970e6e0fce15a83f28803169c20044178eea1eac1ea928d076d10063468735288a1a4a1f9c74914c90fc60bd8735237225043f184a129b10fa6248901087a3061c93f80b3093a05242c691f90e8a2be21dcd241114e509a1cad1f701490d262bb84c90a3e05941a4437b885a108c1ad436b88e24c44303436384c2148a1b0c17b02d22adc745434f8e7a112c28f82770fda214c43e89d08663060c0f141a1824a0682196c51f0f450c5628f85191dcd0c0680e9039204e400c11dc56b04750af601a82970109) (ReplayFast.packedGroup 6 0x37e4040863703a2394c0d49383249611ac161835b086e09146da851f01ce22fc9358de504fe2334341424583520224011924b03864e8490986c30f3508ce037844b1c8a08cc729851904aa08dc0408df884672e5421881a901124e0c235802305864d9498d82199b6a1f646cd4211812a38aa103c63724de410a0f6ce231bda38440eac487141503a607481d5012a027c6e741d5858a03a43908b1a81d304e4074809503aa081c96e88611caa129c46792e11bf636dc0f680d31b3a387c0938321030e545c07086d1041b11449684207840e2e747168e55094a11f40d4938324ea021c1618e47004637ec4de8437041a387c0698a0b1b6e19d4344868d0386396451b858b10bd08365ce9365263636dc3ec8d9c840f38b428c8dfb0896020431a82371c8d07b63ec8e4683ab025472d41a1894e15949b940e982724c544fc925b033e02540d081d503da12240748e27171237d46d884a524b2034c154873e81d307b434489f9033e4c5425385650a324a2c435887f223e02fc154820714be37ac0748e10840f368c19f8da683db28b44fc819f262a38a46d98df717221294069889724b1075604a81a113f2067c92d931503aa07b41038de1269e37d2103c07f0d12081c3448489251621a431a934f26a63762103cded03ff0cac6f841ed9b424d3c6d141d58272025451689f9033e064c92d93151c5236cc728851f0aca12dc72141a193f2067c0c9925b262a38ac6da8e530a3e159425b8e44829b16b42d9825b091a182c9b682a9099a053438f813508e21bc4519417984e6390c5058e1a81cb03942fb4125a7ce48bc90241178aca233c0c9911d118a201c26a886f04324b42073c51f0c6e0204181828921ba127c41940e5870e0f02069c29113cd02fe92c82c51f31029e0e5925f275101a633d91c280c71d4441b405b854a50545f54051865a1f72005c00b00a2124c01e806b009a01a2005d1f710aa018c02d80a700a219d408b800b1c0a363c701940d0692463c6d2400b80b6029c08b80510d4e01ac05f85e9041a002c28f8b80817f016c0538117017e389c7148e2b1bb237b425381ff112502fe8b48193009a016c0538117094a034c11980bf1c9638fc6ef81791be5034e7288e531446378205fc0a7094a112c02d811700a219d411985650a324a2c43588691f6e218ca5f8df080c7014435386a900c6039402886a70d520bb4031405b80a21a9c42a805100b6034c053867501ce47dc8c785e9281a308c6138ba3175e305c05f8c2082470a4c46840e780a2018c354805b01cb28240118a85064a061c09284350bd2022c09186b9268102fe23d834880b7029c02886a900c600f433a805b01a6039402691f7231e02fca06808b22d2222415b819308ee039c8018f8506ae3efa073c88d23ee01f402f844b01ce06848128e8f04c640620d0c1a10c6a0d5c294877083433b2474283491f85039e7e48ed9205e154495040e580c6014417686a880b7014c133805a81a7026c053c0e5014e2154710405ba29e173c331848f00a611c421a803d00d6034c2c584df0aba4544559805b0a360dfc3c940e580a21a9c053885523ee41846218ffb00a21aa4031918f0bd203948b48ee305da064c8598e9c814f039c03180a716f238dc70080510d5238e402685e91bde28d404582ed1bb618d415b8d95006f09142d3803720864d5caad40a780a2029c35391f7201e307c02886a900c6463c2f490131efa45a476982ed032642cc74540a780a2029c35340e78d4e0142067d24101831f7411740a780a21aa403191f7231e03948b48193014e42146308ef1272e17a445182ed1d49029e8b48193009a022c15b80e5231e47dc22584ab0cbe029c2f48bff18da316499e8bb4814f47dc8c7865f22d2064c026808b056e039402886a900c619d41768a6d159252a4053907f11a23aa2053c51d248a46e42d38e80801717a48fb805f172a29e40058a7480c7013401e805100d6018c2498069818201dc30f845d04222892031c0510d4e47dc42a806303ee02fc03480cf05ae029c517902e819f47dc42a8063017e07dc03482e51c0d029e028867523ee215403180bf03ee01a48c7829b05ae406c8128efd040d01a68fb900d2022380480787cd03d9018e02886a9056247dc42a91691a72064c026808b0cce4a548c783930c9a1dd401e86750372017c16e81a100d2058c0c7897b014e026c031873f1c22136470a4063a31e063c026808b056e4a541c9916920ea01ac02f80cf0bd2083453c8a691702018c5a940cf8562039c067807281cf4c7c0ea83a0814f058c053859680d3014442a918f23ee19d49c3806908ee165c3e3873f0136384470b8da71bd6112c03f80e6814f0ac40d0818f12ea261447d872707ea1d5c47587e9014e29b45648387272e3bd439e83b880d3215416e91f722d234e4026808b056e4a548c7839320ea0144354803d00d6017c09293ab05620684034809b019e17a41068a6b14d2279c5c040cf8562033c6ee8e431be20d5c7224069a3ee21548b48d39252a463c1c9907500a21aa4026803d00d2033c2f48bff18da31644f38bb4819f09ac8fd837f06e20e941d091710f5a07cc27c80cf005101a6034907e852f13241f842078e7a15dc08d42018076501403941e18fbe149a072ca3501c9077601481ab8d8e07ca0d0c899053614da091c7ad2641)) (q (ReplayFast.packedGroup 6 0x4c425481992222075428f80990e42233c6788cdf056e064c3178293037e48dc3ee824a83ab04bc0088cd68333329c0088c90829b335c28f821881e704e4025805903324e3c09c81310f0e04c4079814d002232446768caf19be048c67440f380b203cc0444199826206643c341c599460264676419980b24e3c09881990cf600446718c9119da01f40bf91c3001225b20ccc131029b100c6534131a5ba21849708721119e0d140c9813102c607fc26a814d197e35fc58a8cd8829b4b7497088cf0326218409881630e420d140ff84d50952066425f82b700b213940a686c710e216c43de81d50485053696e92e1119e064c430813102c61c841a281ff09aa12a40cc867b056e0d0c06684e509721b1c23b85150b72175c3de814d1172223c0d08ca31a324c7468241999afa335c5888cbc82c701649d9886125ba0712098d2e125ba04c46bf8d1f19b2351425380d31b0504c697088cf03264b749d884a90262058c10c862f0cf603340cc8c99199232cca8288a283331cf429e888510fa44bc0df833f198904c625488cf03261c8415b8343068a4b8496e93b100b2049c10c862f019a04c413e8199116a5414010823310fe12c2119ccc9248e343a10ccca71a3a1f1c66b807d0042084631b828f070e127c1dd420d99b2034c68f41f9994e1a2465241b79ad60f1466789e71a2905e6435911f10d2508c66b92771a39051e39f8d7d19a6279c68c40fb889e113411940e9806a0a940fc8338819b159489f404b81d2012c09c80cd0096016409c817901f6051c04a809f271e37146c487d9025d051e07d804b260204e40bc8059277212a439088cf249a0adc0c9842b0642025404f8dc51b7604bc2438577010218dc28f8dcd0cf618440788019002e21ac4348803103a06fc0a390e502ae0e1413f83dc81f704e40258179036e03ec09680110cf618bc2c78535012a37146c48dc91b76121c088808111f214a207dc64d01f506de09c804b02f2025404f8dcc81f7016420388cf008250a401480f3036e040c07d40f3830a06b4079417980b212a432692dd10c24b849d98721119e0d1415b8193038a07fc26a90fd09ca1b1c04a81790cf6075428a85b90f7a22e42d8888f10e2068416e8e4083ff01649688475091a4a6c22486c70176115401441d586861154229802929be07ca0e2c343068a01649dc80e7830e0c8477481ed041a0382066c095013e12a4066867b01ce36fc6dd81d51b89039e33d88cf03261c841608059080e4ee425492dd10c24b840d284370726066426a84e50d6a1b0c3a581ed02c6063c073873d038a270c4ce89930c9e0dcc173839f061507b67748130833319ec254827d25a216c423b887101e24a2c72040cd9b9a1c8416092dd10c24b8421b80cd02f3086472240e78e7e36445888da6819b01642038393119e069439093b9095219340208ee902624b4423a848d01ce112494d92fb005203343e38e4522e215dc1d44131808243f427280290d8e133c0f9832325ad039e22887c712e6039a079c059233a0c1c07980fba5a211d4246844881cf37e46f280e71b6903ce020943c8097012c09c82110cf618bc04a84a90022040407980fb08fa011c0989383056e19b42de81791bed04c6139847d089619ec31780810a52394439f81cb22360cfa07dc67b095207b2079c13904220044080804b0cf618bc04a80f301f60a6413940fb808e11f421881a901124e0c2358023056e0b0c9b2866d0b7a0b3a079c1390422004408084310736012c33d862f012a12a43268e2916d62dbc24484951c4615dc26e82d710d6389c88f851914fe03cc7db8dec81e7113c226891b1232244c35287ad0eea247419a87332369012e133804708fa01bc2258139042219ec31780950952012c07980fb1bea4e0c1618df1048a03c46d1827710d503ee33d81fe81e701bc225867b0c5e12a4040852901e64e0c15b82c3035202243368245003a00942dc82e505da16cc12d871f04420b9c314927b06ea26f2079c73f14163902025c267009601bc09c82110cf618bc04a84a908620bfc07980fb03524e0c23582c316c6368c6f8931b0fb2363207dc13100fe36c41958dac81e710c41cd8139026e067c0c194eb0336078c07d81310b1a1dd4351891f122a241419a83ef01e62114406819885ff11f4037844b0cf618bc2548081026206a4044938300460adc9b282e505da16cc12d82a90e3d0bb66ee945d1b410b9614681eb27f21ab486e851f10e203c46d64131889611f429484311c8245045c483fd24d621a428f88511b624da40cf818329d643bc52d85b903c61e240ce813106fa0e042c680b90d4616ac314426782720254133821085bb121c07842678cf612a40f684a90cf604e4711848701e221ac88f887f10d2004408082d71c4e099c6f642d788622dc40d48089270611ac01182c326ca4c6c6d487d91b25099e61c82671bb213341898d931c5e132424c4267889a113c080843107362dbc5b5867b051a135ca6d94bd0db238bc39986a304671f4c48b8845066908461088233012a099a14cc637010211f422582990cfe029c2949140859f2e447218db326361f646cc42999ca20744721427388fa37dc6fa8565014d099e23e8e57014e15dc7224233812a08cc108425580fe0742119c23304a9098e774842884ab39142bb8b950f8e11f4037844b0952) (ReplayFast.packedGroup 6 0x2b6a08bc0951c16381c004832b1c0503ee7059295033e02240118de9010218d40798e07001214a2079d365048903b60078005130e02542ba80ed1b4a380c28f807f08fa112c04a85770c22382a076c98708fa12942ba80950ef2380c2bb8e0b0cf60cac0788e0710d6066c93f887f02ae060c56d81f709920482072c15f0a3e0a44072400f800a003a074c4a7022d012e8db8326801f1de402c9275001e4b84025400f8e42003c16382c911b206f402c93b90272233c3df81a5033e07b495e8475253a02943ba857d0b1a02544c88e0b1c0e36946f486e5094e146403f86350375033619082a2817f061c020848d0a2a173496893b901060c84a21400f801e1de2006d2dd0019003e970805924ea003c025c09515b6380c3ec8da4801f04e400740218082084a007c041001b01649dc8721119e101c0d2936128f60d0c23a90fd0471002633a868d0149001602580f30272002422584a5001a0b148ae808d0046007402a8193000a04042bf8099194e003c64a80810c6a0084647851f02be06fc251887d100e4f9c1cb911d09861fe464686a108660be417d912b09d5008604c8ca7192a18d40408b17058a023483a81b120e207149a9886900421a7c1324021813207e4652847b1399003e0808099058a023464c800f038a06c40e9400f994e1464976887d24823252002c2c5011a496c516819f001e00840028cd3168235f46bd8d1902d218d40748d0505524962002ca2d058a02340cf925b2762064c8ae8045000a0aa405f400580fa1294225814d02d2033407692410c6a1f74251822f100e0012076c4a51b02342423d803503d60a2c042926303c1033668e823d1a3600d4152868908f607840424021991e328c03f856503fd003e51682c5011a067c92d9075094a074c00780cd058a02340cf802100fa28b492d93b1094a112c07680fb0432092a07dc2c5011a067c92d93b1252a28b48ae8055169203eca8e85d481db343c68e8d1b0e7a5414344847b0235003e25281d3001e00849d895130566051c13785650d4203b407d80d3049618d40748cfa81f712943e38d8104a23612076cd0f047a0a84690400f804233146648cd319ae335414786350aca1a2423d89be801b0024006806f0f0d003600484a5089604e40768431001a003c07d8b4d19b2147c6c181b71afe4e0c0d4846b0586347c98d9241052605e465f41b799b205a428f807d0862129422581b7147e347c920863505261f7443e8867028a26944f58385197e1cc40e041b782d2147c252844b006a0a9404287dd2482347a07dc13901f64e0c93a924b0586007401281b705524efc4dd89bc836f49d400e938305860adc0d4846b086212940db851f277e330c6678cd726360a9423c867b081e32b20dbc07d094a112c0db816903aa33dc6808a41052615dc16741d5894a112c02d8bd11a3906de6618bd1198903ee22593b101f6334c6be867b282a016c45387dd1a0a346414987f5134a1cc41f38cba82f31f744d2405b806a05a402d414d894a112c6618cc519aa335c23d852c81f7129403e823b0aca112c6b58ccf282a18440b487dd10fa256c4928d6f062620d401a82a50109003e2258ca9191e329c33d941510d2327c2bb83fc801b1294225819f0306066c07d807d029a35fc68f85191ada360c23c82930c6a1e940078001001a206a0a6c07d033e10c40c181e30ac2066c04394eb094a112c09c817902f6075411d81b7029907565a08cbb01664d9c774417980fa060c0cd84a502f2075468c8b411afa2a6c149867b1ace107465d41d5833e10c40c181e30ac2066c252844b047606de68a8c3910d207542c683131ad105e60c1819b033e053468c8d7d0ee20a4c01a92c3040d053603e819f094a146411d8d1504b220947d98207106903ee0c1819b094a32a464a8ca3010203ea076c009094a112c07681d900fa05e46a28cc90a3e34ec2bb84790c2205320bcc1d9094a08340a695050cf605e44f781b6841b08346c1425188f62ba20ecc4a503a732646478c9501a6329a076c0090896074c03e80ed03b2541446586dd04e635141288cb3253e28520ecc0ed00fa12940ec42738e7a09cc6bf8cbf0a32159431f427380fa25b4508806883b3360c6be823b0bc1074e65484a5192a02040768ca301f708ec64f40eda7060b0c12240098272326c0048b1f1aa22cbc8ae89f924b628b43df80230326067c7b983151a9e332c6888169052618d406988a301d234dc65a8cfd024e2a3a004cc9b02724ebc6a9827319962c7c0dc8299073610c46a88d1101f633f402182a9001215dc6a44009852618bc33d839b02d2147c03e82cf0012241c47d89091d0608bc0c381d303b21cd43f18cb5120623d444182df01d90b3e317867b0a3e50544ee861081f70a4c317867b02d22cb45948035059e3a0c117873b0e6a1ccc3ee80fb28290b3e01a82a501d23a0c6a787350d46355214ccd371a2208460b4851f00fa0842139cc9b04e62c7c597819f030610c4043819b1a9235346a88d110526234465a80b326ce4c6a139cd53193601f469b817f1aa200440348101001200cc4b68cb524fe3532133c28f15be431c103424b9a3633540698d408467229c3fa42198d1211ec2b641ff8a3e329c252844b03f2329423d944f24d5075623d93a8833315dc64f413187fa327a079d315009603cc09c81310f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe0028d26827700147d44131800a3e1a090c00519fd046e0028f04823300147d34117800a376a080c0051c0103ee0028e3681e300145bc40e7800a38ca072c00500163c92051c03304e9026e954822c804f132409f400581ca039c013800501ca002c04d81010146382a013c09b004d03be8a7803d00a6123c238859d08d903b626288e8804f03940738027000a03940058101014603947014027800a039400581010146009a066c1b10abe119a013c0cd0d120014072800b007a38242498026819b0014072800b020216146ff804d089612941fe886b10d202244318de9032618d4076941b04ee033440740ed8f060012074c81909ad039e002800b01362c7a072c049000903369128da48187002c063877a814f014c247876281431dd4052409b90aa001202dc7f31221009e0b7877b000900868718512800b001404d80a1194202840108027194614642b28c9b192a129422580a1014e001434880810c6a136c93540278142328405081990042001405181010142326c25280271932016c94a824503a5016e05080a7000a1a4465485bb225e21c40984027804200140518101059a49d400e8023035211ac92580a1193612942258b1315e6029c348837b26ca323c03f851f004e32a494a931b192a2b6c1438635248205944ee926a804f00840508c9b0896029c26d861080430284650802701421c8415b805b11b232940538c9506ae324c00282cd0ef24ee45898059080e266c83a88cf033e323c65184a7034a1a440e980e9191a3ba40c3802080b7009c0508ca3119e00141668779033e323c2928059014e1a44654862f01861a9c02d80a48187009c0508ca3119e1c8415b8193014e1234968851509aa16e43de88b9111e06846504027800a028c05092dd19210086021811907d64ee4010802712e60c8c9688457019a263a057c69d0149029e05080050136329a050c0a10009027e34f90d881333fac1c38efe801318d40724005800a00246958009000a253a031c2a904bd016e2b8806280130024002805b013e35d46a584a5089604e4650807d013233ac4fc8a2d24b6067c6b98d7119a2345c23d86890a4a18d4077926a813f027c6ba400f801e1f2a04fcd4b194202646758d770cf6027c6b9847b0b7a345c14980c3056e4e0c6b886051475027e6bb8ca11a2e0a4c317867b1a96026467584a50272359423c809f008616cc12d80a7036a4edc69e886b0552453440e821f056e528a053cceb1a962cf46bc843d0d460bec15b82c3018616e431487131379027e6b284791942345c149862f0cf60264675844b1a06027c21880af1972039c0cf8183040e029c86e887107f9039e668816112de02b46b89279235502be04c8ceb086200d46b28479052619ec03e844b030e029c1fe861110d620743ef88cb26f2021409d8cd0814f158407792711ae1027e68b8d03194200d41498b3d1a7a0acca108d79087a1a8c17c93ad05fa0adc16082c3215a09d489a8cd104ce055c0ce405b82720014004805a812b0a9c126405ba62a35d46bb8ca100b632e40088ceb25ba4b846b88d17119e0624668405b9aee2cf402c801119d64b74430816325c24ecc1a283431a2e34f44678cd10a8e07b40c9882f116a09f2004c0950012001409c805b1c9a4c54516925b1c4a392c7248689013d006e85d90e329e1003e8638302801300140048139012a006c7128e4f001e392c0e588590b6201bc23e8e4d014e18bc28280af056e4e0c7248545101637ca034c19f040d006e0348095003638947278e490cf6027e1958e3e803702548378e251c9e2e0423e804700de18bc33d81a9249649d49c180871c7e008c15b82c306b619b46f980f3215a16e46d7801b1bbe16cc966871f06ea556200dc04708fa112c018801b10a621ac951943707f90026002800900d30254726405b813e371a004c139012a393c0088dc725ba218497087211c9237cc6d782b70a4a016c6ef80691c96122446781931c9219ec2548e3f001217fc43888690b62218c10b4069868a4b7424692d1239a4db202dc67b09524d3c1468e4b05c61234121400f9c9e19fc7254009a28215ac71f4005801e001402d8d31192e01a4663851f02d21de400492dd2706349415b844b094a3434149863500eb490435687dd0057001c0424009800a003c64b805b00d2331c0b4851f00fa34c46968009094e159403a8d25089634341498635248249ac3ee8477010a00ac2894075800a016c0078d31001234b459381390ef21efc1a2929520ea01a46638c9700b22364074807501ce32c205fc0cd25a101a664b807d1a621de494a819f119e022469280230896343407986351a5a0024514852880b700140078d330952325c03e8d310cf601a4663851f0ef2016c96e8d25114221ac6948a2901e1016e6998c971a6201a4663851f02d21de433d807d1a5a159405f8adb01d2349422587a300b6184443e8cf908ee11ec29d8d2f09864db205fcd2d1a6634c40b4807d095203ec2b2851f0cf618bc254813900b2233c41b81930ea206fc052887d0d4e297c05f81f680d3325c6998779033e233c69280ed1a5a066c93f818315b607dc019806881db325c254807d01d903ee69280ed847634a2007c005001e03b409c89870896129423e877915e6025494a90750f7e382c1a280fb1b4a045c0d48de927ee07dc1bd931b15ba) (ReplayFast.packedGroup 6 0xe1441082d307850a0e14182c10992147415180150eb10a0e09b82ab0505109623c8425119610d2212c101090e16ec453842508590d060058341090e113421e857106160f9c2648095141a1cf43f088d109ae1fcc1738561055614740d4824d015648542d4444d890e05fc21e857107ce00b4506808523861f7433a8679014a49fc1268425042510f6243800b0126100c2dd867d114e470c87180070bea085a1a0c2fd0603024c1e842bb821228e213cc09302f1096e04983c0836f11cc0db82dc801f16ac180800f05ba00441f141b78122051a007c4730b56003c0cc821901020e040248147060200b41f1825b090e16c413c81b7089612b415d80cf048605ec266830284f3096c24382a9008608641498049028e00b4226886125c2095c18f8471043607a42d7425b84320a4c0248147005a18dc040827102fe470c121822f0cea19e412d87e50fba0b5c86e8425087a11c417d92e1056e06dc13c9353070a070c1a045b18a32147c1a0874708e1003e2d58049028e00c41c0830108e601f41f1862f00220a9416e821903d6003c24385af08e24b840cf8183036e081c0cd844b095a20948e383408b5f01f40b4851f045e1f943ee90dd0f4648e49e981b680d3024416e400f8516183400787e508e2437403445ab8b5611ca2d6c49326d916ae1e285ab012e0b722d5c3c50016024c0a342e98c6a490417445a58c6a490494142338d0e490439a8232813702cc01c818527aa026a2d1c175140d165e04b814c89eb18d414984f48b0f104439e83c28b0b1cd426b45838c6a0a8a2bfc4c90d7d15f633a868f014902be3ba80ae8aef1cdc39e8374852f0a7c8bb82970d1e05ba2bad1ff0555135e0bd84c909ae46e22b9c6b51689128639e82a708fe3a0c3f184a1110612c214bd27f22ee0c8414b816e8ae3002c09f456d80160ce2060c1bf018115ae2d38247051a1c2a2b4c293042d159686f84b08abf061c953455d8e6a1a1c32144f58d0e2502277c63503d90dfe27784f4850f0a7c143842c80cf02cc0208a89064a4f542d781f100ce0882039c03902520dfc03945518ade15ec1b94037850e00da2a7c5a7051a230a2a5c883072d014e01e848f00a644da2a3c4c902e2043c9c2883f24691516018802f1b1515068a493e68a7708ec18e88748a6f05d432c4535892616cc9b6826121864dd406d92cc8a67057c0ba84348a5b161c2bd83748a5305b4254434795364f541ac83470265149ea37937c8a470cb41558276809f19d4342804e8a431324155922f0a8114760be85088a2316ec39e8754869f034c1a781fe8a1f503c37940f3a83203ca11bc44b046d1426017926c87630ec43be41df8076077a281c4ab297d0d2e0b38796809f0b34027434386860d2a182d0e30609103625587a4861b0c3420640cb8d76032a25ec4bd11910d361a6879889ff09d424344ed8c6e0742275c2170642048c19c44df899215e439a84de802f43d443e888118721fcc00b80c489bf147c155922f0a7113763d1887c89b718bc0e844d7a1be150223fc2a701090e8e4a38939074624da18ec47f0639132e26587f085070b0414183348997216c3ed8064800b00144ea44c5800a1dda1d5c005075512fe00286188977001455344b9800a4e5a25ac0050ca112ce0028654873b00141ce441b800a106a254c00511b5129e00285c2877b00141de44a5800a4f2a251c0051665127e002909a893b0014633449b800a2cda24cc005176912460028c6c8913001462c4487800a165a242c00516e911f60028e3a88f700145bb4479800a38e2239c0051c6111c60028eec88df00146204465800a3d62231c00518e511860028bfa88ab001461e444f800a2f12226c00518a511260028bc88883001464e443b800a370a21ac0051b5510b60028dee8853001471e4423800a31d220ec00518e1105e0028c608827001462a440f800a2f2a205c0050d3510260029096880700146af4401800a3eb21fec00520c90fd60028fe487e7001484843f1800a42721f7c0051ead0fa60028ea887cf001480943e3800a41fa1e8c00520290f16002900a8783001480643bb800a30721dcc00518310ea60028c1e873f00148444395800a315a1c0c00520f10df6002908686eb00148464373800a42121b0c0051c690d5e0029094869300147a94341800a41ea19cc0051ab50cd60028e86865b0014752432b800a3aaa193c0051d450c860028cb6863700146ca4315800a2ea2189c0051ce50c2e0028e8a860700147504301800a420217fc00521250bf60028d6085db001484542e7800a403a172c0051e490b8e0028f5a85bf00147a842dd800a3d3a16bc00521050b3e0028bfe8583001473342a3800a3b32150c0051de90a660028ef684fb00145d94277800a3bc2139c0051ddd099e0028ef884bf00146664251800a3b8a126c0051da5092e0029010848b00146ae4243800a41f211ec005211d08ee0028f54847300146314219800a3f7210bc0051a25084e0028fc0841b00147ef41ff800a3f520fcc0051fc107de0028fe883db001478a41e3800a3f9a0f0c00520cd0766002906083ab001474e41d3800a351a0e5c0051f3507160029062837b001471041bb800a417a0dbc00520b906d60028ffa83430014621419d800a41a20ccc0051f4905e60028d5882df00146b1414d800a339a0a3c0051aad)) (q (ReplayFast.packedGroup 6 0x126c0788417034218bc03e81d0802700842188041059a04e40248163003211e423e80f1088218bc00980828033061c21880bd03720b3409c804900324e0c0d4924b24e20d0c4b882c30b160d6c211841d0922126c16784990cf21cd4317802d0526138200cc07d109e006417e849f03c60bfc38681e0803312e400c8403152a085c19c81d30c5e0a4c2b184d90896217412c80cf10a6222c4128007000211a40e38548803301f408f862f003205a412881d104ed006603e811f0c5e00b425c810903a20064128410983b207e422580ce803301f408f862f005a0b342b181d1021211542378293019e08bc571801911fa23fc47d87e50fba131c2c682a9102e43748c181bf0eea072c8728235032e0b440fe411f87e60ff427683f48043232c2438049075600849c181a925ba49d49258343056e0b0c022811f08f211f421a81bd085a12b4069411f890e047c016840305fa097c10b9505117e074a08fc0b3059a04e408f82a10932470c1ad8ee90cf210dc0f2858b04cd047e03e827507ea07fc31784ad069d0086243802108f211f421a8361095e034c2164021890e012401082fd04be085c19c84af042100860168021109e05f408f849f053a0a620bec3f303f2034c13b411f80fa042431b821103a20942084c3f509b607fa010c4b9119e1c840c982b700b60084059c29904ea078a02dc1f904ea09da010c4af0ac60084150804f8aca11fa010c21107ea18bca60847e80274e0c0d4834305864c6a006c28f0512045a001c00d0006001616f83c1012e039a001c00d001e000c1f3800506160b940878171099215ec1e8862f02020e3c03e8033009a04941268855271e06d442782e7089649ca002c3e707a20014009824d2602163c98082e7030a0b942bd862f075207ec080838f00fa05d403388ff02624bac152803517d5004e28f807f008207ec1e8838f009a21540da88a1116a1dec0458493056e14141254003801e003401087790166013c007800d00421de4059810904aa0134317809710aa4e3c18d81bd06c2213c2648171089643d493988810006004c02d410980421de4059804f00421de405982550af6025c42a831b086a06f4264807f0a3e13749f340b387de0c4c21d80b307122344912834881670c4c09780ad02ca147c03f803d0992119433e804d0876062c1c48033010a2b8c3ee87e10f461fcc43a80c5091e453c084850b06d601e430d89a08043068c010804f812e11f2010c779000a068c2bd80c7009a00849808b07009e163c0f4811f0c5e0a1c059817501e210b41b08067057212bc28c82af12121ab2059cb07016606144be89af055e083c35380670416124c305411f892211e41fa806702ea05f420040218af600e42998255012e10b401088550a6a06f418e80fa804310d428f842d050e19f4317811f022e123c010828084f3025c08b4255812e11e20d1c779018e0014232840f07de10ec1c481ed0572068c0b4812f00ce4c0408d82af0692163c25785630a3224245e841a3887605f408d88550a6a14ea0bec281218e0af203ac62f01020742013c3cd0386062a002c1a30202068c243800500ea15ec23c847d063616ec8a4802680eb11941f78075062619f445388ad099205f485d885110ca220c28886bf004e125c28f83490ac204bc49785a9244a119c3a7814d09aa208415b88e710ea120495140058346121c21d857b02ee11e423e80050b7618bc33e88ad2296456c44183610b0e297c1c2833d0869068e03e848703460f4417283e70af618bc3bc8855036a112c20f84ad05ce4894126851f242e297a0d1c07d090e025c44d885508ca0fbc03a804d10ea18bc45387a326a6147c502834880eb11942dd83ee801b09e4141800f00ea11e400681a308fa18bc12a818325c206f4216808103a210f212ac31b086a01fc28f82ab0fde42ec3d18425223900360d1800d0201068e0058440801b11f4465818708f218bc00680830352047c1928435037a0a1c03f851f089612b4942938308d61cc497182cb07c1047e21a8117037a10b428f844b095a0e9a041c435037a09541b0400d80820fac00640758506002c00780750106100c09f82fd06420a7c8dc88d10fca0ce486e81a9023e097c0d185c1042d047e14f91b90fba01f428f87a30681020e016809307a20f9c1858111099205ec0418213002e08bc17387e126ca03663f980ab0a11020e185807d049a147c15587ef21761e8c88e9467036901d6005804105a6047c06c849b0946113400580d9027e0bf40c382d3042e0ae420182930c6e0c940208a9504be147c04181d3089612b403a4083a5ba020a06cc30105a6047c020809303f60ea406c844d833e4f540598181071a049c54940d981260f9c1098293005a1134126408380b2013c04192d108ea036405287750af216344d742d380161474090813f05fa232c54a82d28a3b0c04016809302620f9c152844d11960932226c62f00fa147c0b480850fba1e8c0da88cf25ba064c17384af037d10f60cd8360884b064c1e1c8cf03790d0646781d285a70af43f290dd0502085a141c00f050609e607383c1001609e2141c341050611f214ec0d303c50a0e1a0800b084a040423c8441090e16ec456888322b622ac3f988a710ca438c33e829d0e7a0a0c0cf84bf06361324013857f0a3a14fc2b083610156125c2d481550e9e) (ReplayFast.packedGroup 6 0x126c25181a5034e067c12f8a950e421efc83a8217056e021c05a8486810f049c020818706f6012c0f386d1017d01d62018339028e158c28c81d3089612ac10b86351f6e490444588a70a06064c220829313f204fc03a895902dd01d619c8519028e158c20181d30956112c10b924110fa1104258848705263edc4458503032618d4020813f0afa02bc24a851321de2a52021c07d010a12ac26c85630a321f743f1886326a6220c28185490c6218cc61989250a7a0fdc0768418802b000c021801480cb4524a134015828e05e4190844100ca00540b7406588061cd42bc856909ad00561908441006605e40bd81470992100c24d84a3010604fc14f91b90fca1f743f090dd21761fcc03282b7042e48ec00a8911018a053449782ba8087126c251804300ea1de4041c2c522ad01d683a81a90b164a541314065a7061de2021c44102f2051c0b785790806085c032813f24b605342c9807504be06c4021407582ea0a4c39a93c3001222144438487225e1f9c3fa80850d0e00d412284cd0241019620182930c6a05e40b785790e6a165c4ac8297115a286c12f402b9012201c86e87e300564a92031c64d0005012e06f80e101625352021d0ef0a4d008635380a48027121c1fa82a70859004616b852d05c5000e0078003002601240bc848905da0b3409c80e7005a00440dd806f0042067c4658327073e0834041829306e61fc4429885b0fbe20743ed8095045e081c032848702ae04641208a5b0f120aa402180b9009500860dd804902f2011c240806f0896039c016807d09120b3409c827300420c9c0b080ad073e18bc00b8373270606a493a924b056e0b0c011801d004a2a4c1068293045e46ac13a81c90232121c031837c804309cc0dd806f009205e4073802d00fa1224166813900820e7c317801706e64e0c0d4927524960d0c15b82c300462a4c774820d0abe13fa00bc525046d0046008801701cd0046010832701ce0bb4139839f00220b7c96e88cf06e60624106402181ce008400bc04902f24b8400b402181ce01240bc801704e6039c17682cd02724b740b188cf0e420dcc24383ab041a064c15b8525070e18dc1478f9f0285005e04882de8027000c0078013009e008400b404f887611e4008847c8043000c03a80030092003c009804f025a01f4232814d06260fbc0bd81110c5e008446781b10b1e0d242b1851921ea12bc47c9216804301240a6812f0aea0082027c04f00eb0244024840300220bf2027c0590026012423283ef008201d4183804f02ae12948ce8487068e16744678475035a50f2027d41900920534016858f0692158c28c84af009e121c0c281ed11fe033a03ac049029a0fbc020802d0b4604bc28f80210fca1f743f1912f102e4374441892b05c601d424388cf086642ec28f804107de18bc024814d005a01640c981bf237a05041c280ab002a00a40f684b52472195c74187310382046c2ce854f0a2a123411d40758c5e1cf415382710a7e192411d84c30b4220e2010c5a300920534016822f03d9005e00b802080b711f403781bc8043012401040518992043c019857b0249008617e806f03a50066232806f10e9005e00b809110e9005e037809108c9004e02480130032005c970819f0306066c010847908fa11041b081bd00ea10b2010c08700fa00840bd805b00a2127c09182fe80a305ec264802d00fa296c08f822f0fc2054406c93a0802f10c416681390092005c9c181a925ba11ac15b82c300a20c6c23e8441086a06f4216851f01660aaa028c07d017a028c190840305fa097c0e982170066014411740a3817a00b405180a9093e0a640f18575045d02a6264802d00fa02a406082a1052608bc3f287e121ba1fcc91c80150a11030601682ab02121d3413f938c81530a8c1fa81ff0a3e0aac3d187ee814702f419582c109660cd40ea851f010a1f9c12c40178092005c18d8441086a0e742f28360802f012400b808789d6100a00bc0bd00fa12e400b8021010e0fcc0ec85230fde1e8c17f4087899243d41b2888101520942010c32b07d20cb426d81d4802f00b405e84b9119e064c04380a30042132408888d1002e0a4c24f4021817a0cac1f482c10c5e12bc0604019802600649708083097e0124010831b08820d8446981bc8043121c02480210642100c19c82a711a1008642784bf090e0124166802d00b60a3c04287e50fba1f8489790dd10a21fcc010832d07e60bfc0ec84c911ee142439e8635067e120400a864925ca106c91c41098992147c15587ef0e9a1fcc3fb90bb0fc6220412c9175134a14fc0d0838505161cc48e783df063e072a05ec17b02d20b02059c7f704b1028e25c832d0a460c3c13b4087866a0c5c1514083a70649d4161802301e500863f888d103a9006600984bf090e01240c780190636110421a80ad05561fbc85d9105085900660248019270606a492582b70db600842b0858b005a020c14782750582099c39c84d681070cd415181f70e72148200cc0190092213c02d828f01060cac46882fe80b7016c10b4083851e084416088d104ed016e19a81f911a607fa00cc04925ba233c3908193056e0084016801901650086190825f0146085a00cc4b9005a016c00c82c1054613240888016803312bc10881d70669004e166813900920084218801325c2067c93f8181071a021c98d841d0922))) (q (q (ReplayFast.packedGroup 6 0x1cf42088a3081771534a02835b043a087c37383230b2a06443014073801200f400285a10006000405080c70092002c02680b500e6103c25a82dd280a00fc18991b911a21f741a480a9a17624bc0444073800602d4024800b125a002401e80050b42000405080c70092501401f80c1015201cc14380b78526084a039c137007a000406380a1280a00fc0268049012e0f1418588d100e60222054c049012e01461e2830b00a2093201fc325044207bc18640098092002c4a840058092002c0028001000616b405080c7009a012442a80c30152002401f83e704260f1414980c5012a4f9406e403f80120124005803f012e0fba01fc009017619d442a80490016013414380c50b46025c0f68875025e432c225851f05d248848b640098152000400180bb0cea036406188550b5a028406380490016013421d810108f210b423980d50af6432c31a80c5115a22c421a85331106147c00480b30a7a051424393e50e620e14192940501c2507c965875d007d02a605d86750092002c06080b7050e03140ac80a9019210ec216831b086a15ec86584c90a8103260649187012e07b2064c097062502a623980a90605031600080030176036402485ad0d52030c42a80a1018e00f4005804d05b25014912858f09d2114c06287a10cc61e7c3ad89df0a624ccc28740c588a650142d680c5003e476437382b107b20f4c3dd40c5898250142d6803d005252444d681ef06b6031437387a70e221b34397845307224b52062d49108a6277c158842f267502ee0618855000600042d680a1018e00f4024800b009a03243ba80a527ca1d7c95b80c5117a19ac29594050d8e524411880cb019a02ea06ec0dd01c30124005807120ea24b47e840dd8092002c026892d04010306024800b01820f9a06ac101050e11e2064c0c30092002c2c980c9014a0e2c051845315e10326024800b0186164c00185590002031c050804d27ca501401e8453019207c42cf85d10442522c10f40c9818e000400180c308a6012400585930ab2028402693e5280a21542d688bd0eca032435a84e7019a03544d681df0bd9035635a801f065202ea064c5ad007a1c543a285ed0a6226b42ca84fb05624762062c77513960292061c049007a030a060c25507dd02fe0bd84a8816f012407283e70202084c1858537230d01ce02482e703620932008c52902e20c6a000c0c7007a0134001800108ba004447980b700ed004601e80010092000c19d82af08ba00448b480c7009a035403980bf018219cc33780ef08864bcc9f7805d0d52154c9bd86e90a020de428d40c1807a45a40018001017e013422e807309a623c402480d506760abc00880a100161b2427380c501ba163c0d887b727ca0e6406040bf809a012416390d280e700f494886e313e201e2000d169014211dc249848f00e606c400040738092124c00580a10006035419d82af091e031c01e804d20ea101c05f80c900e603641ad812901bb037449e8a4f0a0e290a06ec0dd127613f452440dd89e613c44a240d98092002c49640738dfe01cc1ad40c982b2062c4bd897909e613c4493950f130100468b480a10006032423b8493091e00042aa85570ebe012400582af0676035406c80110a5a15e416f40d99496291427984f1127e200452a400180061934024800b0b1e13a4157833b01aa037400081ff03da03640fc40018092002c000811b01bf09e409840018c6a0204024800101c201ec1e083b901ca0eec0da82e701be0402070c04900160df424e82390476071407d823d01bf05d40214001800200d407381bd081a0d8206ec3ef07fa0fcc06cc551234103561e283e3033211cc10c8243006a01ea064c0030e02031c01e88f2818b0dfc27b40c18092002c02685c70b3623942ca85b72a361bbc06484c4817f03fc0ee84e6816f187c95b40a1a496028407b8355068a00f4024800b01de163c05b80bf09f2030431091b104d5030601e80f70c1102fe024800b018102de1aa81050356138a050c003249603dc0508049001616b41aa8345007a0134373871b0e3a4bf435a86b10d6616d43ba845d014a123c2ec86230f42138c33980b7020e06b40c5933f069a131205bc04d01f90286024800b0b1e02dc01e80bf08ba123c07b80a109f203061e282dd012e11ca050c351009a012408184e3011e1b0c33380a10edd02fe0638359007a036205bc049001616b401e80bf035a191405b93dd029e030497e8191042a0f243dd838b0d52174c05240c186a20f2c10282e1032203542cc86c309c6212205fc049001616b41a88345017e10fc15888af0726063426280c1280e1aa419787ba817f012400585ad06b20d44063803d069a4fec0ac818b017e0e6439585eb014a1aa43dd83c7018a036622988f2818b0124005803d08ba087424780710d5613e41e282dd0f1a0f8c143897c817f00f402680bf011203dc16d90aa817f0f7405f83e481831e3c05240bf8092002c22387af014102d61648fd8816710ec0de80fb06c2065421a40ad9d96448421f40ab81461024347824a815308648c383e281471a5434383e6812b0124080824d01ca056c024824d05ce03941258195036901ee345807a80c7018c176408781220fba03ac023003a037200ac40300ea05e400a844109d6051a03ac441080615a40bc8015000601d44678087262a2252043c1930806) (ReplayFast.packedGroup 6 0x3260248015087603ec08b831b0a8a04342b5842c818f0b14024826e818b41c429740c3859a04e4004406f80f201bc315841c808706c404682c50085030617d82f92a3a0aca05dc5630a3202ea05ec055035a022205dc02d10d902660248098816f492c27340b3836202c64fc8002815b15bc1df40a78b4e03a42a740a18526028204cc0910029023e049801480eb067c198407180ea06141594067852600d42d388150175018639a85a4800f001c001405380a62a841b6894c80a70d9c1b48966800f49d4011925b23ee06a40299195002a001c94a80f2800f026c04a800700c2019c1f38101076a0c2c2bc858480cf019c049847880cf024c18d843509be10a2030c25b01cd014e8fb8015277e465493f927500aa496c04a8067252a014c2d98935044a121401680a680a74a5492d8095232a49fc8fb8053090a0bac0534053a4b647dc00a919524ea014c1578095277e49fc02a8057003a008c1ad8ee90abe121c1d587490726023c038809906de01841d1409980aa016400e8023035209ec07183a5222a076c2ad408f86ee0eb41d2407193c6276c39c85770131019e92d809523ee00549df919524ea015402b8025003a008c354876900e2023c25d826d00cd023e1ad8ee90646157c07182b108b6023a053c13904fa118441e839508c605a434780a080e301c409c4067855e019c02940a18c6a527204ec6e10e89001e16b83e3078a1a3c1f1847304320e0439a800681370e740b080bd064d025604a80d4811f088c10f407181261212033c77501561aa44f040538f9e10a201bc635006d01460b7801100160b8a021c1c3080a16a2003c2930c6a1fd474188a7000e438c937923880170124005403f8122004201cc0930369007e2b68049067100161c3800480270274008400d873600340094011802a007c0088003012e012401c8051078100e6024830b02da00cc1f383c507720eec0dc864d078200fc02982e7036a0254021402980921dea008c01f002a06e4008831b022e11e4024810101e200f4063804d011652d421682b7092618d401b80fa8023005400f804901aa11e4216802908e60d842b78049020215f431a80810636043c02681b901ce163c00890f5110a21f48979353219606f42d08443014e43f449f820f0b3100a623c8015085a11cc00f831b021e012406a81b901ce15ec014803f086900a600084c327ce0494442887d000e1c1a00fc0150002130c02680490052121c0dc8039228e01c404d8003099e134423980f1020211e4073857b015a0c94033842d086a14cc31a93e7110a44bc86e89590852023c9f2801f01f6098424985b301420d8a00fc6350072451c345936b284e168400f408f88e601242c780af011e02ca056c071002a06e400184730002039c2bd84cf0136012408b842d055e02b42c7836101de479c0de40ad83d60054014848708f218d400080e7009204042619301086a4f9c442912f21ba256491c8429056e45bc33a869d2196169c07d409b80920352038c015009201c404ac095016e0f9a04ac29f050a0fd2038c071002a012404b83c50af60f02038c015009a00e48a38001098601240148487037224b404b83c5000623cc83a84070112124c2478fd100e21e2c04d824d012a2b8c0d980350261028606b8982803f1cc400f80b1280a12f2047c00109a2133c01c804d0092123c8a7844311b203bc23684e5215e457c08185990e36023c10186650cd21b1405240298052005203cd3b9034100a6014807903720124000892d000600ec75d845111e501e602480de80530e6c0dc81f5002a0004024804d005204d419990f7055a101c17080b5032209ea014c07903ea000c0dc80c700920e6c15a803d009a41d40448407285200a40f986bb0d8245c4a5a8fd105c2124c11691fb06e20e9203cc003037202b42c9875f007a0134024800103ea0e6c15a80c300f21bac3d690f70a1a04d419e866b031a16741d080d1005101e60fa804907360ad405080b50ebe01349f281b9007a000406084d1018a06341d8897701b6412c8f491ef01a210444c088a900f216641c1824b08ae17c2062c04d224e0cf428b82e10d82490a061c04d27ca00f4024839b087e3b2c1bb845100f102b6001804d27ca06e401e8049073602b40dc8003009200040fa839b018a1d2437590f70eb6143409a85a9115e028415a818d075e25dc06183a0818b06e4024800107360304064839b037222bc0fa80a1056a063406240c98dfa0cf2062c3b112ee25f4061c0db039a249a060c049000207d41cd83330322028415a83b0817700d411740b582e605dc07340a18736093c14a810080e7024423c403fa44a1de200fd49100521b340f48a19283d002635082c522ba02343968055035e1162002c635067e147c4774001800216b4024800b000a092c11d809701f5001601e80050b4211742478477000600042d680a1018e0124005804d0012039c21d80f1020211e423981bd0d1615ec03980b5280a00fc008831b0992043c2a384290176030400f83830186062c1e681550362163c274831906c1030e4d386030f62268a060c209063e0f5c07a8928817750142a69489043901ce024800b090e0ac40bb80b50175002601e80050b4211742478003000216b405080c70092002c0048073090e0ac414d817f016a02ec35786b90922103c1d483530e96)) (q (ReplayFast.packedGroup 6 0xa4c01590b3090e015c00b841300a60c0a02bc07903aa014e3df81270abd013e4fc8193008a011c2928049002a07fc10c84b70ac60832023c009008e01141284047808e0024238800d008601f402480150b0608da023c0090a8600c2021c003262a012400a800d00860fcc003808680870f8c0218525001a012400a82cd000604e424883fd0fe2024442983ef1006207494a89f920ea0fd40c991d5096e0d2c1f48561090e3ba4a8b404380120a82015c167070e00ac0a1403189720dcc2928272804b0264006400f82d60012006c00f0012012400a8435006211f4027800706c2149402180fb0d4610a4012800d03790096007804301f61a8c2148031009e001c1b0847908fa18bc01281170cea1c8415b842d0cb64fe2021c03108fa009408b8479009200540e781bd0e420adc21693f926ae153a018c049002a009408b8031001210d403f847901e211ec00782cd0272193434f80fb0b4e091c98a81bd0896011c2418043000e1efc1b0835d085a12ac0f5828d0a9e15ac2ee881101d6214418285bf25c9010e21d8049002a003c34f80fb262a06f423c8025022e169c216828d0bb611ca012c053004a4c540de4025801e11e42168675004a121c0048435008622bc00280e68087121c00383610956010a029c025090e002421a847908fa013c0038361085a12bc021c0d301cd009607882cd02720aa40129259000500960078479009e10b431a869f01f61a84214843b0552002421a8049002a039c0af8397110a220489787f30aba16849cd8311064a45e418d401b858a0aa48ae82f3088a1084a3f400585220012007c025085a011400d805b058a10ec0de8049002a11cc2408479001210d407882cd02720bdc04682a90326121c00787230852020c1b04025885a011400d805b058a11cc02480150876044c0de8481008e11e4004843501e20b3409c8117006215ac07d9075011a1d4c0c982b304ca489c0568360803710b402281bd08e6012400a800706c21fc442984ab001210d4292844b1f6e11e2007c8af090e105439b829102ba006c41d400d827a11ca004c0b100920054004800d00e50026004856100860e2a006c00900a61d24243857700ae01042c98049002a00240078053090e01bc2bb8749012210a407880fb01ce013c20a8687058a457483a8aa315f202f40468025266e0ddc1fd947f05e2086c006858080df01bc171823b08760b7c343802d094101be25280b50875015e25f8191033616441c589b280a7014c0048429001e03ec23c8687009200542168057014e045a02bc05301e20aa400182cd02720b14064806f00ae02340d790712a3a53fa037d15d0005014e00182ef00920054007800900a60244171823b05be0c4c0f684f507dd014e022800f0012012400a930101220b8c1a4823b10ea0b7c0f683ef0a32112c2558232808b4c54001400f859a04e40078a2d0005003e0598003001e0b3409c82c50d3e273c06480530ce2172c0228009059a04e4838835b08420fe49e4830880a70b3409c82c50d3e273c00487fd00e2011621582c50d3e273c3a9823f0565003e022800f00de0b3409c8003058a014a038c2cd027242dc3b385cb0189003e34f800e80a703244fc81af013d0116004838b0b22177c16681390092000c32682c50d3e273c064805323b602740389299008901c60048003058a1a7c029809d009216441c582cd0272273c06491db00e2193400a81130216113c22482df05c60fbc39a8a73154620a4114822b1406187457a404592ca25244a6894b008a25a204ec09d0e5219ba022c3ed07661e440224071802a0d7408a8133129a0d7c4a54053859a04e4001869f058a273c0648009071616442ef8049002a02e41718113018601c41ae813300a5030e16681390d3e0b144e780c900922594967809e8173174c1db8573251a1ca427292cf0e8a1bac27c407180060b143268009071616440248015059a0dd4171835707e2102c28c81131182209c03883bd0e76131c29c887d10a21fc498a819c80e301241668967154229c489583ed140208a415f4009859a04e43ba80b30162000c2c7864d058a1a844e780c901a2035400480b922fa01c42ef80c7084e3f3c3b090ad018a0d7438980c30f8213a487b874b12be1b3c0658aa114e22bdc1f6822908160afc41388c081970ef457084f115b1031e24382c50c9a012400a82cd044e094c45985cb0566003433882f514a624fc52883ff022a129c52a4071809202c400180d1018e02e435080b300e1031e00a848b018d030e8bf85c90e2618a483b87c08173000c35082c5139e030a022c40b1182231c41387d1057e0cdc16a400980060b1404680d100061a8416289cf016202cc16681390092005405c80c709164c5483a8009008902e606b87430e8206bc166813900061a8416289cf019242b4a7780cb079e0f6c05c815281af06bc21982cd0272000c35082c5139e032404f80b10866000c35087050166034402480150dce052c15480c7091601c698a807081ab154416f85630691034605880cd809206da058c19f0161032e36685c5216d03261a28351035a14ba063c23b012203ea038d075008b23b4162806f059a04e40628439018e0bec024801506e23dfc8ae804500e20324039c07307dd03260248015019200b4048831305be21d41a4817b0a32112c25580cf03d9) (q (ReplayFast.packedGroup 6 0x154045808900de0adc0c98049003e067c28c804b000a005400c400580de010401c801d0056112c0214003801a0084001800d0046016c00d869d000a0b8a011c00f01260034010c05100d2000a00bc00f00de039c049804d00220b7c00b808880330034003802101f60034073847901e200bc003805b00d6003c3df8023056e10b401b81170076006401288cf0326067c239811d08690096003806108e5008e00380e706c21c84046808b037a064c026804f08e5006e0068007000601a421440178062001c1b98193033e42cc139401580de23448598470802702a43ee400d801a003c3ba8013072a12241cf80e7053e005c003801b0b1a00f4031803f0f7e015c02e80148037004c01340178026039c02982de8027005c23c801b010e004a00dc017008211e400383f300de23441f14017801e006c0178097002e00b200dc00f0d1e000400d800b087600cc05f80a103d9006e39a800f0d1e001c03780290ace146431f842d008a020431a94270096229c0cf9353078500360068047001e11e4347801b004a0164011842d008a509c003819b115a10ec2a58434804b0164011827f001e012c0cd802508f200bc1b081710a3210ec0cf88cf037a112c255805f08590166013800c804700340118027808e039a011c0230002009c0ab8025008b003c23c8361085a1a3c03288228047008c0064025808e0032011c04700350036008804d04fe00043ba800d0b1a001c0138044801b013413f800f000200940138049003e000c83a92950112008c0cf803d0076451c00691ce809300441a48071005a0b7c46882dc804b0044026827f004a001c022c19b011201c401682df025e064c9a34025804a1dd40a48775007a0114024805700b2008a022c045002201340008775135e012c03683d515f2006c956806680db0044000804b00ea01c4033c0bf05bd011601e804d228e003c022868f0922004c011803b0f7d009e00380268037039c39a8478801b03c4248801b001a126202cc059002901860178361099606f202fc68f00c100ee01d806700be01b2038c0110875010e2559236802b010c00a406d8c120052033c12b0029017e12e801480bb09a400a405984c2005202bc493002900f601e8014807700ec00a404d809a005200bc017001d009e013819080ab215400a404f8ac601b201ac035001d012e000809a808f024c00740458d0a003a021c04d00ed007e003801e808300041f4403980020cd2018c001064d00be000831a805b0004189402b80020b0200ec00103a9006e000831480330924007401380220fba007c0450002010c005802d00ce001c018800f005605942f28046801f002c01680070062146402780010086019c017801902f6003c00d844b0956033c00e400f80164b84016400b8022001602f81b900a900060008005003600e40028001037a005c00d4005800a2364001400980be0152002c00910aa001402a4009800a000401c801a800b000c0008079008200241f58013000a061c00582c9058e3ba4228804a80171c840044005890e01bc0058015000e003c46583ab00ae01640498045009e00ac002801c80b319d4038805a80af002c00a800704860df4204823d0e7a02ea01fc7750092052402b8a528027010400483eb000601bc003800100f2145496892f300ba11b439090fd03e60b2433286691062016c01287750b1226c2004c00b002a003c0008008801f004c0058015000e03ec00c84790d1600040de805901ce121403c8003119e101c83a819f1dd210b421a80a7001e045c2438831030e43f496880130016005407d801908f21a2c0008079085a029c08b845112e5004e00c8013087500e60098874806b0e2421d40018072006401a8013000100e601a803f000100d60058015007201cc01a807d0016005400380930062013c386801c80e700e40058015000e112c073836108f212ac3f8851910a63edc216403980160054023809308e500d604980448053001c0188361002f002c047400180aa00b421d8389081e210422f804d0002133c00182dd005208ec01a811b20ea005c20380891fa250140d9834d0692163c06a91a0806b0fbc016803500f607b2014c8410082124c0144009801200e2038c009014501be0048094804300240104069801202ba033c0090ae1016e00480a480af0024055405580121de2029c0090f15013e00483e680930024354404780120f12022c0090781010e004830a80630024173402d80120b92015c0090499009600482b080470024157401d8012084a00dc009036900660048100802f02dc355400d853e42cc0c99169011d002600180170032001c20b8043001a002413b82cd0272012400a915d145a4a544fc907500aa07e411e819305260074053813b2a3a006c018802b090d007600c82cd0272005c00384170f7e10dc516823d03f2457402a801d004641d494a82c50086003400480490cea0bec060824104ae3dfc09d855f0136019a00cc045001a0024024801501f2117c0128019002e003402180cd004a0d240248015005a020c17181ed008e08bc3f1888312560b7a023c00d0012168c16f4017801a012400a804f00d2012400a8053009e011c006804300fa0094277801680a7013c022c045004a21d2027c003008a011c29282cd02720034021807d009200548ae89f9004600740c9804f0c6a) (ReplayFast.packedGroup 1 0x58003000e10ec00180070002011c026801105be00b401a80bf0066004c04240038006002400240038006001400780930031001600b8003009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31612 : (runProg 6 (evenMask 217) (s31612,get4 s31612 0) p31612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 50] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h71 h85 h98 h102 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,Z7655,(R u1 Z3 1)⟩,⟨Z908,Z5400,Z908,Z908⟩,⟨(R u91 Z1590 91),(R (R Z6424 u85 85) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2664,(R (R Z6974 u70 70) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3745,(R (R Z7801 u104 104) u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1096,Z5613,Z1096,Z1096⟩,⟨Z1827,Z6676,Z1827,Z1827⟩,⟨Z2866,(R Z7207 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z555 91),Z4175,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5853,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2235,(R Z6799 u108 108),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7398 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z698,Z5099,Z698,Z698⟩,⟨(R u91 Z1430 91),(R (R Z6080 u70 70) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,(R Z6878 u118 118),Z2451,Z2451⟩,⟨Z3271,(R (R Z7498 u85 85) u118 118),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7671 u108 108),(R u65 Z22 65)⟩,⟨Z933,Z5443,Z933,Z933⟩,⟨Z1634,(R Z6468 u108 108),Z1634,Z1634⟩,⟨Z2688,(R (R Z7001 u70 70) u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u8 Z372 8),Z3794,(R (R Z7818 u108 108) u110 110),(R u8 Z372 8)⟩,⟨Z1112,Z5735,Z1112,Z1112⟩,⟨(R u37 Z1885 37),(R (R Z6725 u70 70) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2894,(R (R Z7265 u104 104) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z593,Z4657,Z593,Z593⟩,⟨Z1345,Z5974,Z1345,Z1345⟩,⟨(R u37 Z2287 37),(R Z6817 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),Z7423,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z753,Z5153,Z753,Z753⟩,⟨Z1503,(R Z6100 u70 70),Z1503,Z1503⟩,⟨Z2541,(R Z6918 u70 70),Z2541,Z2541⟩,⟨Z3295,(R Z7536 u118 118),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3604,Z7687,(R u98 (R u65 Z70 65) 98)⟩,⟨Z989,Z5472,Z989,Z989⟩,⟨Z1654,(R Z6571 u104 104),Z1654,Z1654⟩,⟨Z2771,(R (R Z7017 u70 70) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z475,Z3826,Z475,Z475⟩,⟨(R u71 Z1180 71),Z5774,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6764,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2939 121),(R Z7304 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z4960,Z640,Z640⟩,⟨(R u91 Z1379 91),Z6012,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6835,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3188,(R Z7453 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u8 Z785 8),Z5187,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1520,Z6304,Z1520,Z1520⟩,⟨Z2606,(R Z6937 u70 70),Z2606,Z2606⟩,⟨Z3316,(R (R Z7570 u85 85) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3665,(R Z7771 u104 104),(R u8 Z158 8)⟩,⟨Z1031,Z5499,Z1031,Z1031⟩,⟨Z1773,(R Z6612 u104 104),Z1773,Z1773⟩,⟨Z2830,Z7173,Z2830,Z2830⟩⟩,⟨⟨Z508,Z3868,Z508,Z508⟩,⟨Z1223,Z5819,Z1223,Z1223⟩,⟨Z2214,Z6781,Z2214,Z2214⟩,⟨(R u121 Z2973 121),(R Z7347 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z676,Z5032,Z676,Z676⟩,⟨(R u27 Z1397 27),(R (R Z6050 u70 70) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R Z6861 u104 104),Z2435,Z2435⟩,⟨Z3246,(R Z7470 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z825 u72 72),Z5323,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1549,(R Z6370 u104 104),Z1549,Z1549⟩,⟨Z2648,(R Z6954 u70 70),Z2648,Z2648⟩,⟨Z3375,(R (R Z7607 u85 85) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3447,Z7659,(R u1 Z7 1)⟩,⟨Z914,Z5405,Z914,Z914⟩,⟨(R u91 Z1597 91),(R Z6434 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2668,(R Z6978 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3750,(R (R (R Z7805 u104 104) u110 110) u118 118),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1100,Z5658,Z1100,Z1100⟩,⟨Z1837,Z6696,Z1837,Z1837⟩,⟨Z2871,Z7229,Z2871,Z2871⟩⟩,⟨⟨Z565,Z4343,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5869,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2240,(R Z6803 u118 118),Z2240,Z2240⟩,⟨Z3069,Z7406,Z3069,Z3069⟩⟩,⟨⟨(R Z718 u70 70),Z5116,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1461,(R Z6084 u70 70),Z1461,Z1461⟩,⟨Z2455,(R Z6902 u70 70),Z2455,Z2455⟩,⟨Z3275,(R Z7505 u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3539,(R (R Z7675 u110 110) u118 118),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z941 27),Z5454,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,(R Z6482 u118 118),Z1642,Z1642⟩,⟨Z2695,(R Z7005 u70 70),Z2695,Z2695⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z3811,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨Z1132,Z5747,Z1132,Z1132⟩,⟨(R u37 Z1961 37),(R Z6729 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2911 u104 104) u118 118),(R (R Z7269 u104 104) u118 118),(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨Z605,Z4912,Z605,Z605⟩,⟨Z1353,Z5993,Z1353,Z1353⟩,⟨(R u37 Z2296 37),(R Z6822 u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3132 121),(R Z7428 u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z759 71),Z5165,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1507,(R Z6204 u104 104),Z1507,Z1507⟩,⟨(R Z2565 u34 34),(R Z6923 u70 70),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3302,(R Z7541 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7702 u118 118),(R u1 Z103 1)⟩,⟨Z1008,Z5478,Z1008,Z1008⟩,⟨Z1658,Z6584,Z1658,Z1658⟩,⟨(R Z2778 u38 38),(R (R Z7022 u70 70) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,⟨(R u71 Z1194 71),Z5780,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2130,Z6768,Z2130,Z2130⟩,⟨(R u121 Z2943 121),(R Z7320 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4972,Z645,Z645⟩,⟨(R u91 Z1383 91),(R Z6020 u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,(R Z6849 u108 108),Z2403,Z2403⟩,⟨(R (R Z3208 u110 110) u118 118),Z7457,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u8 Z792 8),Z5191,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1529,(R Z6319 u104 104),Z1529,Z1529⟩,⟨Z2626,(R Z6941 u70 70),Z2626,Z2626⟩,⟨Z3325,(R Z7574 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z176,Z3689,(R Z7775 u104 104),Z176⟩,⟨Z1035,Z5507,Z1035,Z1035⟩,⟨Z1791,(R Z6616 u104 104),Z1791,Z1791⟩,⟨Z2850,(R Z7182 u110 110),Z2850,Z2850⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1232,Z5829,Z1232,Z1232⟩,⟨(R Z2221 u108 108),(R Z6786 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7367 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,Z5040,Z680,Z680⟩,⟨(R u27 Z1401 27),(R Z6058 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,(R Z6865 u108 108),Z2439,Z2439⟩,⟨Z3257,(R Z7475 u110 110),Z3257,Z3257⟩⟩,⟨⟨Z830,Z5376,Z830,Z830⟩,⟨Z1553,Z6386,Z1553,Z1553⟩,⟨Z2652,(R (R Z6959 u70 70) u85 85),Z2652,Z2652⟩,⟨Z3395,(R (R Z7611 u85 85) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R Z7663 u104 104),(R u1 Z11 1)⟩,⟨Z922,Z5420,Z922,Z922⟩,⟨Z1620,(R Z6444 u85 85),Z1620,Z1620⟩,⟨Z2674,(R Z6983 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z364 8),Z3755,(R (R Z7809 u104 104) u118 118),(R u8 Z364 8)⟩,⟨Z1104,Z5691,Z1104,Z1104⟩,⟨Z1854,(R Z6716 u70 70),Z1854,Z1854⟩,⟨Z2875,Z7234,Z2875,Z2875⟩⟩,⟨⟨Z580,Z4453,Z580,Z580⟩,⟨Z1307,(R Z5953 u70 70),Z1307,Z1307⟩,⟨Z2245,(R Z6809 u85 85),Z2245,Z2245⟩,⟨Z3091,(R Z7411 u85 85),Z3091,Z3091⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5131,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1483,(R Z6088 u70 70),Z1483,Z1483⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z6906 u70 70),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3279,(R Z7509 u118 118),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7679 u118 118),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z5462,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,Z6498,Z1646,Z1646⟩,⟨(R u37 Z2706 37),(R (R (R Z7009 u70 70) u104 104) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5753,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u8 Z2021 8),Z6752,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R u121 Z2931 121),Z7295,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4945,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1357,(R Z5997 u104 104),Z1357,Z1357⟩,⟨Z2341,(R Z6826 u118 118),Z2341,Z2341⟩,⟨Z3158,Z7433,Z3158,Z3158⟩⟩,⟨⟨(R u71 Z765 71),Z5175,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1512,Z6260,Z1512,Z1512⟩,⟨(R u98 Z2581 98),(R Z6927 u70 70),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3307,(R Z7548 u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7706 u104 104) u110 110),(R u65 Z117 65)⟩,⟨Z1021,Z5489,Z1021,Z1021⟩,⟨(R u102 (R u98 Z1749 98) 102),Z6596,(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨Z2808,(R Z7027 u70 70),Z2808,Z2808⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨Z1206,Z5789,Z1206,Z1206⟩,⟨(R u98 Z2163 98),(R Z6773 u110 110),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2947 57),Z7334,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5015,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),(R Z6034 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R Z6853 u118 118),Z2414,Z2414⟩,⟨Z3219,(R (R Z7462 u104 104) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z804,Z5218,Z804,Z804⟩,⟨Z1536,Z6334,Z1536,Z1536⟩,⟨Z2633,(R Z6945 u70 70),Z2633,Z2633⟩,⟨Z3339,(R (R Z7580 u85 85) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3694,(R Z7788 u118 118),Z187⟩,⟨Z1040,Z5569,Z1040,Z1040⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6624 u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2857 u103 103),Z7193,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u27 Z528 27),Z3892,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1242,Z5839,Z1242,Z1242⟩,⟨Z2226,(R Z6790 u118 118),Z2226,Z2226⟩,⟨(R u121 Z2982 121),(R Z7372 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z684,Z5085,Z684,Z684⟩,⟨(R u91 Z1422 91),(R Z6068 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R Z6869 u110 110),Z2443,Z2443⟩,⟨Z3262,Z7481,Z3262,Z3262⟩⟩,⟨⟨(R u65 Z866 65),Z5382,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),(R Z6402 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,(R (R (R Z6964 u70 70) u85 85) u108 108),Z2656,Z2656⟩,⟨Z3413,(R Z7636 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3496,(R (R Z7667 u108 108) u110 110),(R u1 Z17 1)⟩,⟨Z927,Z5433,Z927,Z927⟩,⟨Z1629,(R Z6461 u104 104),Z1629,Z1629⟩,⟨Z2679,(R Z6987 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z368 8),Z3767,(R Z7813 u104 104),(R u8 Z368 8)⟩,⟨Z1108,Z5721,Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R Z6720 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2879,(R Z7240 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z588,Z4563,Z588,Z588⟩,⟨Z1329,Z5966,Z1329,Z1329⟩,⟨(R u37 Z2278 37),(R Z6813 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3101 u108 108),(R Z7418 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z745 u7 7),Z5144,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R Z1499 u85 85),(R Z6094 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2511,(R Z6913 u70 70),Z2511,Z2511⟩,⟨Z3284,(R Z7519 u118 118),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7683,(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z5467,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,(R Z6504 u104 104),Z1650,Z1650⟩,⟨Z2755,(R (R (R Z7013 u70 70) u104 104) u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z450 65),Z3822,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1152,Z5761,Z1152,Z1152⟩,⟨(R Z2032 u38 38),(R Z6758 u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2935 121),(R Z7300 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z624,Z4955,Z624,Z624⟩,⟨(R u27 Z1365 27),(R Z6002 u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),(R Z6831 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3174,(R Z7438 u110 110),Z3174,Z3174⟩⟩,⟨⟨Z777,Z5180,Z777,Z777⟩,⟨Z1516,Z6276,Z1516,Z1516⟩,⟨Z2594,(R Z6932 u70 70),Z2594,Z2594⟩,⟨Z3312,Z7557,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R Z7710 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,Z5493,Z1027,Z1027⟩,⟨(R u98 Z1754 98),(R (R Z6608 u104 104) u110 110),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2817,(R Z7032 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨(R u8 Z1215 8),Z5798,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2175,Z6777,Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z7339,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z672,Z5021,Z672,Z672⟩,⟨(R u91 Z1392 91),(R Z6042 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6857 u104 104) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3234,(R Z7466 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z816,Z5303,Z816,Z816⟩,⟨Z1544,(R Z6350 u85 85),Z1544,Z1544⟩,⟨Z2644,(R Z6950 u70 70),Z2644,Z2644⟩,⟨Z3353,(R (R Z7602 u85 85) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z191,Z3729,(R (R (R Z7797 u104 104) u108 108) u110 110),Z191⟩,⟨Z1066,Z5596,Z1066,Z1066⟩,⟨Z1823,(R Z6640 u108 108),Z1823,Z1823⟩,⟨Z2861,Z7198,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z546 91),Z4095,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1251 u72 72),Z5848,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2230,Z6794,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7376 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z688,Z5093,Z688,Z688⟩,⟨(R u91 Z1426 91),(R (R Z6072 u70 70) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2447,(R Z6873 u110 110),Z2447,Z2447⟩,⟨Z3267,(R Z7486 u118 118),Z3267,Z3267⟩⟩,⟨⟨Z896,Z5390,Z896,Z896⟩,⟨(R u91 Z1580 91),(R (R Z6417 u85 85) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2660,(R (R (R Z6968 u70 70) u85 85) u118 118),Z2660,Z2660⟩,⟨Z3433,Z7641,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7656,(R u1 Z4 1)⟩,⟨Z910,Z5401,Z910,Z910⟩,⟨(R u91 Z1591 91),(R (R Z6426 u85 85) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2665,(R (R Z6975 u70 70) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z258 8),Z3746,(R (R Z7802 u104 104) u108 108),(R u8 Z258 8)⟩,⟨Z1097,Z5628,Z1097,Z1097⟩,⟨Z1828,(R Z6680 u118 118),Z1828,Z1828⟩,⟨Z2867,Z7211,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z557 91),Z4195,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5854,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2236,(R Z6800 u110 110),Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7402,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z700,Z5100,Z700,Z700⟩,⟨Z1446,(R Z6081 u70 70),Z1446,Z1446⟩,⟨Z2452,(R Z6881 u118 118),Z2452,Z2452⟩,⟨Z3272,Z7501,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7672 u108 108),(R u65 Z25 65)⟩,⟨Z934,Z5444,Z934,Z934⟩,⟨Z1635,(R Z6472 u110 110),Z1635,Z1635⟩,⟨Z2690,(R (R Z7002 u70 70) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u8 Z373 8),Z3795,(R (R Z7822 u108 108) u110 110),(R u8 Z373 8)⟩,⟨Z1113,Z5736,Z1113,Z1113⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6726 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2903,(R (R Z7266 u104 104) u110 110),Z2903,Z2903⟩⟩,⟨⟨Z596,Z4659,Z596,Z596⟩,⟨Z1347,(R Z5978 u85 85),Z1347,Z1347⟩,⟨(R u37 Z2290 37),Z6818,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3111 57),Z7425,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z754,Z5158,Z754,Z754⟩,⟨Z1504,Z6188,Z1504,Z1504⟩,⟨Z2542,(R (R Z6919 u70 70) u85 85),Z2542,Z2542⟩,⟨Z3296,Z7537,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3613,(R Z7697 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1001,Z5473,Z1001,Z1001⟩,⟨Z1655,(R Z6572 u104 104),Z1655,Z1655⟩,⟨(R Z2774 u38 38),(R (R Z7018 u70 70) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z480,Z3828,Z480,Z480⟩,⟨(R u71 Z1182 71),Z5775,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2117,Z6765,Z2117,Z2117⟩,⟨(R u121 Z2940 121),Z7305,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z4962,Z642,Z642⟩,⟨(R u91 Z1380 91),Z6014,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R Z6836 u118 118),Z2382,Z2382⟩,⟨Z3197,(R Z7454 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u8 Z786 8),Z5188,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1524,Z6316,Z1524,Z1524⟩,⟨Z2616,(R (R Z6938 u70 70) u104 104),Z2616,Z2616⟩,⟨Z3317,(R (R Z7571 u85 85) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3666,(R Z7772 u104 104),(R u8 Z160 8)⟩,⟨Z1032,Z5503,Z1032,Z1032⟩,⟨Z1786,(R Z6613 u104 104),Z1786,Z1786⟩,⟨Z2837,Z7177,Z2837,Z2837⟩⟩,⟨⟨Z509,Z3873,Z509,Z509⟩,⟨Z1228,Z5820,Z1228,Z1228⟩,⟨(R Z2217 u108 108),Z6782,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7362 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z677,Z5033,Z677,Z677⟩,⟨(R u27 Z1398 27),(R (R Z6052 u70 70) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2436,(R Z6862 u104 104),Z2436,Z2436⟩,⟨Z3247,(R (R Z7471 u108 108) u118 118),Z3247,Z3247⟩⟩,⟨⟨(R Z827 u72 72),Z5325,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1550,(R Z6372 u104 104),Z1550,Z1550⟩,⟨Z2649,(R Z6955 u70 70),Z2649,Z2649⟩,⟨Z3376,(R (R Z7608 u85 85) u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3449,(R (R Z7660 u104 104) u108 108),(R u1 Z8 1)⟩,⟨Z916,Z5408,Z916,Z916⟩,⟨(R u91 Z1598 91),(R Z6436 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2670,(R (R Z6979 u70 70) u118 118),Z2670,Z2670⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3752,(R (R Z7806 u104 104) u110 110),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1101,Z5661,Z1101,Z1101⟩,⟨Z1838,(R Z6704 u118 118),Z1838,Z1838⟩,⟨Z2872,(R Z7230 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z574,Z4351,Z574,Z574⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5870,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2241,Z6804,Z2241,Z2241⟩,⟨Z3072,Z7407,Z3072,Z3072⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5123,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1470,(R Z6085 u70 70),Z1470,Z1470⟩,⟨Z2471,(R Z6903 u70 70),Z2471,Z2471⟩,⟨Z3276,(R Z7506 u110 110),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R Z7676 u110 110),Z35⟩,⟨(R u27 Z954 27),Z5456,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z6484 u118 118),Z1643,Z1643⟩,⟨Z2697,(R (R Z7006 u70 70) u118 118),Z2697,Z2697⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨(R (R Z1142 u70 70) u85 85),Z5748,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1969 37),(R Z6730 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2916 57),(R Z7270 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z608,Z4914,Z608,Z608⟩,⟨Z1354,Z5994,Z1354,Z1354⟩,⟨Z2299,(R Z6823 u110 110),Z2299,Z2299⟩,⟨(R u121 Z3138 121),Z7429,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z760,Z5168,Z760,Z760⟩,⟨Z1508,Z6216,Z1508,Z1508⟩,⟨(R u98 Z2570 98),(R (R Z6924 u70 70) u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3303,(R Z7542 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7703,(R u1 Z104 1)⟩,⟨Z1016,Z5481,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6588,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2779 u38 38),(R (R Z7023 u70 70) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z488,Z3837,Z488,Z488⟩,⟨(R Z1196 u85 85),Z5783,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2133,Z6770,Z2133,Z2133⟩,⟨(R u121 Z2944 121),(R Z7323 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4984,Z647,Z647⟩,⟨(R u91 Z1384 91),Z6022,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z6850 u110 110),Z2404,Z2404⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7458 u118 118),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R u8 Z795 8),Z5192,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1532,(R Z6320 u104 104),Z1532,Z1532⟩,⟨Z2627,(R Z6942 u70 70),Z2627,Z2627⟩,⟨Z3326,(R (R Z7575 u85 85) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z181,Z3690,(R (R Z7776 u108 108) u110 110),Z181⟩,⟨Z1037,Z5527,Z1037,Z1037⟩,⟨Z1799,(R (R Z6618 u104 104) u118 118),Z1799,Z1799⟩,⟨(R (R Z2853 u103 103) u117 117),Z7188,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z515 27),Z3884,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1234,Z5831,Z1234,Z1234⟩,⟨Z2222,(R Z6787 u110 110),Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z7368,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z5073,Z681,Z681⟩,⟨(R u27 Z1402 27),(R Z6065 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2440,(R (R Z6866 u108 108) u118 118),Z2440,Z2440⟩,⟨Z3258,(R Z7478 u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z836 1),Z5377,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1554 27),Z6388,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2653,(R (R Z6960 u70 70) u85 85),Z2653,Z2653⟩,⟨Z3397,(R (R (R Z7620 u85 85) u110 110) u118 118),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z7664 u104 104) u118 118),(R u1 Z12 1)⟩,⟨Z924,Z5427,Z924,Z924⟩,⟨Z1621,Z6450,Z1621,Z1621⟩,⟨Z2675,(R (R Z6984 u70 70) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z365 8),Z3756,(R Z7810 u104 104),(R u8 Z365 8)⟩,⟨Z1105,Z5701,Z1105,Z1105⟩,⟨(R u98 Z1860 98),(R Z6717 u70 70),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2876,(R Z7235 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z583,Z4515,Z583,Z583⟩,⟨Z1321,(R Z5954 u70 70),Z1321,Z1321⟩,⟨Z2246,(R (R Z6810 u85 85) u104 104),Z2246,Z2246⟩,⟨Z3096,(R Z7414 u85 85),Z3096,Z3096⟩⟩,⟨⟨Z724,Z5136,Z724,Z724⟩,⟨(R Z1494 u85 85),(R (R Z6090 u70 70) u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R Z6908 u70 70),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3281,Z7511,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7680,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z5463,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,(R Z6501 u104 104),Z1647,Z1647⟩,⟨(R u37 Z2708 37),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5754,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u8 Z2029 8),Z6753,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2932 121),Z7296,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4948,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1358,(R Z5998 u104 104),Z1358,Z1358⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,⟨Z3166,Z7435,Z3166,Z3166⟩⟩,⟨⟨(R u71 Z768 71),Z5176,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1513,(R Z6262 u104 104),Z1513,Z1513⟩,⟨(R u98 Z2583 98),(R Z6928 u70 70),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3308,(R (R Z7549 u108 108) u118 118),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7707 u104 104),(R u65 Z118 65)⟩,⟨Z1022,Z5490,Z1022,Z1022⟩,⟨(R u102 (R u98 Z1750 98) 102),(R (R Z6602 u104 104) u108 108),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2811,(R (R Z7028 u70 70) u118 118),Z2811,Z2811⟩⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,⟨(R u8 Z1209 8),Z5792,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2166 u108 108) u110 110),Z6774,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z2948 57),(R Z7335 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5016,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1389 91),(R Z6036 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z6854,Z2415,Z2415⟩,⟨Z3231,(R Z7463 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z807,Z5263,Z807,Z807⟩,⟨Z1537,Z6336,Z1537,Z1537⟩,⟨Z2639,(R (R Z6946 u70 70) u85 85),Z2639,Z2639⟩,⟨Z3341,(R (R Z7585 u85 85) u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3696,Z7789,(R Z188 u72 72)⟩,⟨Z1041,Z5570,Z1041,Z1041⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6626 u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7194 u104 104),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z531 27),Z4051,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z5841,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2227,Z6791,Z2227,Z2227⟩,⟨Z2998,(R Z7373 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z685,Z5089,Z685,Z685⟩,⟨(R u91 Z1423 91),(R (R Z6069 u70 70) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,(R Z6870 u110 110),Z2444,Z2444⟩,⟨Z3263,Z7482,Z3263,Z3263⟩⟩,⟨⟨(R Z878 u85 85),Z5383,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),(R Z6404 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2657,(R (R (R Z6965 u70 70) u85 85) u110 110),Z2657,Z2657⟩,⟨Z3415,Z7638,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7668 u108 108),(R u1 Z18 1)⟩,⟨Z930,Z5435,Z930,Z930⟩,⟨Z1630,(R Z6462 u104 104),Z1630,Z1630⟩,⟨Z2680,(R Z6988 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z369 8),Z3775,(R (R Z7815 u104 104) u118 118),(R u8 Z369 8)⟩,⟨Z1109,Z5727,Z1109,Z1109⟩,⟨(R u37 Z1881 37),(R Z6722 u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2884,(R Z7242 u110 110),Z2884,Z2884⟩⟩,⟨⟨Z589,Z4575,Z589,Z589⟩,⟨Z1330,Z5968,Z1330,Z1330⟩,⟨(R u37 Z2281 37),(R Z6814 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3102 u108 108),(R Z7419 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z750 u7 7),Z5145,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1500,(R Z6095 u70 70),Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R (R Z6914 u70 70) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3288,(R Z7531 u104 104),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,Z7684,(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5468,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,(R Z6508 u108 108),Z1651,Z1651⟩,⟨Z2757,(R (R Z7014 u70 70) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1161,Z5763,Z1161,Z1161⟩,⟨(R u121 Z2093 121),Z6759,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R Z7301 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z628,Z4957,Z628,Z628⟩,⟨(R u27 Z1372 27),(R Z6006 u110 110),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2351 u38 38),(R Z6832 u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3175,Z7439,Z3175,Z3175⟩⟩,⟨⟨(R u8 Z779 8),Z5181,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1517,Z6296,Z1517,Z1517⟩,⟨Z2597,(R (R Z6933 u70 70) u85 85),Z2597,Z2597⟩,⟨Z3313,Z7562,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z7711 u104 104),(R u65 Z129 65)⟩,⟨Z1028,Z5494,Z1028,Z1028⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z6609 u104 104),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2824,(R (R Z7034 u70 70) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨(R u8 Z1217 8),Z5799,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2179,Z6778,Z2179,Z2179⟩,⟨(R u57 Z2954 57),(R Z7340 u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z5022,Z673,Z673⟩,⟨(R u91 Z1393 91),(R Z6044 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6858 u104 104),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3239,(R Z7467 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z819,Z5315,Z819,Z819⟩,⟨Z1546,Z6358,Z1546,Z1546⟩,⟨Z2645,(R (R Z6951 u70 70) u104 104),Z2645,Z2645⟩,⟨Z3359,(R Z7603 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3739,(R (R Z7798 u104 104) u108 108),(R Z192 u72 72)⟩,⟨Z1067,Z5601,Z1067,Z1067⟩,⟨Z1824,(R (R Z6644 u108 108) u118 118),Z1824,Z1824⟩,⟨Z2862,(R Z7199 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z548 91),Z4131,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z5849,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2231,Z6795,Z2231,Z2231⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7377 u108 108) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z689,Z5094,Z689,Z689⟩,⟨(R u91 Z1427 91),(R (R Z6074 u70 70) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2448,Z6874,Z2448,Z2448⟩,⟨Z3268,(R Z7489 u85 85),Z3268,Z3268⟩⟩,⟨⟨Z898,Z5392,Z898,Z898⟩,⟨(R u91 Z1584 91),(R (R Z6418 u85 85) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2661,(R (R Z6969 u70 70) u85 85),Z2661,Z2661⟩,⟨Z3434,(R Z7652 u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7657 u118 118),(R u1 Z5 1)⟩,⟨Z911,Z5403,Z911,Z911⟩,⟨(R u91 Z1592 91),(R Z6430 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,(R (R Z6976 u70 70) u110 110),Z2666,Z2666⟩⟩,⟨⟨(R Z272 u38 38),Z3747,(R (R Z7803 u104 104) u110 110),(R Z272 u38 38)⟩,⟨Z1098,Z5636,Z1098,Z1098⟩,⟨Z1835,Z6684,Z1835,Z1835⟩,⟨Z2868,(R Z7215 u85 85),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z558 91),Z4237,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5857,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2237,Z6801,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7403 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z703,Z5101,Z703,Z703⟩,⟨Z1447,(R Z6082 u70 70),Z1447,Z1447⟩,⟨Z2453,(R Z6882 u118 118),Z2453,Z2453⟩,⟨Z3273,Z7503,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3525,(R Z7673 u110 110),(R u65 Z26 65)⟩,⟨Z935,Z5446,Z935,Z935⟩,⟨Z1640,Z6476,Z1640,Z1640⟩,⟨Z2692,(R (R Z7003 u70 70) u110 110),Z2692,Z2692⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3799,(R Z7826 u108 108),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1114,Z5737,Z1114,Z1114⟩,⟨(R u37 Z1959 37),(R Z6727 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7267 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z602,Z4695,Z602,Z602⟩,⟨Z1350,Z5982,Z1350,Z1350⟩,⟨(R u37 Z2291 37),Z6820,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R Z7426 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u71 Z755 71),Z5159,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1505,Z6200,Z1505,Z1505⟩,⟨Z2552,(R Z6920 u70 70),Z2552,Z2552⟩,⟨Z3297,(R (R Z7539 u104 104) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7699 u110 110),Z88⟩,⟨Z1002,Z5474,Z1002,Z1002⟩,⟨Z1656,(R Z6576 u108 108),Z1656,Z1656⟩,⟨(R Z2776 u38 38),(R (R (R Z7019 u70 70) u108 108) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,⟨(R u71 Z1184 71),Z5776,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2118,(R Z6766 u85 85),Z2118,Z2118⟩,⟨(R u121 Z2941 121),Z7308,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z4963,Z643,Z643⟩,⟨(R u91 Z1381 91),Z6016,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,Z6837,Z2385,Z2385⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7455 u110 110),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u8 Z788 8),Z5189,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1526,(R Z6317 u104 104),Z1526,Z1526⟩,⟨Z2621,(R (R Z6939 u70 70) u108 108),Z2621,Z2621⟩,⟨Z3319,(R (R Z7572 u85 85) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3668,(R (R Z7773 u104 104) u118 118),Z165⟩,⟨Z1033,Z5504,Z1033,Z1033⟩,⟨Z1787,(R Z6614 u104 104),Z1787,Z1787⟩,⟨Z2839,Z7179,Z2839,Z2839⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨Z1229,Z5824,Z1229,Z1229⟩,⟨(R Z2219 u108 108),Z6784,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7364 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z678,Z5038,Z678,Z678⟩,⟨(R u27 Z1399 27),(R Z6054 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,(R (R Z6863 u108 108) u110 110),Z2437,Z2437⟩,⟨Z3251,(R Z7472 u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z828 u72 72),Z5348,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1551,(R Z6376 u108 108),Z1551,Z1551⟩,⟨Z2650,(R (R Z6956 u70 70) u118 118),Z2650,Z2650⟩,⟨Z3378,(R (R (R Z7609 u85 85) u104 104) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R Z7661 u104 104) u110 110),(R u1 Z9 1)⟩,⟨Z920,Z5409,Z920,Z920⟩,⟨Z1606,(R (R Z6438 u85 85) u118 118),Z1606,Z1606⟩,⟨Z2672,(R Z6980 u70 70),Z2672,Z2672⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3753,(R (R Z7807 u104 104) u110 110),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1102,Z5667,Z1102,Z1102⟩,⟨(R u98 Z1847 98),(R Z6714 u70 70),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2873,(R Z7231 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z576,Z4353,Z576,Z576⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5906,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2242,(R Z6806 u85 85),Z2242,Z2242⟩,⟨Z3074,(R Z7408 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5125,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1476,(R Z6086 u70 70),Z1476,Z1476⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R Z6904 u70 70) u85 85),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3277,Z7507,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7677 u110 110),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),Z5459,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z6490,Z1644,Z1644⟩,⟨Z2699,(R Z7007 u70 70),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5749,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1970 37),Z6748,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),Z7293,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4919,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1355,Z5995,Z1355,Z1355⟩,⟨Z2333,Z6824,Z2333,Z2333⟩,⟨(R u121 Z3144 121),Z7430,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u71 Z761 71),Z5172,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1509,Z6228,Z1509,Z1509⟩,⟨Z2571,(R (R Z6925 u70 70) u108 108),Z2571,Z2571⟩,⟨Z3304,(R (R Z7543 u104 104) u118 118),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,Z7704,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1018,Z5484,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6592 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2806,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,⟨Z1201,Z5784,Z1201,Z1201⟩,⟨(R Z2142 u34 34),(R Z6771 u104 104),(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨(R u121 Z2945 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z665 u69 69),Z5005,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),Z6024,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z6851,Z2406,Z2406⟩,⟨(R (R Z3210 u110 110) u118 118),Z7459,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z796,Z5211,Z796,Z796⟩,⟨Z1534,Z6329,Z1534,Z1534⟩,⟨Z2630,(R (R Z6943 u70 70) u118 118),Z2630,Z2630⟩,⟨Z3327,(R Z7577 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z182,Z3691,(R Z7777 u108 108),Z182⟩,⟨Z1038,Z5538,Z1038,Z1038⟩,⟨Z1811,(R (R Z6620 u104 104) u118 118),Z1811,Z1811⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7189 u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z518 27),Z3885,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1236,Z5832,Z1236,Z1236⟩,⟨Z2224,Z6788,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R (R Z7370 u104 104) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z682,Z5082,Z682,Z682⟩,⟨(R u27 Z1404 27),(R Z6066 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2441,(R Z6867 u108 108),Z2441,Z2441⟩,⟨Z3259,Z7479,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z849 1),Z5378,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1558 27),Z6394,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2654,(R (R Z6962 u70 70) u85 85),Z2654,Z2654⟩,⟨Z3405,Z7634,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7665 u104 104),(R u1 Z15 1)⟩,⟨Z925,Z5431,Z925,Z925⟩,⟨Z1622,Z6452,Z1622,Z1622⟩,⟨Z2677,(R (R Z6985 u70 70) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z366 8),Z3757,(R Z7811 u104 104),(R u8 Z366 8)⟩,⟨Z1106,Z5712,Z1106,Z1106⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6718 u70 70) u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2877,Z7236,Z2877,Z2877⟩⟩,⟨⟨Z585,Z4537,Z585,Z585⟩,⟨Z1324,(R Z5955 u70 70),Z1324,Z1324⟩,⟨Z2248,(R (R Z6811 u85 85) u108 108),Z2248,Z2248⟩,⟨(R Z3099 u108 108),(R (R Z7415 u85 85) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,Z5140,Z728,Z728⟩,⟨(R Z1495 u85 85),(R (R Z6092 u70 70) u118 118),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2488,(R (R Z6909 u70 70) u104 104),Z2488,Z2488⟩,⟨Z3282,(R Z7514 u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7681,(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z5465,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,(R Z6502 u104 104),Z1648,Z1648⟩,⟨(R u37 Z2710 37),(R (R Z7011 u70 70) u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5757,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u8 Z2030 8),Z6755,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u121 Z2933 121),Z7298,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4953,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1363 27),(R Z5999 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,⟨Z3172,(R Z7436 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u71 Z770 71),Z5177,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1514,(R Z6264 u104 104),Z1514,Z1514⟩,⟨(R u98 Z2587 98),(R (R Z6929 u70 70) u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3309,(R Z7550 u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R Z7708 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5491,Z1025,Z1025⟩,⟨(R u102 (R u98 Z1751 98) 102),(R (R Z6604 u104 104) u108 108),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2813,(R Z7029 u70 70),Z2813,Z2813⟩⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,⟨Z1210,Z5793,Z1210,Z1210⟩,⟨Z2170,Z6775,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R Z7337 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5017,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1390 91),(R Z6038 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6855,Z2418,Z2418⟩,⟨Z3232,(R Z7464 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z809,Z5264,Z809,Z809⟩,⟨Z1541,(R Z6340 u118 118),Z1541,Z1541⟩,⟨Z2641,(R Z6947 u70 70),Z2641,Z2641⟩,⟨Z3351,(R (R Z7597 u85 85) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3707,(R Z7794 u118 118),(R Z189 u72 72)⟩,⟨Z1063,Z5587,Z1063,Z1063⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6628 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2859,(R Z7196 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z541 91),Z4063,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,Z5845,Z1249,Z1249⟩,⟨Z2228,Z6792,Z2228,Z2228⟩,⟨Z2999,(R (R Z7374 u104 104) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z686,Z5090,Z686,Z686⟩,⟨(R u91 Z1424 91),(R (R Z6070 u70 70) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,(R (R Z6871 u110 110) u118 118),Z2445,Z2445⟩,⟨Z3264,(R Z7483 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z883,Z5386,Z883,Z883⟩,⟨(R u27 Z1566 27),(R Z6406 u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2658,(R (R Z6966 u70 70) u85 85),Z2658,Z2658⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7669 u108 108),(R u65 Z19 65)⟩,⟨Z931,Z5439,Z931,Z931⟩,⟨Z1631,(R Z6463 u104 104),Z1631,Z1631⟩,⟨Z2682,(R (R Z6989 u70 70) u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u8 Z370 8),Z3787,(R (R Z7816 u104 104) u118 118),(R u8 Z370 8)⟩,⟨Z1110,Z5728,Z1110,Z1110⟩,⟨(R u37 Z1882 37),(R (R Z6723 u70 70) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2890,(R Z7257 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z590,Z4583,Z590,Z590⟩,⟨Z1331,Z5970,Z1331,Z1331⟩,⟨(R u37 Z2284 37),(R (R Z6815 u85 85) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3103 u108 108),(R (R Z7420 u85 85) u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z751,Z5146,Z751,Z751⟩,⟨Z1501,(R Z6096 u70 70),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R Z6915 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3290,(R Z7532 u108 108),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3601,(R Z7685 u118 118),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z982 91),Z5469,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1652,(R Z6569 u104 104),Z1652,Z1652⟩,⟨Z2760,(R (R Z7015 u70 70) u104 104),Z2760,Z2760⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨Z1163,Z5764,Z1163,Z1163⟩,⟨(R u121 Z2100 121),(R Z6761 u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2937 121),Z7302,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z637,Z4958,Z637,Z637⟩,⟨(R u27 Z1377 27),(R Z6008 u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R Z6833 u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3178,Z7440,Z3178,Z3178⟩⟩,⟨⟨(R u8 Z782 8),Z5183,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1518,(R Z6300 u85 85),Z1518,Z1518⟩,⟨Z2600,(R Z6934 u70 70),Z2600,Z2600⟩,⟨Z3314,(R Z7567 u85 85),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R (R Z7769 u104 104) u108 108),(R u65 Z130 65)⟩,⟨Z1029,Z5495,Z1029,Z1029⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6610 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2827,(R (R Z7035 u70 70) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,⟨(R u8 Z1220 8),Z5805,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2188,Z6779,Z2188,Z2188⟩,⟨(R u57 Z2955 57),Z7342,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,Z5026,Z674,Z674⟩,⟨Z1394,(R Z6046 u70 70),Z1394,Z1394⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6859 u104 104),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3240,(R (R Z7468 u108 108) u110 110),Z3240,Z3240⟩⟩,⟨⟨Z822,Z5317,Z822,Z822⟩,⟨Z1547,Z6366,Z1547,Z1547⟩,⟨Z2646,(R (R Z6952 u70 70) u108 108),Z2646,Z2646⟩,⟨Z3372,(R (R (R Z7605 u85 85) u104 104) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R (R Z7799 u104 104) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1068,Z5606,Z1068,Z1068⟩,⟨Z1825,(R Z6648 u108 108),Z1825,Z1825⟩,⟨Z2863,Z7200,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z550 91),Z4147,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u72 72),Z5850,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2233,Z6797,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7383 u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z690,Z5095,Z690,Z690⟩,⟨(R u91 Z1428 91),(R (R Z6076 u70 70) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,(R Z6875 u118 118),Z2449,Z2449⟩,⟨Z3269,(R (R Z7493 u85 85) u104 104),Z3269,Z3269⟩⟩,⟨⟨Z904,Z5393,Z904,Z904⟩,⟨(R u91 Z1585 91),(R (R Z6419 u85 85) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,(R Z6971 u70 70),Z2662,Z2662⟩,⟨Z3437,(R Z7653 u108 108),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,Z7658,(R u1 Z6 1)⟩,⟨Z913,Z5404,Z913,Z913⟩,⟨(R u91 Z1596 91),(R Z6432 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2667,(R Z6977 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3749,(R (R Z7804 u104 104) u110 110),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1099,Z5656,Z1099,Z1099⟩,⟨Z1836,(R Z6692 u118 118),Z1836,Z1836⟩,⟨Z2870,(R (R Z7219 u85 85) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z560,Z4327,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5863,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2239,Z6802,Z2239,Z2239⟩,⟨Z3052,(R Z7404 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z709,Z5115,Z709,Z709⟩,⟨Z1455,(R Z6083 u70 70),Z1455,Z1455⟩,⟨Z2454,(R Z6901 u70 70),Z2454,Z2454⟩,⟨Z3274,(R Z7504 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7674 u110 110),(R u65 Z31 65)⟩,⟨Z936,Z5452,Z936,Z936⟩,⟨Z1641,Z6480,Z1641,Z1641⟩,⟨Z2693,(R Z7004 u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3810,(R Z7836 u110 110),(R u8 (R Z375 u7 7) 8)⟩,⟨Z1115,Z5743,Z1115,Z1115⟩,⟨(R u37 Z1960 37),(R (R Z6728 u70 70) u118 118),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2908 u104 104) u118 118),(R Z7268 u104 104),(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨Z603,Z4906,Z603,Z603⟩,⟨Z1351,Z5984,Z1351,Z1351⟩,⟨(R u37 Z2294 37),(R Z6821 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),(R Z7427 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z758 71),Z5161,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1506,(R Z6202 u104 104),Z1506,Z1506⟩,⟨Z2554,(R Z6921 u70 70),Z2554,Z2554⟩,⟨Z3301,(R (R Z7540 u104 104) u110 110),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7700,(R u1 Z92 1)⟩,⟨Z1005,Z5477,Z1005,Z1005⟩,⟨Z1657,(R Z6580 u110 110),Z1657,Z1657⟩,⟨(R Z2777 u38 38),(R (R Z7020 u70 70) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z485,Z3832,Z485,Z485⟩,⟨(R u71 Z1193 71),Z5779,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2129,Z6767,Z2129,Z2129⟩,⟨(R u121 Z2942 121),Z7318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨(R u91 Z1382 91),(R Z6018 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2394,(R Z6848 u104 104),Z2394,Z2394⟩,⟨(R Z3206 u118 118),Z7456,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u8 Z791 8),Z5190,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1527,(R Z6318 u104 104),Z1527,Z1527⟩,⟨Z2623,(R (R Z6940 u70 70) u110 110),Z2623,Z2623⟩,⟨Z3321,(R Z7573 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z175,Z3670,(R Z7774 u104 104),Z175⟩,⟨Z1034,Z5505,Z1034,Z1034⟩,⟨Z1788,(R Z6615 u104 104),Z1788,Z1788⟩,⟨Z2841,(R Z7180 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z511,Z3881,Z511,Z511⟩,⟨Z1231,Z5828,Z1231,Z1231⟩,⟨(R Z2220 u108 108),(R Z6785 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),Z7365,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z5039,Z679,Z679⟩,⟨(R u27 Z1400 27),(R Z6056 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,(R Z6864 u108 108),Z2438,Z2438⟩,⟨Z3252,(R Z7474 u110 110),Z3252,Z3252⟩⟩,⟨⟨(R Z829 u72 72),Z5358,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1552,Z6384,Z1552,Z1552⟩,⟨Z2651,(R Z6957 u70 70),Z2651,Z2651⟩,⟨Z3380,(R (R Z7610 u85 85) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R Z7662 u104 104),(R u1 Z10 1)⟩,⟨Z921,Z5412,Z921,Z921⟩,⟨Z1618,(R Z6442 u85 85),Z1618,Z1618⟩,⟨Z2673,(R Z6981 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3754,(R Z7808 u104 104),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1103,Z5682,Z1103,Z1103⟩,⟨(R u98 Z1848 98),(R Z6715 u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2874,(R Z7232 u110 110),Z2874,Z2874⟩⟩,⟨⟨Z578,Z4355,Z578,Z578⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5946,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2243,(R Z6807 u85 85),Z2243,Z2243⟩,⟨Z3075,Z7409,Z3075,Z3075⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5127,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1477,(R Z6087 u70 70),Z1477,Z1477⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R Z6905 u70 70),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3278,Z7508,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z7678,(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z5460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,Z6492,Z1645,Z1645⟩,⟨(R u37 Z2703 37),(R Z7008 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5751,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1972 37),Z6749,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7294 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4942,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1356,Z5996,Z1356,Z1356⟩,⟨Z2339,Z6825,Z2339,Z2339⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7431 u118 118),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u71 Z764 71),Z5174,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1511,Z6248,Z1511,Z1511⟩,⟨(R u98 Z2577 98),(R (R Z6926 u70 70) u110 110),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3305,(R Z7544 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R Z7705 u104 104) u108 108),(R u65 Z116 65)⟩,⟨Z1019,Z5485,Z1019,Z1019⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6594,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2807,(R (R Z7025 u70 70) u110 110),Z2807,Z2807⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨(R u8 Z1204 8),Z5785,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u98 Z2152 98),(R Z6772 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2946,Z7332,Z2946,Z2946⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5014,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z6026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z6852,Z2407,Z2407⟩,⟨Z3211,(R (R Z7461 u104 104) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u8 Z797 8),Z5217,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1535,Z6331,Z1535,Z1535⟩,⟨Z2632,(R Z6944 u70 70),Z2632,Z2632⟩,⟨Z3337,(R Z7579 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3692,(R Z7785 u110 110),Z183⟩,⟨Z1039,Z5546,Z1039,Z1039⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6622 u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2856 u103 103) u117 117),Z7190,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z522 27),Z3888,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1240,Z5833,Z1240,Z1240⟩,⟨Z2225,Z6789,Z2225,Z2225⟩,⟨(R u121 Z2981 121),(R (R Z7371 u104 104) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z683,Z5083,Z683,Z683⟩,⟨(R u91 Z1421 91),(R Z6067 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2442,(R Z6868 u108 108),Z2442,Z2442⟩,⟨Z3260,(R Z7480 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z859 65),Z5379,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z6396,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2655,(R (R (R Z6963 u70 70) u85 85) u104 104),Z2655,Z2655⟩,⟨Z3412,(R Z7635 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7666 u104 104),(R u1 Z16 1)⟩,⟨Z926,Z5432,Z926,Z926⟩,⟨Z1628,Z6460,Z1628,Z1628⟩,⟨Z2678,(R (R Z6986 u70 70) u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z367 8),Z3763,(R (R Z7812 u104 104) u118 118),(R u8 Z367 8)⟩,⟨Z1107,Z5713,Z1107,Z1107⟩,⟨(R u37 Z1879 37),(R Z6719 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2878,Z7237,Z2878,Z2878⟩⟩,⟨⟨Z586,Z4539,Z586,Z586⟩,⟨Z1328,(R Z5956 u70 70),Z1328,Z1328⟩,⟨Z2249,(R (R Z6812 u85 85) u110 110),Z2249,Z2249⟩,⟨Z3100,(R (R Z7416 u85 85) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z737,Z5141,Z737,Z737⟩,⟨Z1496,(R Z6093 u70 70),Z1496,Z1496⟩,⟨(R u57 Z2490 57),(R (R Z6911 u70 70) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,Z7518,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7682 u118 118),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z5466,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,(R Z6503 u104 104),Z1649,Z1649⟩,⟨(R u37 Z2716 37),(R (R Z7012 u70 70) u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3821,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z5758,Z1148,Z1148⟩,⟨(R u8 Z2031 8),(R Z6756 u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u121 Z2934 121),(R Z7299 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨(R u27 Z1364 27),(R Z6000 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,Z6830,Z2348,Z2348⟩,⟨Z3173,(R Z7437 u108 108),Z3173,Z3173⟩⟩,⟨⟨Z773,Z5178,Z773,Z773⟩,⟨Z1515,(R Z6268 u108 108),Z1515,Z1515⟩,⟨(R Z2589 u118 118),(R Z6930 u70 70),(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3310,(R Z7553 u110 110),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R (R Z7709 u104 104) u118 118),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1026,Z5492,Z1026,Z1026⟩,⟨(R u98 Z1752 98),(R (R Z6606 u104 104) u110 110),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2816,(R (R Z7031 u70 70) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R u8 Z1211 8),Z5796,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2172,(R Z6776 u118 118),Z2172,Z2172⟩,⟨(R u57 Z2950 57),Z7338,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z5018,Z671,Z671⟩,⟨(R u91 Z1391 91),(R Z6040 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,(R (R Z6856 u104 104) u108 108),Z2427,Z2427⟩,⟨Z3233,(R (R Z7465 u104 104) u118 118),Z3233,Z3233⟩⟩,⟨⟨Z810,Z5294,Z810,Z810⟩,⟨Z1543,Z6344,Z1543,Z1543⟩,⟨Z2642,(R Z6948 u70 70),Z2642,Z2642⟩,⟨Z3352,(R (R Z7598 u85 85) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3727,(R Z7795 u118 118),(R Z190 u72 72)⟩,⟨Z1065,Z5591,Z1065,Z1065⟩,⟨Z1818,(R Z6636 u108 108),Z1818,Z1818⟩,⟨Z2860,Z7197,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z544 91),Z4093,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),Z5847,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2229,(R Z6793 u85 85),Z2229,Z2229⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7375 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z687,Z5091,Z687,Z687⟩,⟨(R u91 Z1425 91),(R (R Z6071 u70 70) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2446,(R Z6872 u110 110),Z2446,Z2446⟩,⟨Z3265,Z7484,Z3265,Z3265⟩⟩,⟨⟨Z894,Z5387,Z894,Z894⟩,⟨(R u27 Z1572 27),(R Z6416 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2659,(R (R Z6967 u70 70) u85 85),Z2659,Z2659⟩,⟨Z3420,(R Z7640 u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R (R Z7670 u108 108) u118 118),(R u65 Z21 65)⟩,⟨Z932,Z5441,Z932,Z932⟩,⟨Z1632,(R Z6464 u104 104),Z1632,Z1632⟩,⟨Z2686,(R Z6990 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R u8 Z371 8),Z3793,(R Z7817 u104 104),(R u8 Z371 8)⟩,⟨Z1111,Z5734,Z1111,Z1111⟩,⟨(R u37 Z1883 37),(R (R Z6724 u70 70) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2892,Z7263,Z2892,Z2892⟩⟩,⟨⟨Z592,Z4633,Z592,Z592⟩,⟨Z1344,Z5972,Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R Z6816 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R Z7421 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z752 71),Z5149,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1502,(R Z6098 u70 70),Z1502,Z1502⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6917 u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3292,Z7535,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R Z7686 u118 118),(R u65 Z69 65)⟩,⟨Z985,Z5470,Z985,Z985⟩,⟨Z1653,(R Z6570 u104 104),Z1653,Z1653⟩,⟨Z2764,(R (R (R Z7016 u70 70) u108 108) u110 110),Z2764,Z2764⟩⟩,⟨⟨Z471,Z3825,Z471,Z471⟩,⟨(R Z1173 u7 7),Z5770,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2106 121),Z6762,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7303,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,Z4959,Z639,Z639⟩,⟨(R u91 Z1378 91),Z6010,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6834,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,Z7442,Z3181,Z3181⟩⟩,⟨⟨Z783,Z5184,Z783,Z783⟩,⟨Z1519,Z6302,Z1519,Z1519⟩,⟨Z2604,(R Z6935 u70 70),Z2604,Z2604⟩,⟨Z3315,(R Z7569 u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R (R Z7770 u104 104) u110 110),Z141⟩,⟨Z1030,Z5496,Z1030,Z1030⟩,⟨Z1765,(R Z6611 u104 104),Z1765,Z1765⟩,⟨Z2829,(R Z7036 u70 70),Z2829,Z2829⟩⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,⟨(R u8 Z1221 8),Z5818,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2207,(R Z6780 u85 85),Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z7345 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,Z5029,Z675,Z675⟩,⟨(R u27 Z1395 27),(R Z6048 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6860 u104 104) u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3245,(R Z7469 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R Z824 u72 72),Z5321,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1548,Z6368,Z1548,Z1548⟩,⟨Z2647,(R (R Z6953 u70 70) u110 110),Z2647,Z2647⟩,⟨Z3373,(R (R (R Z7606 u85 85) u104 104) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R (R (R Z7800 u104 104) u108 108) u118 118),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z5612,Z1095,Z1095⟩,⟨Z1826,(R Z6660 u110 110),Z1826,Z1826⟩,⟨Z2865,Z7203,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z554 91),Z4163,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1254,Z5851,Z1254,Z1254⟩,⟨Z2234,(R Z6798 u104 104),Z2234,Z2234⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7385 u110 110) u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z691,Z5098,Z691,Z691⟩,⟨(R u91 Z1429 91),(R (R Z6078 u70 70) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,Z6876,Z2450,Z2450⟩,⟨Z3270,(R Z7497 u85 85),Z3270,Z3270⟩⟩,⟨⟨Z906,Z5394,Z906,Z906⟩,⟨(R u91 Z1586 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2663,(R Z6973 u70 70),Z2663,Z2663⟩,⟨Z3439,(R Z7654 u110 110),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31612 ok31612)
