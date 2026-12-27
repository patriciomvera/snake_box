import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s39878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141303956185305) (lf 8559982882616152113166) (lf 90117)) (node (lf 2080595983) (lf 1080958477495304236) (lf 8560226106682844512324) (lf 2080595983)) (node (lf 12819161239) (lf 11677564974) (lf 12819161239) (lf 12819161239)) (node (lf 6107553823) (lf 1022398488803180558) (lf 6107553823) (lf 6107553823))) (node (node (lf 1646725) (lf 3326223) (lf 6936768486617095995412) (lf 1646725)) (node (lf 8412526040113556504708) (lf 1015813) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 12482871354) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642343) (lf 1022407286104293408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456911) (lf 3260741) (lf 1153018271965249562) (lf 11879456911)) (node (lf 90673421238059478307651620) (lf 136348502523994) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 16643981402) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 140754334122032) (lf 8389501005) (lf 8389501005))) (node (node (lf 5973155865) (lf 3457393) (lf 7969840206738331500580) (lf 5973155865)) (node (lf 132503030849709) (lf 1026907583170576414) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 1080981565829988436) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 6789068428839538032652) (lf 679987) (lf 679987)))) (node (node (node (lf 1335429) (lf 2056379) (lf 6936723447322287325198) (lf 1335429)) (node (lf 720663361889681550) (lf 12080685108) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11511308765289616048152) (lf 8486430111093989425198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248755873) (lf 1044959917650018318) (lf 17248755873) (lf 17248755873))) (node (node (lf 9597722763) (lf 3277083) (lf 6493947550754970746902) (lf 9597722763)) (node (lf 15503581351) (lf 125353251864652) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 927843786141843514) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 140748226584608) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3260753) (lf 6789140497428692369440) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 1144046255204073479) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 139654620758136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 936852083230507068) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404224882845061103626) (lf 3391869) (lf 1153049059096592422) (lf 10404224882845061103626)) (node (lf 1482931) (lf 963857187716382750) (lf 1482931) (lf 1482931)) (node (lf 5973401671) (lf 1144050653250650196) (lf 5973401671) (lf 5973401671)) (node (lf 1728691) (lf 6936714439023520940044) (lf 1728691) (lf 1728691)))) (node (node (node (lf 565253) (lf 1148555360443678910) (lf 7969840194643703595022) (lf 565253)) (node (lf 1319057) (lf 12482723847) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550665770) (lf 7896044232040197341236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 1022435872601735188) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11610988683) (lf 3326247) (lf 6789149499130388987926) (lf 11610988683)) (node (lf 15637749927) (lf 1117005966346223694) (lf 15637749927) (lf 15637749927)) (node (lf 56630151028807) (lf 15435874380) (lf 56630151028807) (lf 56630151028807)) (node (lf 893027) (lf 140752723410980) (lf 893027) (lf 893027))) (node (node (lf 10182981059645284720644) (lf 3440987) (lf 7969786161343779700768) (lf 10182981059645284720644)) (node (lf 97318524510375) (lf 7600842271570151194654) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364581849158054887438) (lf 126452159529036) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 1022425980218163268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094669) (lf 10603446279) (lf 7969876242132420296752) (lf 10403094669)) (node (lf 33538661720085) (lf 1144001175227432990) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 1144050653250650202) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136355885383860) (lf 1153029266142167052) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 204805) (lf 3211529) (lf 6789077440436839301140) (lf 204805)) (node (lf 55528894308389) (lf 14362386518) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 1026919677798547508) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1022405086678351898) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3277113) (lf 1153030366324899862) (lf 7600842263877932630150)) (node (lf 12550774955) (lf 1026938371845161046) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 15301640276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 846773493613166640) (lf 1958091) (lf 1958091))) (node (node (lf 14429659287) (lf 3424615) (lf 1153030366995988512) (lf 14429659287)) (node (lf 8781505959783715651726) (lf 8486340030305348829214) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523155985) (lf 1035941170838716494) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 140752723837016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 846764701211852940) (lf 1116979577059786757) (lf 7969849227131725791292) (lf 846764701211852940)) (node (lf 6936804533563976614036) (lf 136350985551916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900403601361141784) (lf 1022405085738827788) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2023639) (lf 6493929531958414721038) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 155655) (lf 9445854497302812360920) (lf 6789122473134578204686) (lf 155655)) (node (lf 4228112407) (lf 11678048302) (lf 1153035867104346182) (lf 4228112407)) (node (lf 855785096216887446) (lf 11677679662) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8523538463) (lf 1022407284896333838) (lf 8523538463) (lf 8523538463))) (node (node (lf 1384601) (lf 3277077) (lf 7674674278363839266836) (lf 1384601)) (node (lf 10846892702916925472774) (lf 17046683653) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325151) (lf 12482986042) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 1022418281220735008) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940557) (lf 3211591) (lf 1153024869035114522) (lf 14026940557)) (node (lf 97318390292621) (lf 139647037456474) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 131956697071716) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 936849884207251512) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877015) (lf 3424627) (lf 8560172045895129923620) (lf 14563877015)) (node (lf 132503030833297) (lf 7896134291938117009438) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 136347495645268) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 5682272791614206427148) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 1711436586065690684) (lf 6936768483318561112078) (lf 1335431)) (node (lf 855771350710796430) (lf 927840488210939956) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711622825) (lf 1026916379263664174) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 1022405086275698708) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3277089) (lf 7674539171474529533974) (lf 10403045515)) (node (lf 3288670247) (lf 113258623828046) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 8855401027962940342330) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388457) (lf 1022413883442593828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403111059) (lf 3424597) (lf 8560027928508030550048) (lf 10403111059)) (node (lf 1433647) (lf 1144050653854679160) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1117005965339246668) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 1044938474623098940) (lf 16175194287) (lf 16175194287))) (node (node (lf 10404369013426299748362) (lf 3506557) (lf 1153022671488221232) (lf 10404369013426299748362)) (node (lf 1532083) (lf 9150548917749667250206) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 117656066408534) (lf 5839151175) (lf 5839151175)) (node (lf 8121131109) (lf 6936768482219049484300) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1613957) (lf 17249018097) (lf 7674701296663068655630) (lf 1613957)) (node (lf 3422855203) (lf 1080966174076698682) (lf 3422855203) (lf 3422855203)) (node (lf 105016045559987) (lf 117659824472116) (lf 105016045559987) (lf 105016045559987)) (node (lf 130307766132901) (lf 1022401787874983958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863667727) (lf 3359023) (lf 7231916392896497319958) (lf 43433863667727)) (node (lf 12416589993) (lf 1144027563506122759) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 17046683724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 846767996055027750) (lf 909387) (lf 909387))) (node (node (lf 12147957909) (lf 3162463) (lf 7674674284960909033504) (lf 12147957909)) (node (lf 97318524477583) (lf 98966650126366) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 139646433460300) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 140752723673156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269901) (lf 927828393717252126) (lf 7969885249331675054128) (lf 1269901)) (node (lf 93091568025196665124454420) (lf 810742496027377708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 9371981942711529554020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598033) (lf 3326217) (lf 6051252713483388846100) (lf 598033)) (node (lf 88255274414891845003001860) (lf 737287) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 8412679166894570913844) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777063) (lf 1022413882771505178) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3391803) (lf 6789122479731647971354) (lf 1140973581)) (node (lf 11745452171) (lf 117656670666838) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 1015892) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 1022424879364341808) (lf 2056395) (lf 2056395))) (node (node (lf 14429708439) (lf 3228009) (lf 8560262115688654241824) (lf 14429708439)) (node (lf 62125695688749) (lf 113260301500446) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396576851988690042896) (lf 1144027563506221134) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8892402629997261095088) (lf 5460875833932270125068) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636831121435) (lf 86870479306782) (lf 1153029269363392572) (lf 34636831121435)) (node (lf 9002857884217955877012) (lf 1080958476085723180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 1022418279878557708) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286731) (lf 9445854497302006923448) (lf 7674566188674247294990) (lf 286731)) (node (lf 88521357582479) (lf 963865986829303854) (lf 1153049061915164752) (lf 88521357582479)) (node (lf 1107989974287171734) (lf 136351119769646) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777873) (lf 846754801915494414) (lf 1777873) (lf 1777873))) (node (node (lf 1138699) (lf 3211543) (lf 7010609506107596963860) (lf 1138699)) (node (lf 10847144907794593103878) (lf 113258623778892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 136351925076026) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 1022421579755667488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7674638256168252850316) (lf 3342663) (lf 1153025968546758682) (lf 7674638256168252850316)) (node (lf 130304007577765) (lf 1144039658604183652) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 140752723574840) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 3375481) (lf 7674638259462424887334) (lf 12416458905)) (node (lf 1080961229026328720) (lf 8855364983772758523934) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117661905731730) (lf 1117018059967332436) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023651) (lf 5903651734897633214476) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 8523800639) (lf 7969786151448175050766) (lf 1597579)) (node (lf 158331889238040) (lf 1026919677798285319) (lf 158331889238040) (lf 158331889238040)) (node (lf 1531963) (lf 1035923578652672046) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 1022418280415428628) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3227941) (lf 6493974572352735019030) (lf 13624369291)) (node (lf 3825541157) (lf 963883579015348302) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 102262903619642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803241) (lf 1130506871569350692) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 3424599) (lf 7674593220167616217120) (lf 14161240211)) (node (lf 34637904994343) (lf 6862963501421172195358) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531337228) (lf 131948912263244) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718415) (lf 140752723607612) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 3408255) (lf 7674692308155511570480) (lf 12550627475)) (node (lf 12550824083) (lf 1080950779504443422) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1026938371106963542) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 1153018271025725452) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 581639) (lf 3227907) (lf 7674728318260832927758) (lf 581639)) (node (lf 11208532131) (lf 1089612) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029082) (lf 131953475846196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705543946405) (lf 846759199962005526) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 96217938927759) (lf 3260721) (lf 1153018271696814102) (lf 96217938927759)) (node (lf 3154485291) (lf 126452763508820) (lf 3154485291) (lf 3154485291)) (node (lf 127007486189767) (lf 125358150811726) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133264657432618) (lf 1022425978204897318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 7010609512704666730528) (lf 84023517438318590189256710)) (node (lf 131403519221903) (lf 9371756724247253647390) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656582) (lf 963883575995449422) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419347177) (lf 1044959921408114758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1319061) (lf 86870344810526) (lf 1153035865627951152) (lf 1319061)) (node (lf 99517816152213) (lf 8486340038001930223660) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 1144046255204171888) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 6124985643284297842702) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760605869320014184452) (lf 3260685) (lf 6936696429023057936404) (lf 79791760605869320014184452)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576082975) (lf 8486529193584326639668) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394310) (lf 1130507970409906202) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3195197) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 26941055131661) (lf 1144031962157006934) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286981) (lf 126458199326806) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 3359083) (lf 7231916400593078714404) (lf 2214797335)) (node (lf 62125695672337) (lf 125354929586206) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448521) (lf 8855473096552094679118) (lf 14027448521) (lf 14027448521)) (node (lf 974965) (lf 6789041407241773760524) (lf 974965) (lf 974965))) (node (node (lf 2214846487) (lf 810742499852582956) (lf 1153040264479834172) (lf 2214846487)) (node (lf 12819308711) (lf 1080958476085837868) (lf 12819308711) (lf 12819308711)) (node (lf 1117012018962432152) (lf 1022424876948422668) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496542763149099064) (lf 5903651735997144842254) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 548899) (lf 1040507) (lf 7674584203072756809742) (lf 548899)) (node (lf 105014032031895) (lf 1080959577141149742) (lf 105014032031895) (lf 105014032031895)) (node (lf 1405154423310975000) (lf 1035923578652557358) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1712289) (lf 1022425976594284558) (lf 1712289) (lf 1712289))) (node (node (lf 5033271307) (lf 3326231) (lf 1153025968144105492) (lf 5033271307)) (node (lf 15503532199) (lf 117656804573260) (lf 15503532199) (lf 15503532199)) (node (lf 14161584323) (lf 102262903504954) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 1022431475360464928) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 3457359) (lf 1153035864151556122) (lf 3422724115)) (node (lf 103915460010125) (lf 1144040758115811430) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107521091) (lf 136355548954736) (lf 6107521091) (lf 6107521091)) (node (lf 7449927759) (lf 1022424880169648188) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 3473785) (lf 1153022670817132582) (lf 1269787)) (node (lf 3959857203) (lf 963857187447930910) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 126452159529044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 6493974566855176880140) (lf 2056403) (lf 2056403)))) (node (node (node (lf 7158066364012550996100) (lf 1153061709118619886) (lf 7969822180245194080270) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 1144013270325116980) (lf 10805829785) (lf 10805829785)) (node (lf 33539064487963) (lf 8855473078959908634670) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876069) (lf 1022424877485293588) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3162407) (lf 7674566193072293806102) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 1026933973798649934) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 688204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 936838889090973732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801155093) (lf 3277145) (lf 7010555469509138186272) (lf 46732801155093)) (node (lf 34637770711055) (lf 774706003366477854) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1080989262411497548) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 1022431477373730878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805797013) (lf 3539327) (lf 7674701315354766327856) (lf 10805797013)) (node (lf 29140480991253) (lf 8486529181489698734110) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 1144031961553010774) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 7010609501709550452748) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1153035863346249742) (lf 1630343)) (node (lf 1351717) (lf 688133) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 98961684267060) (lf 1548349) (lf 1548349)) (node (lf 9003056068993060733092) (lf 1022431474689376278) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113810124955787) (lf 3522869) (lf 1153025968278323222) (lf 113810124955787)) (node (lf 3959775267) (lf 139647037456468) (lf 3959775267) (lf 3959775267)) (node (lf 127008023109831) (lf 13825441870) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 1044959919260631078) (lf 1941707) (lf 1941707))) (node (node (lf 10268893331) (lf 3457381) (lf 7305793446681575456800) (lf 10268893331)) (node (lf 131404458745999) (lf 837756397747126302) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416623758) (lf 9150548944137946316878) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347121) (lf 1044959922079203408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684796045) (lf 1035914784640122910) (lf 1153024871048380472) (lf 12684796045)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 1022395190134030348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 8559955861018387841038) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646727) (lf 3211535) (lf 1153009475469443092) (lf 1646727)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 1022435873004388378) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3490115) (lf 7231916395095520575514) (lf 5436088337)) (node (lf 26941055082509) (lf 126450683035655) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 139652339056726) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 1044959919931719728) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410069) (lf 3285391) (lf 7231952429390097743908) (lf 3825410069)) (node (lf 11216124826914795094032) (lf 10604216350) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595473) (lf 1144027563506499662) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 1152999579327774732) (lf 974931) (lf 974931))) (node (node (lf 17044242358287) (lf 94566926090284) (lf 7674737355146901635140) (lf 17044242358287)) (node (lf 16577405095) (lf 810743596478529582) (lf 16577405095) (lf 16577405095)) (node (lf 6107619407) (lf 1022435872064864268) (lf 6107619407) (lf 6107619407)) (node (lf 141303956283609) (lf 6936669404126758780942) (lf 141303956283609) (lf 141303956283609)))))) (node (node (node (node (node (lf 286725) (lf 141303956185273) (lf 1153006176531857422) (lf 286725)) (node (lf 4228112411) (lf 94566926483500) (lf 8560262135479863541828) (lf 4228112411)) (node (lf 16577454247) (lf 113261375242286) (lf 16577454247) (lf 16577454247)) (node (lf 8523571231) (lf 1022399588314824718) (lf 8523571231) (lf 8523571231))) (node (node (lf 1253521) (lf 3178773) (lf 7674638249566820237332) (lf 1253521)) (node (lf 8412526040113757855876) (lf 1089660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500754985) (lf 1022408385615937568) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940559) (lf 3293509) (lf 6936804518712649908250) (lf 14026940559)) (node (lf 90673421238057828838834188) (lf 8926494810) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 1015898) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 846777891659677752) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 3482023) (lf 1153024869706203172) (lf 10268893333)) (node (lf 132503030849705) (lf 1116979577060163614) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 1117010363385823316) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 6936642381429482881036) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597573) (lf 1711436586065756268) (lf 7305658328797149446158) (lf 1597573)) (node (lf 855771900802187414) (lf 12080021511) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 17248690337) (lf 140752723230734) (lf 17248690337) (lf 17248690337))) (node (node (lf 10403029131) (lf 3178785) (lf 6936669408524805292054) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 125351037075463) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 963872580610719802) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 140752723378208) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3293521) (lf 6936714450018637217824) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 1144046255808168048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 17046683772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1022431477239513148) (lf 16175194343) (lf 16175194343))) (node (node (lf 10404368998033136959498) (lf 3416479) (lf 6936804530807277813808) (lf 10404368998033136959498)) (node (lf 12550840499) (lf 8412679154799943008286) (lf 12550840499) (lf 12550840499)) (node (lf 7986683991) (lf 1035945568885227606) (lf 7986683991) (lf 7986683991)) (node (lf 9224480056518695862450) (lf 7674584201973245181964) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1155205) (lf 141304358969585) (lf 8560136005003482988558) (lf 1155205)) (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665754) (lf 12080218164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 1044959918052671508) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11611021453) (lf 3440941) (lf 6936723451720333836310) (lf 11611021453)) (node (lf 11879653541) (lf 113258624155726) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 16107044940) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 140754334023716) (lf 893003) (lf 893003))) (node (node (lf 10268876947) (lf 3473755) (lf 1153018272367902752) (lf 10268876947)) (node (lf 105015240155307) (lf 783713202621235230) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300615) (lf 1144040757645852748) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 1022431477776384068) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12684845205) (lf 10604306462) (lf 8560172052492199690288) (lf 12684845205)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004270019068054) (lf 139646433460314) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523817079) (lf 1153030365653811212) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335877) (lf 3227913) (lf 6936651393026784149524) (lf 335877)) (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (node (lf 1423205656064114732) (lf 1116991671688134708) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 108203214782563847118798918) (lf 1130491477735243802) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581174406) (lf 3309881) (lf 1153035863883120662) (lf 7600842271574581174406)) (node (lf 11611234443) (lf 1035945570965700694) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 15435874388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1022420481317765168) (lf 1958059) (lf 1958059))) (node (node (lf 10671546515) (lf 3457383) (lf 7969930276531855818784) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 9150422816960100646942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434513) (lf 1080977167783510094) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419117745) (lf 140754334449752) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302559) (lf 1116979577932939294) (lf 1153025970828460092) (lf 1302559)) (node (lf 9002857885867424759972) (lf 11543740460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 1022407284762116108) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 6789077437138304417806) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286727) (lf 9445854497302812360888) (lf 6936696425724523053070) (lf 286727)) (node (lf 4228112399) (lf 927837189810274350) (lf 1153049061244076102) (lf 4228112399)) (node (lf 1107989974287270054) (lf 125356003328046) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8523472927) (lf 1022408384407977998) (lf 8523472927) (lf 8523472927))) (node (node (lf 1646745) (lf 3293461) (lf 7969822183543728963604) (lf 1646745)) (node (lf 88859811084653856798556166) (lf 17046741118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 125356808634426) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738633) (lf 846764697520144416) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3227975) (lf 7231979445490303877146) (lf 11879587985)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 136354743648356) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1022431476971077688) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780629) (lf 3473779) (lf 1153029267752779812) (lf 10805780629)) (node (lf 797232803100295312) (lf 927828390697353246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586579) (lf 8322236500) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 5903633720499123699724) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 14020088513050675347516) (lf 7231916388498450808846) (lf 1597575)) (node (lf 1318945) (lf 927840488345157684) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 1144009971320127534) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3326241) (lf 8559982887014198624278) (lf 11476787339)) (node (lf 3825541159) (lf 113255335444487) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 963872583160873018) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 1022418281489170468) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 3473749) (lf 6789149504627947126816) (lf 12013723795)) (node (lf 26941189349415) (lf 139646903238780) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386436) (lf 1026938369496236108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 1044959920737026108) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579283) (lf 3539325) (lf 7010609521500759752752) (lf 10671579283)) (node (lf 1466531) (lf 963857189998084126) (lf 1466531) (lf 1466531)) (node (lf 7986667591) (lf 1144031961552732246) (lf 7986667591) (lf 7986667591)) (node (lf 8121131093) (lf 7305703363693911605260) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 122887) (lf 141304291852528) (lf 7969849201842958352398) (lf 122887)) (node (lf 2886000675) (lf 1144016568860000314) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 12080332852) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644037) (lf 1022405086409916438) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81604190059559036492267526) (lf 3457327) (lf 7305703369191469744150) (lf 81604190059559036492267526)) (node (lf 15637815465) (lf 1144027564110495822) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 13825114190) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 1130506871703568422) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3244383) (lf 7969822190140798730272) (lf 810731505810817156)) (node (lf 131403519221927) (lf 7600869293167915466782) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 963883575726997582) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 140754334285892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1548443) (lf 86870344761374) (lf 1153030368069730352) (lf 1548443)) (node (lf 93091568025198314593222676) (lf 102266124582956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 9372026978707803340900) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 5534689832924518449166) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335897) (lf 3178765) (lf 6125039689778361270292) (lf 335897)) (node (lf 99517145063587) (lf 1106010) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685058221) (lf 963869284625989684) (lf 12685058221) (lf 12685058221)) (node (lf 135805324288199) (lf 846761398985261082) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731791) (lf 3440955) (lf 6936696432321592819738) (lf 2214731791)) (node (lf 12550758563) (lf 117656804884566) (lf 12550758563) (lf 12550758563)) (node (lf 5973286983) (lf 17046683732) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 936845486160740400) (lf 2056363) (lf 2056363))) (node (node (lf 7895918115861830975622) (lf 3260777) (lf 1153049058693939232) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 10603888670) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 8486529207877977800782) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107209818288) (lf 5682236762817187397644) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214846491) (lf 1144001175697211422) (lf 1153030368875036732) (lf 2214846491)) (node (lf 9002857885867424645268) (lf 1144008871808499756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 846753702403866636) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 7674521152677973508110) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548875) (lf 9445854496202495295672) (lf 7969714093854136991758) (lf 548875)) (node (lf 105014166282391) (lf 95663551791109) (lf 105014166282391) (lf 105014166282391)) (node (lf 1107989973884518550) (lf 11677958190) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2105561) (lf 1022420479036063758) (lf 2105561) (lf 2105561))) (node (node (lf 1006739467) (lf 3227927) (lf 7674692292762348781588) (lf 1006739467)) (node (lf 11342766243) (lf 113258757996620) (lf 11342766243) (lf 11342766243)) (node (lf 97322144410151951708749891) (lf 12483264570) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108807751488355205487591464) (lf 1130507970812559392) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1204243) (lf 3375437) (lf 7305793443383040573466) (lf 1204243)) (node (lf 103915728511117) (lf 1144039658738401380) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 136354877866086) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 140754334187576) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 3408249) (lf 8560081975002093977638) (lf 14563942553)) (node (lf 1080961229026295952) (lf 9150512888952648220702) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 1144039658134208596) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 6493947545257412608012) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 8523735103) (lf 1153018271159943182) (lf 1335443)) (node (lf 158331889238032) (lf 1035926879402246196) (lf 158331889238032) (lf 158331889238032)) (node (lf 34638710399027) (lf 1080959575597465646) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892579) (lf 846758100450377748) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 6789122477532624715798) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 113258623877198) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 9371972912422530613306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052579048063176) (lf 1022424878559035428) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3178841) (lf 8560036935707285307424) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 94568603549726) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 136347495645260) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 140754334220348) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627467) (lf 3441023) (lf 7969840213335401267248) (lf 12550627467)) (node (lf 1482805) (lf 1116979577060278302) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9371972927815693402198) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 6936804511016068513804) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1171591) (lf 3260675) (lf 1153029266276384782) (lf 1171591)) (node (lf 11476967587) (lf 622599) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150619963546) (lf 136351522422836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 1022420479572934678) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113810124972175) (lf 3309873) (lf 6936804516513626652694) (lf 113810124972175)) (node (lf 3020251171) (lf 136348368306260) (lf 3020251171) (lf 3020251171)) (node (lf 118211393151171) (lf 126457662455886) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 936839988602601510) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3375461) (lf 1153024869437767712) (lf 10256777027746147745798)) (node (lf 96218744414351) (lf 102265185058846) (lf 96218744414351) (lf 96218744414351)) (node (lf 936862535504150670) (lf 8412679181188222074958) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856721) (lf 140752723689542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894349) (lf 86870479028254) (lf 1153040263674527792) (lf 12684894349)) (node (lf 103916265447589) (lf 11543347244) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865737) (lf 1144050653250683000) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 6936642382528994508814) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1187975) (lf 3293453) (lf 7010483405318030360596) (lf 1187975)) (node (lf 99517413531813) (lf 15436128358) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705583) (lf 8855464075059188760628) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 1022424877887946778) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3350935) (lf 1153009475872096282) (lf 3288473613)) (node (lf 24741897609229) (lf 125353251864666) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 131955757547606) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 972874283179769904) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410071) (lf 3391851) (lf 7674638258362913259556) (lf 3825410071)) (node (lf 11215841098488869093392) (lf 126454441230366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595529) (lf 1035941172315209806) (lf 132505178595529) (lf 132505178595529)) (node (lf 958563) (lf 6936615359831718608908) (lf 958563) (lf 958563))) (node (node (lf 34636831121423) (lf 810742494416699399) (lf 1153049060572987452) (lf 34636831121423)) (node (lf 12819308695) (lf 94566322225196) (lf 12819308695) (lf 12819308695)) (node (lf 6107586635) (lf 1130511268005314572) (lf 6107586635) (lf 6107586635)) (node (lf 141303956299993) (lf 6051225688587089690638) (lf 141303956299993) (lf 141303956299993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007707) (lf 1153011674090078222) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 1116988374160179246) (lf 105014032031887) (lf 105014032031887)) (node (lf 1405189058262892568) (lf 95665833738286) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 2105505) (lf 936826794463068174) (lf 2105505) (lf 2105505))) (node (node (lf 1812062219) (lf 3162395) (lf 1153035863748902932) (lf 1812062219)) (node (lf 11745419427) (lf 6040420357) (lf 11745419427) (lf 11745419427)) (node (lf 13624729795) (lf 7896134307331279798330) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803303) (lf 972865487086747680) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 3178833) (lf 1153040262198132762) (lf 5570207763)) (node (lf 130303739076749) (lf 1144040757645852679) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 16107143280) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 891816086956720188) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 3187075) (lf 7969840207837843128358) (lf 50031738740763)) (node (lf 3959840803) (lf 86867459080222) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486509076) (lf 1144040757645852756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056371) (lf 6789122472035066576908) (lf 2056371) (lf 2056371)))) (node (node (node (lf 106501) (lf 9445881521099734106302) (lf 8560117990604973473806) (lf 106501)) (node (lf 10805829777) (lf 1144013269854748679) (lf 10805829777) (lf 10805829777)) (node (lf 34638576115739) (lf 9150620984139798331438) (lf 34638576115739) (lf 34638576115739)) (node (lf 59930430971941) (lf 1130511268542185492) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 1035941172919189582) (lf 11342766245) (lf 11342766245)) (node (lf 125357547602052) (lf 14362001484) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579047833768) (lf 1022431475628900388) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182836929063844724740) (lf 3342681) (lf 7231916398394055458848) (lf 10182836929063844724740)) (node (lf 91277957943850287122169894) (lf 8412490003615593103390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449747535) (lf 1117018059967332428) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 1022435875420307518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805797005) (lf 783713205641134110) (lf 7969849220534656024624) (lf 10805797005)) (node (lf 33538930286629) (lf 9150611968144450551838) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 125352647884890) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 8560136003903971360780) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 139271) (lf 3514795) (lf 1153040261392826382) (lf 139271)) (node (lf 29140078338083) (lf 1089620) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504365) (lf 1144013269854945332) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 1022435872735952918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113811198828687) (lf 3178809) (lf 7305793441184017317910) (lf 113811198828687)) (node (lf 3959775243) (lf 117656670388310) (lf 3959775243) (lf 3959775243)) (node (lf 7896134315035445444742) (lf 139651802185806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 140752723427366) (lf 1941675) (lf 1941675))) (node (node (lf 118207768879251) (lf 3506533) (lf 7674728328156437577760) (lf 118207768879251)) (node (lf 7010555477762724118670) (lf 7896044219945569435678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 963883578277150798) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057660081) (lf 140752723771472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220749) (lf 1035914784774340638) (lf 1153025970560024632) (lf 1220749)) (node (lf 134702591025301) (lf 11543461932) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495457816) (lf 1022398488668962828) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2089207) (lf 1153002877996924942) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1187973) (lf 3244303) (lf 7674584206371291693076) (lf 1187973)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 9150620987438333214772) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243941) (lf 1044959918455324698) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3178821) (lf 7305703371390492999706) (lf 5436219409)) (node (lf 33538393350157) (lf 131950321729626) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 15301640282) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 140749300326448) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 3375473) (lf 7674674287159932289060) (lf 5972893717)) (node (lf 11216124826914660876304) (lf 139648580960286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 117653784674388) (lf 16174948553) (lf 16174948553)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899))) (node (node (lf 34636696870935) (lf 927836090164428844) (lf 8560181070686570725444) (lf 34636696870935)) (node (lf 16577405079) (lf 8412526041208705155118) (lf 16577405079) (lf 16577405079)) (node (lf 8523571287) (lf 1044959917515800588) (lf 8523571287) (lf 8523571287)) (node (lf 136905641238745) (lf 7010456380421731205134) (lf 136905641238745) (lf 136905641238745)))))) (node (node (node (node (node (lf 548869) (lf 141303956054201) (lf 6125039686479826386958) (lf 548869)) (node (lf 34636696838159) (lf 11678031918) (lf 1153040265016705092) (lf 34636696838159)) (node (lf 16577454231) (lf 11677630510) (lf 16577454231) (lf 16577454231)) (node (lf 8523538511) (lf 1022401787338113038) (lf 8523538511) (lf 8523538511))) (node (node (lf 1384593) (lf 3195157) (lf 7969786154746709934100) (lf 1384593)) (node (lf 1368103) (lf 1015815) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 12482936890) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642341) (lf 792721501991600160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 3342661) (lf 1153022670011826202) (lf 10805715085)) (node (lf 97318390292645) (lf 9060712538) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 17046683738) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1022420481854636088) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 3359091) (lf 7674701308757696561188) (lf 10805780631)) (node (lf 132503030849681) (lf 1144001175227039774) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 117656066375764) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 7674593210272011567118) (lf 1138823)) (node (lf 855771900802187406) (lf 12080701492) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 140751985574048) (lf 140754333843470) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 11476770955) (lf 3211553) (lf 7010456384819777716246) (lf 11476770955)) (node (lf 1384489) (lf 139646903238732) (lf 1384489) (lf 1384489)) (node (lf 46734412128323) (lf 1144016568389894202) (lf 46734412128323) (lf 46734412128323)) (node (lf 136905372803301) (lf 140754333990944) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3342673) (lf 7231862355198526914592) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 1144050653720461432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 113255738097740) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 972880880249536572) (lf 17114734831) (lf 17114734831))) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 7674674293757002055728) (lf 10404369013426501148690)) (node (lf 12148170915) (lf 8486466131094915432478) (lf 12148170915) (lf 12148170915)) (node (lf 5973401623) (lf 1080981565830021206) (lf 5973401623) (lf 5973401623)) (node (lf 2007157) (lf 1153011673955860492) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1153024868229808142) (lf 1220741)) (node (lf 2617548835) (lf 102263507484730) (lf 2617548835) (lf 2617548835)) (node (lf 94905178115550791936065562) (lf 113261777895476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 140752723279892) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3457325) (lf 7305658333195195957270) (lf 774698310208405636)) (node (lf 12416524453) (lf 113258758373454) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 16643981388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1022413883576811558) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 3490139) (lf 6936804522011184791584) (lf 99516071190675)) (node (lf 97318524510351) (lf 8412499010814847860766) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 1117024657037197388) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 1022435875822960708) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269909) (lf 86870478913566) (lf 1153029268558086192) (lf 1269909)) (node (lf 93091568025198314593337380) (lf 8486285994806401679404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 9150621013826612281444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 1153035863212032012) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 204817) (lf 3260681) (lf 7969669061156398088212) (lf 204817)) (node (lf 88253503491431971867082756) (lf 737285) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 98964368687156) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 1022407285701640218) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600842271574514024582) (lf 3326265) (lf 1153049058022850582) (lf 7600842271574514024582)) (node (lf 11745452195) (lf 1080981567239487574) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 846773495223779376) (lf 1859787) (lf 1859787))) (node (node (lf 118208171532435) (lf 3178857) (lf 8560226086891635212320) (lf 118208171532435)) (node (lf 8781505959233624260750) (lf 837756400431480862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 1117005965339344974) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107210014928) (lf 140753059471464) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18144022454295) (lf 1116979577059786759) (lf 7674728343549600366652) (lf 18144022454295)) (node (lf 9002857885867424759956) (lf 139649520484396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 1022408384273760268) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295513) (lf 6936651389728249266190) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 548871) (lf 9445854497302812229816) (lf 7010483402019495477262) (lf 548871)) (node (lf 88521357615255) (lf 963865983540641797) (lf 8560262142076933308496) (lf 88521357615255)) (node (lf 1107989974287270038) (lf 126455514972206) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1576309353374924830) (lf 1022413881966198798) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 1646761) (lf 3326229) (lf 8560117993903508357140) (lf 1646761)) (node (lf 10847144904496058220550) (lf 17046683655) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1144019321196232862) (lf 126456320278586) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 1022420480244023328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3260743) (lf 7674701303260138422298) (lf 14027071633)) (node (lf 103915728511141) (lf 1035953267681312868) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 15301836900) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 1022435875017654328) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3506547) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 1080961229026328744) (lf 8412643126002923978782) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 1035953265466703956) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 6493929530858903093260) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 1711436585663037500) (lf 7305703364793423233038) (lf 1204363)) (node (lf 1297054836638023696) (lf 98961684070407) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 136901614280857) (lf 963865986091106350) (lf 136901614280857) (lf 136901614280857)) (node (lf 811075) (lf 1022408384810631188) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3178789) (lf 1153006177068728342) (lf 13624270987)) (node (lf 7046766631) (lf 113258758045774) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 1080966172667232314) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899561) (lf 846766896543399972) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 3490133) (lf 7231871362397781671968) (lf 14161207443)) (node (lf 34637904994347) (lf 139646433460231) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249124497688531386380) (lf 1035945568885194828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911055) (lf 1130531062436134972) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 3359103) (lf 7231970450385677025328) (lf 10671579275)) (node (lf 1466515) (lf 9371909846634584522782) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 8486529212276024311894) (lf 5839052823) (lf 5839052823)) (node (lf 8121131061) (lf 7674638245168773726220) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 188423) (lf 3162371) (lf 1153025967741452302) (lf 188423)) (node (lf 3422871587) (lf 1144016568994218042) (lf 3422871587) (lf 3422871587)) (node (lf 105015911211163) (lf 125356405981236) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705812644005) (lf 1022408384944848918) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81605370651179753903570950) (lf 3211569) (lf 7674638250666331865110) (lf 81605370651179753903570950)) (node (lf 15637881001) (lf 117656804573268) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821735768159698950) (lf 117661569302606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811051) (lf 1022421580158320678) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 3318163) (lf 8560118000500578123808) (lf 1237015)) (node (lf 105015240155279) (lf 8412526032412612132894) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 1117005965339295822) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363505) (lf 1022431477910601798) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805747853) (lf 86870478979102) (lf 7969930285327948841008) (lf 10805747853)) (node (lf 101716973740197) (lf 7600896322462261133356) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1144039658134405220) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 5682263785514463297550) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598041) (lf 3195149) (lf 6493974571253223391252) (lf 598041)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916332548268) (lf 9371909858729212428340) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805324288167) (lf 1022420479841370138) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3473723) (lf 7010483408616565243930) (lf 3288473615)) (node (lf 12550758539) (lf 1144031962022789206) (lf 12550758539) (lf 12550758539)) (node (lf 7047028807) (lf 14362034262) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 3309929) (lf 7674593222366639472676) (lf 1253401)) (node (lf 62125695688721) (lf 117658348077086) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226540187664) (lf 9150611994532729618510) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464106941382832) (lf 5903597691702104670220) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 18144022421519) (lf 1144001175226662919) (lf 8560226102284798001212) (lf 18144022421519)) (node (lf 12819308723) (lf 963864884297777196) (lf 12819308723) (lf 12819308723)) (node (lf 16711885001) (lf 1022420478901846028) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 8559964868217642598414) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 286739) (lf 2056315) (lf 8560009904213916385294) (lf 286739)) (node (lf 105014166282383) (lf 95663551791111) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 1777825) (lf 1022421578547707918) (lf 1777825) (lf 1777825))) (node (node (lf 1812045835) (lf 3277079) (lf 7969840197942238478356) (lf 1812045835)) (node (lf 11745435815) (lf 8926167116) (lf 11745435815) (lf 11745435815)) (node (lf 13356277955) (lf 139650460008506) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205353373736) (lf 1022424878290599968) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1543675923) (lf 3457357) (lf 1153029267081691162) (lf 1543675923)) (node (lf 130304812916909) (lf 126452897906790) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107537483) (lf 15436054630) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 855787289937690684) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 3424633) (lf 1153018272770555942) (lf 14564139161)) (node (lf 1080961228892078224) (lf 927828392979054622) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623812) (lf 1080990361923141716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597587) (lf 14093884496544902529086) (lf 6936804512115580141582) (lf 1597587)) (node (lf 1297054836638023696) (lf 1116991671687872519) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638710399003) (lf 95665833852974) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 1022420479438716948) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3309861) (lf 6936696430122569564182) (lf 1155085)) (node (lf 3825606697) (lf 113258758094926) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 9372062984415078187066) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9150666052579048063144) (lf 1130511269615927332) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3211609) (lf 1153012774809681952) (lf 1220629)) (node (lf 34637904994319) (lf 774706002426953758) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139655) (lf 8322236492) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1022424880303865918) (lf 16040714415) (lf 16040714415))) (node (node (lf 102815008776331) (lf 3473791) (lf 8560136023695180660784) (lf 102815008776331)) (node (lf 31339638579221) (lf 86869740830750) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 9372026971011221946454) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 7674674273965792755724) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1237127) (lf 3293443) (lf 8560181040999756775438) (lf 1237127)) (node (lf 12013838499) (lf 13825515598) (lf 12013838499) (lf 12013838499)) (node (lf 9224218816401005428890) (lf 12080611380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 1022424877619511318) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113811198713999) (lf 3195187) (lf 7010609507207108591638) (lf 113811198713999)) (node (lf 3959791659) (lf 136347495596039) (lf 3959791659) (lf 3959791659)) (node (lf 127007486173379) (lf 131955220676686) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 10256777031044749778950) (lf 3391845) (lf 7969849211738563002400) (lf 10256777031044749778950)) (node (lf 105015105872015) (lf 837756397210255390) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 8486466157483194499150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856689) (lf 140754334302278) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319053) (lf 1026907585385365534) (lf 1153049059767681072) (lf 1319053)) (node (lf 134702859493557) (lf 113261241024556) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865689) (lf 138001326563388) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040055) (lf 7010429358823966933006) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1253511) (lf 3326221) (lf 7674566191972782178324) (lf 1253511)) (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 9150611980239078457396) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076843046387410583718) (lf 1022425977399590938) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3547567) (lf 1153012774407028762) (lf 5435957261)) (node (lf 33538124898317) (lf 125353386082394) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973352521) (lf 136353804124246) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 1022435874480783408) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893719) (lf 3457387) (lf 8560081973902582349860) (lf 5972893719)) (node (lf 91882494582086001678942224) (lf 131951999451166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948559) (lf 9371981930616901648462) (lf 16174948559) (lf 16174948559)) (node (lf 958515) (lf 7305550241306580729868) (lf 958515) (lf 958515))) (node (node (lf 2214846479) (lf 11543814188) (lf 1153030369009254462) (lf 2214846479)) (node (lf 16577454265) (lf 98967723868206) (lf 16577454265) (lf 16577454265)) (node (lf 6107521051) (lf 1022425976460066828) (lf 6107521051) (lf 6107521051)) (node (lf 136905775456473) (lf 6125012664882062114830) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138821) (lf 1007675) (lf 6494001589552452780046) (lf 1138821)) (node (lf 105014031999119) (lf 1144009971790233646) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511308765289616048152) (lf 7896134300734210031662) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248755921) (lf 1022431474152505358) (lf 17248755921) (lf 17248755921))) (node (node (lf 2885902347) (lf 3195163) (lf 1153049057888632852) (lf 2885902347)) (node (lf 127005338427555) (lf 8926216268) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 8855364999165921312826) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 1022435873407041568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812127763) (lf 3211601) (lf 1153049058291286042) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 131950321827952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 139654083887216) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 1022425979681292348) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707987) (lf 3219847) (lf 8560136018197622521894) (lf 50031738707987)) (node (lf 3959840787) (lf 86869740781598) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1117024657037197396) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7674566187574735667212) (lf 1859795) (lf 1859795)))) (node (node (node (lf 172037) (lf 1153061709118619838) (lf 1153022669206519822) (lf 172037)) (node (lf 1319071) (lf 1144013270459334708) (lf 1319071) (lf 1319071)) (node (lf 34638576050203) (lf 1035923580129165358) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 936830092997951508) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797121270329483268) (lf 3227943) (lf 8560009908611962896406) (lf 9887797121270329483268)) (node (lf 11879653543) (lf 1080977169192976462) (lf 11879653543) (lf 11879653543)) (node (lf 125357748953220) (lf 737356) (lf 125357748953220) (lf 125357748953220)) (node (lf 9150666052578913616040) (lf 1022435873675477028) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981044251920580612) (lf 3359067) (lf 7305703374689027883040) (lf 10182981044251920580612)) (node (lf 91277957943850287122169870) (lf 774706005648179230) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465167) (lf 1080990361923141708) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510992464) (lf 1044959920871243838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894363) (lf 10603446277) (lf 1153025970023153712) (lf 12684894363)) (node (lf 33538930286613) (lf 9371972897029367824414) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1117019159478976602) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 1153024868095590412) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 204807) (lf 3383707) (lf 1153049057485979662) (lf 204807)) (node (lf 55528894275619) (lf 688135) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 8486430114392524308532) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3211577) (lf 1153029266813255702) (lf 6420178585566483398790)) (node (lf 11745468587) (lf 117656804606038) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 14362001492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 140754334040102) (lf 1958115) (lf 1958115))) (node (node (lf 10671562903) (lf 3359079) (lf 1153029267484344352) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 837756398149779486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 140754334384208) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1548437) (lf 1080950780913909790) (lf 7231979464182001549372) (lf 1548437)) (node (lf 134702859460757) (lf 125355869110316) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048106303450790821912) (lf 1022399588180606988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 5682272792713718054926) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253509) (lf 3260687) (lf 6936723450620822208532) (lf 1253509)) (node (lf 8412490009117514285188) (lf 16644087928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 140747823931418) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3195205) (lf 7674638252865355120666) (lf 9731956877)) (node (lf 33538124849165) (lf 131950455947354) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 15435874394) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475609) (lf 3408241) (lf 7231970443788607258660) (lf 3825475609)) (node (lf 97318524526761) (lf 927828389892030494) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948497) (lf 1026938369496236116) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 94566926155820) (lf 1153030369411907652) (lf 2080595991)) (node (lf 12819259543) (lf 102266258800686) (lf 12819259543) (lf 12819259543)) (node (lf 6107619359) (lf 140752723214348) (lf 6107619359) (lf 6107619359)) (node (lf 136905641238713) (lf 7674539167076483022862) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 90119) (lf 136904835801273) (lf 6493974567954688507918) (lf 90119)) (node (lf 2080563215) (lf 11677319175) (lf 8560226107782356140102) (lf 2080563215)) (node (lf 16577257623) (lf 117659421818926) (lf 16577257623) (lf 16577257623)) (node (lf 5839118367) (lf 1022405085873045518) (lf 5839118367) (lf 5839118367))) (node (node (lf 1646737) (lf 3227925) (lf 1153018271562596372) (lf 1646737)) (node (lf 56628003282983) (lf 1106044) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114325167) (lf 117660227125306) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 1022413883174158368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456909) (lf 3162439) (lf 7010609509406131847194) (lf 11879456909)) (node (lf 103915728511147) (lf 139646903238746) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 126459138850916) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 1022424879901212728) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393367) (lf 3391859) (lf 1153025969217847332) (lf 12416393367)) (node (lf 132503030833321) (lf 927828390294700062) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 1144031961552699476) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 7674512144379207122956) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204359) (lf 1711436586065756220) (lf 1153012773601722382) (lf 1204359)) (node (lf 855771900802154638) (lf 98964972601396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16711622837) (lf 927837189072076846) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 1022401787740766228) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3244321) (lf 7231817313704694988822) (lf 13624254603)) (node (lf 2751782949) (lf 139647037456460) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 963872580879171642) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789388489) (lf 1022408385884373028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3375445) (lf 7674584212968361459744) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 1144050653250650119) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1026933971449659468) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 1022435875286089788) (lf 16175194319) (lf 16175194319))) (node (node (lf 10404369013426501148682) (lf 3473789) (lf 8560118009296671146032) (lf 10404369013426501148682)) (node (lf 12148170899) (lf 8855401012569777553438) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1117010363385856086) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 7674593209172499939340) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1351813) (lf 17249067249) (lf 7231979438893234110478) (lf 1351813)) (node (lf 2885984291) (lf 102263507550266) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124557991190806554) (lf 12080283700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132933) (lf 140754333892628) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1171471) (lf 3522861) (lf 6936768487716607623190) (lf 1171471)) (node (lf 15637749925) (lf 1144027563976278094) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 1015884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 1022418281623388198) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 3539291) (lf 7010591498306157215776) (lf 12147925139)) (node (lf 105015240155303) (lf 6862999530218191224862) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 1144046255204073548) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363561) (lf 1044959921273897028) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12684845197) (lf 927828393583034398) (lf 7674737344151785357360) (lf 12684845197)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270018969750) (lf 1035953266943115364) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 1153040261258608652) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 335889) (lf 3293449) (lf 1153003977911222292) (lf 335889)) (node (lf 88255274378863047984037892) (lf 1089626) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685107381) (lf 1144013269855010868) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 1022408385213284378) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3359035) (lf 6493974574551758274586) (lf 1187857)) (node (lf 12550791339) (lf 1117010364258517078) (lf 12550791339) (lf 12550791339)) (node (lf 4899528773) (lf 16643981396) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 1130506872374657072) (lf 1859755) (lf 1859755))) (node (node (lf 14429642899) (lf 3211625) (lf 1153035864554209312) (lf 14429642899)) (node (lf 1450033) (lf 10603823134) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 113258019897422) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014896) (lf 140754334580840) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 18144022454287) (lf 1116979578067157022) (lf 8560172059089269456956) (lf 18144022454287)) (node (lf 9002839869819446395028) (lf 94564040409132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1022413881831981068) (lf 14564384921) (lf 14564384921)) (node (lf 66528440164409) (lf 7010438366023221690382) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 155659) (lf 9187586568371679461560) (lf 7305631307199385174030) (lf 155659)) (node (lf 88521357615247) (lf 963865983540641799) (lf 1153040265822011472) (lf 88521357615247)) (node (lf 1107986675349635222) (lf 131953073193006) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1576329144584224798) (lf 1022418280012775438) (lf 1576329144584224798) (lf 1576329144584224798))) (node (node (lf 7379454317793767374980) (lf 3162391) (lf 1153022669609173012) (lf 7379454317793767374980)) (node (lf 10847144907794660253702) (lf 17046757502) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 131953878499386) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 1130506871300915232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202705) (lf 3293511) (lf 7969849208440028119066) (lf 14027202705)) (node (lf 97318390243469) (lf 1117018059967332359) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 139653278580836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 3252619) (lf 6936768496512700645414) (lf 14563877013)) (node (lf 8855234388183685070992) (lf 8486430102297896402974) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 1080989262411497556) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 1153003977374351372) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 2089087) (lf 7674638246268285353998) (lf 1335435)) (node (lf 1297054836638023696) (lf 963869285364187188) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1116994424494424216) (lf 1026916379263713326) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811043) (lf 1022413882368851988) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3195173) (lf 6125039690877872898070) (lf 11476885643)) (node (lf 3288670245) (lf 963883578881130574) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 1116994970223067194) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803273) (lf 1022420480512458788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 3539285) (lf 7305658338692754096160) (lf 12013756563)) (node (lf 26941189349391) (lf 6641602572536254922782) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124496039062568972) (lf 126450683035724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 140750105632828) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550660251) (lf 3383707) (lf 7305757426680649449520) (lf 12550660251)) (node (lf 12550824099) (lf 1026907583170691102) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 9150611998930776129622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 7969786150348663422988) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 319495) (lf 3195139) (lf 7305793436785970806798) (lf 319495)) (node (lf 3422904355) (lf 622597) (lf 3422904355) (lf 3422904355)) (node (lf 9224227824150620029098) (lf 126455917625396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 1022413882503069718) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590043142) (lf 3244337) (lf 7969786155846221561878) (lf 81605370723245044590043142)) (node (lf 1400875) (lf 8926216276) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 13825163342) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 1022424878693253158) (lf 614443) (lf 614443))) (node (node (lf 10256524826167014998022) (lf 3342687) (lf 1153022670414479392) (lf 10256524826167014998022)) (node (lf 131404458762415) (lf 810734802667208734) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532684431) (lf 113258019848270) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 1022435875957178438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684894357) (lf 963857190736281630) (lf 8560226095687728234544) (lf 12684894357)) (node (lf 101716973740181) (lf 7896044227642150830124) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 1144040757646032998) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114800375) (lf 5903624714399380570126) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 598057) (lf 3244301) (lf 6789122476433113088020) (lf 598057)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 98964368736308) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1022421579353014298) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3522875) (lf 7674566195271317061658) (lf 5435957263)) (node (lf 1417261) (lf 1144031961552699399) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 125358687682646) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 936845487771353136) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 3342697) (lf 6936768495413189017636) (lf 1677910037)) (node (lf 62125695672361) (lf 10603937822) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226405969936) (lf 9371972923417646891086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818463007429755056) (lf 6493893502061884063756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 34636831121431) (lf 1144001175831429150) (lf 1153035866433257532) (lf 34636831121431)) (node (lf 12416606359) (lf 963864886579478572) (lf 12416606359) (lf 12416606359)) (node (lf 16711884953) (lf 1022421578413490188) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 1153003977508569102) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 548883) (lf 1024123) (lf 1153009475066789902) (lf 548883)) (node (lf 87421577519247) (lf 1035923580867362862) (lf 87421577519247) (lf 87421577519247)) (node (lf 66524279119913) (lf 963865983540887598) (lf 66524279119913) (lf 66524279119913)) (node (lf 2105553) (lf 1022424877082640398) (lf 2105553) (lf 2105553))) (node (node (lf 2885787659) (lf 3293463) (lf 1153024868632461332) (lf 2885787659)) (node (lf 127005338443943) (lf 117656670355532) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713411) (lf 1026922976333365306) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 1022425977802244128) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3490125) (lf 1153030366593335322) (lf 1812111379)) (node (lf 130304007577741) (lf 1144040757645852677) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107553867) (lf 139653412798566) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 882808887701962812) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 8560118003799113007142) (lf 7969822190145161576596)) (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1117019159478976596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 6051252709085342334988) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597603) (lf 141304358887615) (lf 7010591488410552565774) (lf 1597603)) (node (lf 158331889188880) (lf 1144013269854748677) (lf 158331889188880) (lf 158331889188880)) (node (lf 33539064487979) (lf 9371972905825460846638) (lf 33539064487979) (lf 33539064487979)) (node (lf 1859747) (lf 1022421578950361108) (lf 1859747) (lf 1859747))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 7010483406417541988374) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 1026933973664432206) (lf 7046832169) (lf 7046832169)) (node (lf 109964384813188) (lf 13825065036) (lf 109964384813188) (lf 109964384813188)) (node (lf 8855486620552901755048) (lf 1022425978070679588) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801122323) (lf 3227993) (lf 6936768493214165762080) (lf 46732801122323)) (node (lf 34637770743823) (lf 774706002963824670) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465223) (lf 1035953265466703948) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 936853182742134846) (lf 1974385) (lf 1974385))) (node (node (lf 837756402512576650) (lf 3506559) (lf 1153024870511509552) (lf 837756402512576650)) (node (lf 33538661834773) (lf 1144001175227154462) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1153022669072302092) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1368199) (lf 3326211) (lf 1153030365788028942) (lf 1368199)) (node (lf 8338730055520019054755) (lf 13825531982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227823600260169882) (lf 139650057355316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 1022425977131155478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 96217938911371) (lf 3424565) (lf 1153024868766679062) (lf 96217938911371)) (node (lf 3959808043) (lf 139646903238740) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 136353267253326) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 1022435873809694758) (lf 2056429) (lf 2056429))) (node (node (lf 87421443301523) (lf 3424613) (lf 1153025968949411872) (lf 87421443301523)) (node (lf 131403384938639) (lf 7600896314765679738910) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416656526) (lf 8855401038958056620110) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419347153) (lf 1022435876628267088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1548449) (lf 1026907585519583262) (lf 7674692312553558081592) (lf 1548449)) (node (lf 101716973625493) (lf 11543412780) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495457864) (lf 127558583541864) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17114783975) (lf 7969660050658608447502) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384583) (lf 3162383) (lf 7969714097152671875092) (lf 1384583)) (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216607263) (lf 9371972909123995729972) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870067985174806694) (lf 1022431474957811738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3359043) (lf 6936768489915630878746) (lf 3288604689)) (node (lf 33538393350181) (lf 126452763508826) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 14362312790) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1130522265537675312) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 3506539) (lf 1153018272636338212) (lf 2214797333)) (node (lf 11216124826914795126800) (lf 136350046027806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448465) (lf 9372062995410194464846) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 7674485122781442850828) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 11543830572) (lf 1153049060707205182) (lf 4228128799)) (node (lf 12416508055) (lf 7896017207143898185774) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388194831515674) (lf 1022431474018287628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775325369) (lf 6789095451536813932558) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1204357) (lf 2089211) (lf 6789149494732342476814) (lf 1204357)) (node (lf 7010483411371519295630) (lf 12080021509) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1405189058262794264) (lf 927837186790375470) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564335777) (lf 1022435872199081998) (lf 14564335777) (lf 14564335777))) (node (node (lf 5033385995) (lf 3244315) (lf 5903651740395191353366) (lf 5033385995)) (node (lf 15503515811) (lf 6040420359) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 9150512904345811009594) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 1044959918857977888) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422773267) (lf 3244369) (lf 6125057710773940551712) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 1144046255673950320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113263322349706) (lf 16644014200) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523735087) (lf 1130512370738184252) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 3375485) (lf 1153024869840420902) (lf 50031738707979)) (node (lf 11289668610479358230546) (lf 1144001175227105310) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 48934106587207) (lf 1144046255204073556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 1153009474932572172) (lf 1859763) (lf 1859763)))) (node (node (node (lf 303109) (lf 1153061709118554302) (lf 7010609502809062080526) (lf 303109)) (node (lf 1319065) (lf 12483338298) (lf 1319065) (lf 1319065)) (node (lf 32439015923739) (lf 102266661453876) (lf 32439015923739) (lf 32439015923739)) (node (lf 64328208785445) (lf 1022431474555158548) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9731940491) (lf 3309863) (lf 1153009475603660822) (lf 9731940491)) (node (lf 12416524455) (lf 1117005966212005966) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 15301640268) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1044959919126413348) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 3391835) (lf 7674638256163890004000) (lf 83418980840614172431630340)) (node (lf 91277957943849737030778894) (lf 95668115193886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 1117019159478976588) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510992432) (lf 140754334236734) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1319067) (lf 10604290078) (lf 7674728336952530599984) (lf 1319067)) (node (lf 31339638464533) (lf 9150620975343705309214) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 136347764326490) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443547829) (lf 7674701295563557027852) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 335879) (lf 3178761) (lf 5903633724897170210836) (lf 335879)) (node (lf 55528357437477) (lf 1106004) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 927840487606960180) (lf 68723570860077) (lf 68723570860077)) (node (lf 65427989127239) (lf 140754333909014) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7600770206283894702214) (lf 3227961) (lf 8560181045397803286550) (lf 7600770206283894702214)) (node (lf 11611234467) (lf 1026938371710943318) (lf 11611234467) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 737364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1022418282294476848) (lf 2056431) (lf 2056431))) (node (node (lf 118208171548823) (lf 3408231) (lf 7674737335355692335136) (lf 118208171548823)) (node (lf 8781442908838841073806) (lf 8412553054010376405022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1026933971449757774) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314353) (lf 1044959922616074328) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1548429) (lf 1080950781048127518) (lf 7674701321951836094524) (lf 1548429)) (node (lf 134702322458773) (lf 126455380754476) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 1022401787203895308) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023655) (lf 5903633721598635327502) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384581) (lf 3293455) (lf 6789194534027151147028) (lf 1384581)) (node (lf 8412526037914533249156) (lf 16644104312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911243935) (lf 1144013269855338548) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498697) (lf 140752723329050) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715087) (lf 3227973) (lf 7969786158045244817434) (lf 10805715087)) (node (lf 59927477723149) (lf 136348368306266) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270279) (lf 16107044954) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 140749300523056) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959257) (lf 3441009) (lf 7674692301558441803812) (lf 5972959257)) (node (lf 97318524526737) (lf 963857187447865374) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080978823360086160) (lf 1035945568885194836) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 34636696870927) (lf 1026915281966759980) (lf 7969930296323065118788) (lf 34636696870927)) (node (lf 12013854871) (lf 8412553062806469427246) (lf 12013854871) (lf 12013854871)) (node (lf 8523571279) (lf 140754333827084) (lf 8523571279) (lf 8523571279)) (node (lf 136905641107641) (lf 7969687072256372719630) (lf 136905641107641) (lf 136905641107641)))))))
set_option maxRecDepth 524288 in
private def p39878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c3c7880b154218a42f946d19ece3b743308f548be71b7c3cb878f24ba19cc164808f00b220845218a770be60e044fb845f261a354a2f9c81f151e1f2438b8a6b1042290c40a8a0908e60b5c2138a2508ba0e6422088ed11d6260c4cb897513121b442f98782885b4c543cb878f0dbe20843c388af085a29c435287670eca194c40586550592043c024808f24ba01643398a87148629dc6a9845f08ba27dc13c8a249aa73cb476586611e3d29c698a86df1aa629c416486b10ecd4c563c786df0f0e1abc3b293038a122022538c42d115e4c5468688211e6629c41c49302a62b10b445786eb0dbe20843b58d0d1e6629c408483232607322c22f8bdc94e329b4538808e9abf04340474d53885a22bc3c7878710161ac43578f331abe354c22e8d0c9abf20846454d538f361e1c62683e51a1a0114375845f14e22f7404783891573030c191442d915e1e6c3c788210f0e2a843528f33085a2034789818f07ca391c1de8c4c885b1a9468686a508592a863c7878710120654405442d885a117464548af8f0e1e3c457880b0d361abc358880d26061b7c98a93170c221dac2f28aa10dd21b7c6a9808f24b2014c5868ae11eaa15542618ab89aa73d7437486df020238942ab853d1aa6357a98bc7870f1e22bc2f7880ca62b4c0c40f8d0e9aa717ec2ff8d52a627493443048af915e201c35793031ec633840ee8e470b263d2c25ec04909792196432813d12f22222942c071250a24e2988c863131e247a987c389011d2a867ae804900863d2c6ff8527154122be981878f0dbe1e1c39b87e30ece1d9440482c9021e14240ca8f67261e0bbc189830d1bfe3b0c01d82b326221a544b3899d115e099c1228edd14da4972988c4ed09e63d547a580590092023a987c821261b109c23648b1931e22c2981c7970dbe20843c386a526061d9c32a830d08d94c2e081808ea613077c1905307832a023a982c5ff1ab54c0e3cb878f0f7a1a9440583d30ca94c063948360a5ff104c2058129030e05aa912c1af08d2489297ec8ef11ea251a498c99712614bee0ca82c925f3043c04752f791ea23ba4b1c98312c54bd626c8670935b26b44738835903220d43bd8440a5e748fc4cf52f18e7e0d9c1ae52ef8dae1b4c2449214a5db130c7a952998c564a62975c2a106bd4ba608080dea5cf130c33146b58d6a4b96164842ea5c7141c047489b9336226a970c8a925bf4a1403852dd914e237e4c788de91c7253447152db8cde1ae296cc15d011d4b5e4ba86d0a5ab1c9441c4c638fb220e24d0c7b118c5216642c89a0a5a7157c3a052d185ce1bba967c0db0aad4b360d792c8927b26bc49e52cb89b2486294ac82107524a52964c821075211ec22852c79042120c42048c9a51a23221c8c2cb07150e361c880850719171e3f08169082517062e387930b814b1639386eea587147428d8038a583206441192a1257f20643e487171069199e3158666a57b18cc39684d90fba19da416c7010f6220b295dc48710754ae616082bb0ca925c631986370545217642e89710da14ade41589458da2267c4d7897090b7216c4a2493f934624fa95ac67b0cc94ace4b089b2a56318d431b8038a55f269c48ac98312294ab639f92ab9342268c4be52a98e224a9e40c8834a54b18c43859128a5471f840b4840ca5434a344d6529f8f4217224b0c99712c14a76168836906754a6e234844e92e725cc36852998986199a94bc6d11286260c4ba529588f6113a949c195085d4a460d78456a51f24f4946c9af133d232e4c188caa5170394071802d010605aa944c12102954a1e20f807111c24a164bc8864a5070eb43d1812d08194a0624a84dc8697015c334834b054549fe02382bb04a209fa1f5c04102f6164c0a043e187c21e341f5527d82ee045c09d823124f722140d3c99d114906960d3800f034949e6078822ca4ef049c09287a280c7019c0318095016d49d61d1844ea4e71f840b552718742103290cc7df243149be27e85470afd49b63ca87a10b7d45a6936916909ee458a936c4f909ea4592935c045031a023a934c25104fa09ec933c7bf07c94996128827ca4c70f941f087bd0f7e0b1c35c526180ae0b7416f82a2a2b70af415d831ea2b3456427484e722b545668af84ef22b144a641082e10ddd447e88f9133054e44a288fc2ad0566447a92fc0430636031292ec057057e023a92dc2b50831496602c8501011d495e8b5873b22cd49561898394a4a706e40de83e8a4a307340e983e8a49f142c401875d0d7549364ce88ae8003004400082650dfe09a2216c42d0d4a3132925c013000e000403884c510be241e4cd8906a4932174923c99f10554916285808ea487490c415899f10ba239c4c284410d9a1e0a921c6c10d8a1e0c2208989132e23aa4bbc9170da2216c4bb52418e6a156a2f4c7d30bd216fa91fc9af11cd48f610b8412a47705a41145239a3ba3ee429391dea44f18a43db86ff244d48de0b485c2a46b18c432952339126263c43d52318fc21e8a917c505101148b63d9870308c22092915c9b111d3268c474522987321102913c2630c8948961708452a44721dc4cd891aa4431b444d88973934625ca90fc7a70e02209290ec49509f61eec25c521b935e26b290cc6330e5e0a8433b52178936138a90ac7db1081484e38787131ad51ad6041808907291ace359808d0d69) (ReplayFast.packedGroup 6 0x1c7c4d6c81713594a463c585b31019491e3d786fb102e491a914c7af0df6209640b88249dbb0b84190442da45210b47618a83009217cc02383b314da27d423082631dba10b41f582e7075211e422781cb08ad23164c188c4a493460c84b83bf23b110b621692299cbe28828c3c7270aea15627aac89b0341209e40b882691870b5c9144307860e1bba216c0490be629b43ea8a83076601ec03f83eb085a0e2c92488c308da011c4fa846104c6460a461c07b00fe0e2c37d86290f660ea47ae8a8b13ea11841318a0514e61c7c16887c91eaa11bc23b89bf25221b8c3b386790c86254c4ab89af132e2574461866506620c027aac0471eaa461a946c7270aea1daa7aac47b1eaa26fa924c69b0e461d9a7aec47d13f93d563018a66885b2a0c37d87d50f66205c1f5842d13fa2a2c5028f5d147e117416b839908e63d524d6c825251a26b248cc98312313d761d482e1253510b6541846f0df61ecc40b8a05085a28fc22e82d707323d5622088e7a492239a7a5c593264916c62d887a29cbf1ef472f49b993724afa216c043008e10b2789c045008e0e8c23383e89dbb11b48c14ec38086011c1c082dd06413ad61808957132e230a752c6e30ed5397e02280470742109c1f34e4784c63aba71dc2a71db137fe99080709be701c499080bc960b1c9c2ba876495a31ca4173847906c910b6170842c952b01ec03f838a93fb1c9441d49f18e4619ca415c7d30bca20222f9c6310be520561d4840a8be71eec3528652885b11a419243eb87d6010c02385f3085a1bac4fe876106421a6c40f8a95102a2c0c59585750bfe2b0a40ac6fd0cf218a440f881510421ebc41589f092b3260c4ac4a95954a2a742ba8a918bfe2a424fecb0507d527c652389fd152a2b5c5688acf08be0b5438b8515256d20ae3d786fb008a010c02380490c5220543cd8787095a19046f98e3b1d6a255c4cb89a51056116417e83c107d227c2582c043009229447ae8f4b0a4e37fa49bc81f10420d3424648858e2e198a431c98f10c601c243bc925045e23cc455486d8ada4c4403846d1967e17ae2398b5287d70fac3c3878f262a17cc35886df26361dac21686d1160a4cd434d86790c7220543cd87370fc63d74752886d100e21dc04785eb0312063c7238edd1eaa13a493c803d1cbe0134789817d1eba03e436f876b126e0bbc1c0888504864cbc76182b1077e4c4e038931304c94cbe3cd878f24fe103a93cc7af0df618a41f383e504b2116432188251ec7255c4cb89a4926f208449b4edd9c8e00f407c879b10421e1c26f8037092a3d2c2778885070209f41f3893788da4cac79948859cbe0134789817d05463b74155928690ef3c4c0be8f5d01f2041c08083851bfe3894049804b110a033443b899b114649e2442c81f1042078c0f9848d1e7d21b67ae87870f1e4cd475280f90fc620347b184f502fe15b448f891d131e267449b886d0bc2177c2ce888509be12547a58041095a164c723926b03b604046ff8e25012602e2442c5a11ea90fae3c3878f262a17cc35886df26361dac58293350d361cdc3f185331eba3a9407c933b101a3d8c0bf83eb09c24ccc080932e87d73d747b184f50a661e643c7859d0bbe24dc49a898f133a247c442856f07d64ccc2e281012503061c04743eb89ba4a040188f4b0a4e37fc08380c503be0c3c0ed8f331d86391c1e083eaa6773d7499d85eb011e040429e8e24a67714cc270933302024c8a99cc34705454cde11a8d530bbd4cd64ba88af10194cc6499888f9336223a991c5ef011d22be0c888ae960b1b7c374805300b21554582880726464ccc99849879346261c3c153339eba3d5429c8e24a6631e6402a80590f1e17145588f630b4e3d52991c0551cbd4c6e2f9931526464c6a995d32b179611745e3532b88be118461f531b8f1e1e1c98d880d0ec21ac4995932f8856023a432c86500e14cb61178b15962a224a995cf631e021e643c786eb0dbe0154029805700b2397c7128edd06be3d542e283330b4e2842992d325027a4ca649a9327933a2212991d315085a17cc368931b0ec219e40738109021a040c991532589e21782991c7af0df618a440a8f011ec63a946ff8e2502fe00ec049804b1046269c4c189590c86190415782f909e201c405b932194e2218298fc937131e4c764538236a637201c358931b160b015c02a878f0f36103a4fbc11502a11b462f986b1262a1e6c3c786df0f0e27dc3b58b05101a1b4498d41a7834e21b298dc5ef1ecd4c6664993179a4611cc609530d80aa015c2094b058be61ac498a930d08562c12986c6df13ee4c162be876a9313265c4c487829ecf15f40474f2da6120c7a78fc98f126d3b2e4518eb1933621da6a9c937162b263c4534aeb95d64c146d44aeb8bf618146b349f78be610b498a878f0f0e27dc406842b0d621e3c3c3880d084e2bac582ca87011d2bae31c882107120a0c649882108da2f8c62a845b04c63ac24fbc9f7103e348a4fbc5f30ec21ac498a86e90dbe17bc2f289f695432474538c99d10d927de4fb85fb0bfe2bac6ad808f0202155a4fbcb051b52023c30281010aae359a4bac193115f042c04746d180aa015c20745f3885a4c543cb878f0dbe1e1c3b3876510162a84164810f0be622bc047925d00b219cc3688b148be717cc457c04700923d9c761863d1e9517ce3d786fb021e)) (q (ReplayFast.packedGroup 6 0x16521dac929129e26242cb83b50fdd4eee42c8822a7731bec3d78822a76f0b8493a53b589b215429d9c499096d4ec63eb872b10714ebe3dc8988a75b23d448f53ab8cf2172c3f553a9a54220929d3c25504f54e9649689a888870e6422e8442a747125426d4443904a4bcc22153a1895a1654295891512554e7e2868670a73b19dc33882c10d794e6e0e48110a73304a493953978f624c529cac4af120a01c29c9c99527231fac9c7c95d1321194e3558652a71b02a406e538b90b2264a9c4c2cd0d6d4e1e3d4867d0fd94e161708454a7071fbc4a78940a703119c22a537f90c222fc144537d855a218a9bdc2e7089d4de605480e486f321844698378a6ef19f4948c6fd25214dd613c83e2a6e74a3c41253718e0620929b7c84f10f14db63de83e4a6d7054c4478856a6d302a406f53678e664d963e78838a6c71ccc63153618e6620fa9adc641268b165499cc92d12b54c563808822a5ff040c07152e78e62318a96bc4bf0cc54aee1618282a53b0b2c35b437b90c2234c1bd5291895a1902945c2cb0d7549e63e792698e6220e292ac10101c5490e168896c8aa71b842a95237892a137a7aec5cd0fd537ce01d8df293ef205c93c49af902e490a4d1c05326b52676318931493374c3497f4997808e49a2329c6310ca526563e692e6931f18ac9a2498d8fc248da4c5c7932521261640f8f5c9307207c95d48c3903a230a4c0c04d13ed2216315888492f3015c99c48af859222ba4b7c715253925ae02a928a92d3041c92a46418c52190209dc03d0275198e315866284cf00fc1334269807e09a2132c03f04c912c602084b0895f010425744b3808212ca05dc03b017502de01d80b6817300ec05c40bd807602f20a9c04d02a50546026815082ab01340aa414f809a053a09fc03d027d032e02580ca819b012c06640cf8096033a145c04f05150a36027828c8513013c1444291809e0a420a0c03d028112d602084b4851f013c147413d807a04f2263c051098d132602884c8898b014426244cd80a21332265c05109951996315866492ab268c4aa4869935e21a2433c9af10cd25764d7895c90a725e4429490192f22402459c979116521c64bc887092a325e44b548d192f2234243ec97910f924864bc8920921b25e44864851931e2142485c98f12d123fe4c788fe917b263c45e4893931e224a443c98f110d23d64c7890a91b323d446c48c791ea231a249c951092524b64a8892c922f254448b496d93064b5a4abc9831301253e4cb899491af265c46b4929932e24a24a6c99712ad23ce479894e920b23cc482494991e625ba49dc8f3127524964798924922323cc48848fd929a25b2469c94d11a522fe4a688be916b253445a439f933a0e7a427c99d109d23e64ce88fc91e32674478489d933a2272426c99b109923de4cd89489173266c45c4783931a1e0a46ac98b0f0521a64c28782892723e4249486791ee124a1cfc8d5073d01c6434807090c3219c038485f90c201c242bc85f00e1006e42b801a90a7214c00d485590aa006a428c8510035213e427801aa6bf12b437e87b50a5e02d419282590c894ad6387862b2569110640e8440888f20742234443903a110a222c81d0889208e40b88229053205c414521f902e487a2fbc81b0bed190e31486428c8b18a4322534380b24d0a4dcc709137127f640f89fca5d3014c97449f18c6627c2912c82124494b5640f92d498c7207c631527380aa49ca1a5c2bd06954ae631892b8a51301149445275904249d2932c2bb24c9497e084925ea49f0b3492742a380ae0a8a26fc05909bd138e02c84e289bb016426e44db80b2136a270c05909c1485e02c9216907b207c41e483b903e20ea41fc81f107d20e640f88389083207c4205215903e485213ec04704f9115e410845684af18dc12b44a18c6a1282070c05301c1039602980e48cef18cc33b416b80aa05aa071c05301c5037602980dc81bf014c06f40c5808603120a5c0450295195631886548cb318c432c46758c6619d2339c6330ce519c6319867084f7011c13d4283808e0a0a13fc04704fd0a060238280896f012425b44bb809212ea25cc0490971113e410844e88a3208422844539042114a22ac82108a948b640b922c8caf18c432b465b8c62196a99fc053267d4cee40b933aa64b205c99252b7808e4ada2f9c7070be53b0e3848ec292e3015c4b8521d809248727d2c2fb05ee3e92426c84d00354d76299856ca6b703740559359815a1bba89ac07102764c9c43050f5a1ea44d40f39026a6af41740f3911ca6ab47548e987e923514d4e68d8c1306d22f8a9a8c4df0c6a12743d1534f8f4604cc9a4534d8dce0bb417587a3269716342c78038a6931b9c9a44f4b82f601047a553498dca02cc9585347893e147c0168590a68b1c5c332533f8206151499f5343893613729a0c7890f22202299fc0ad01bd0d061a1834108154cf6029805706bd4cee40d881d19614cd63dd86a510114cce37f826306014cbe1d4847b0b8d4c9640d88191b854bd63e987270c661a6c97a532380b2170298ac6370dce09fc19049b9871226e2917c42b2629194e3dd922f0ca5204e38f871718792046408878510254c8628e80d901654c6e2f69322a62b10a404753118faa1ac4214880aa56f01dc014827e93731c9c2bc876a91df23bc47a89b891cf205c473529b88e6) (q (ReplayFast.packedGroup 6 0x5aaab2d28f0bed558e39892c6aac3208caafd38b0fd5557633187eb097e172c2df555b897e15742a853938e2618ac3409392aab325744cf5557934e255c39e555589b21f742df555390c64c72a0dc7d52835554634287eaa8372084a0d554f9366253c3f5554d85860e2aaa5c1690b8123360798373016e29c446655498fd64e3c3315547874e49dc1f45545821e0e2aaa1c3a9089d550634b87230ec954fe3928c62aa7b1fa42ca553ba76612dc24a85beaa7325644a155378c8214aca9ac91712b554ce1638282aa63141c25e552f903e1f6ca5b552d85aa1102a95c67906ce1cfaa94c7df0f45545ea8b89b4aa4f09e4385831eaa4b25544be5523a8f226caa90c6850c81547e4aa8992aa3b486c953551b874e051c1f25519864e0c8c13682e30071545e4ab873eaa2b1ecca89c45d10494f7638593dca7f320849fc55118f62208aa87c48902d55436358842d011d542e095812d0feb1fec3fa87a2aa1300cc016815b28b1541e19c8288aa0b0efc1325503900e1fdc1fb8672aa0304b409587a29103244444054ff81de02e443788f50a721312a7ec1890b6e05aaa7dc59329f3045409f487781f221dc2b454f7875e0bac22a54f582761064471888aa9e7198414554f18cc20a2c2658911118153be44788b9029e0a240f1832901b953b601d80f510ad191e283802f006e12e4062864f0c8e077c16f831ea9d319ac2da84dea63f03c401d804d022a21923a4c19101fe4b8a292c7530e921bba08dc06f00d6019c98f8237114a229c99388f929d23c7c0a0813d0a4a17843d68017023604643e388690966254c321531f80de01ac033931f0bb153ae1eb814aa9d301bc035932711f204f400b84aea99f201c28686b9299e196aa73c2610965533e40394cf29cb1c1c35c54e38c2618443b554e18f7e196aa6fc911113115662c98491095d154e2a98558a9bb1cac420437590c2234c1ba54db895e53664828874a9af1ef44045431811250c2a6ac50109c1534e399848b107d5346482888ca99f201c35d54cd85860c92a44c6f52911532e2768862a99302341c954c78742521294fc7e102d24a7c2e354c58fbe1cbc150867288231b64376831e881310443ca8408a98705ec08a85a702a5530620e867d04d12aa655485ff159d52fe2a480e08d5b12f425b85f100561ab498d547d81fa51f2a5ec64f097152ee09787a2a973045409e54b787421e8a12ac25504fd52d6163803324ee0f7ca59c64d04fd22d6036806900de099445a888b10e652c609d800f016d52bea4f8264a95b0fec1f787a2916322c443780b6a957045c09e54a993022244a53d3270279529626e86970afd528e13494a1851a22b645c88aca93f22d4445549d91720a32a4dc88f02a548de24a92370d3212e2a49c093292521e65388878a93304eca1f8150a92f0eb401c5465a8ca21eaa49c0cd292621e2a4ac64b0971524e53880b8a923028407e80dea91f1e7c3c8840e906b2074a47896d11da26d441a548f8eee1dfca46d2a7245748ac220548b858609faa44d2ad104550f6961943ca90f0b1413e54858faa102a971c04925c5520e32784bca9032084a3fd32b18aa2f8c22d8c92a8fb0284062547b81a603542465479929e1fb2a3bcbe108be32426c5c5870b06362aa3ac6bf254d51ce4348990a8e30fd41f889f0a8df04740a7546d81da03ac89f546b81360332a34c0f901de401aa33c4f509de4702a32c893029d518e3ef8676924723f44915461848a0a32a2fcf4f1dae19847af545d82020d3449b89a2a8b7218447e8694a8b34d2c2e152b38f924afc9598884a8af1e842e15455826600e219ec2d7067948de27d9236a8a71f2495f938728a3253c4d9544f848a0992a26c30f04f9512e72183c11d7d51261a681010715511e3818828a46320841d49230a85f0ea4a17544581fe038aa21c72d053e19daa20c13b287f4c9c448543d8e5a1bbaa1dc1f920193e6e1df8f9aa8730b9c9fe54378f4e209aa1ac7b126e120ee1d4847d283a20eaa00c6fd280150ce4388888a863020c1c9542f88f20b9c22b439f873e217aa16c49d0b2150ae28a852ea8534cc42ee540d8faa50329fac3a908f24fd2a13c2a10825509655080baa8471c044145421825205aa9fac2e727ea4dea9b6c42726d9507e1708469089d20ee3ed847d107550763718456a8370ea43d1540d8f7a5032a0cc72d0fba1364338541784c61edc321541588ba230a9b6c3a126d9504e3d8882693071f6c3998982a8231f144c4540f87560a8aa06c4271019502e1d0842707c5502616e8322a80f1efc3d1540581e202f2a01c19b08894fae23e83a90fb64fac41d4be98e022fa2240c73309022102a00c4ad0c894ffe13c83e8a7fb119c93a53fb88ce4f629fcc3a3269a49d29fbc2c307254fd60e58456a7e7455c22590f2a7e34b0c37753758f7e4dd29f7d34d08a94ed639693b4a7db1efc91a53eb8dc64fa622b81cb089d4f9e3e7883ca7cb028401c53e38e06208a9f0c7b326294f7e3808824a7bb09e432a4be98e062fa29edc7dd0ce54f661d18450a4871c8492153d78de21bba9eac6790ce54f4e3d98826a7a31e9c3d88d9ca79f21a44cf53cd8efa25b2970d2e104594f2e431887aa7931bb419153c787460f929c2c46927094f16993885ea78709e4385865aa7831b0c41153bf85aa0e6422253bd8b06) (ReplayFast.packedGroup 6 0x599e48f891d11ea29c4b33968d89d21312b45c17103ca4cb40a8568991c6225aae4c16f027a220c44795c8ad0f46c42a49028ad0b07547d4549381d2149c29e9492ad070834a1056818a0a023ab3fc09301d20332b3ec6a50e0e1d9ab3dd50102d5107e11692dd083d59e69939677914a08b2b3ac4ff09b559ce4528236ace316b4262566f824208740b543f58c3a46da1f6c3f507da1e8ab36c2c724b148ce919964693df1f6c41e49eb93de27ac047566b8e6220fab34c2cd085d599e00980b8a9970144a655665803e009c0475663803a009404743d987b20f343d1566189d214dc2b454b194e252c2b2fc04d03ca4b82b2ec4970971596e3e987d109bd596616686b8879f052c1e783db0f45595e0f895b0acab15dc98d56538e5a19cab28c1772955029e05280a70ddd593e29e81f50199593628394bcac970ce40655579857655e2b24c5390199591e0fc946a90cb00f44325645807a05ec27a8864ac87124433084c6ac83086c9c640bb8126149c05d563f83125082a12c043020a023a2b5c4ef01de149c04994250ad515162a2854b8a961bbab1ec731108158ee24c84baac731c1c5824345868a0d4437756378b26220c09e56358b4e0542b19c117077e04eab18c2ab0831354e1178d530bb158be326927eac5b21844718418ac5722fc146562982e204740f2932d029d589e09e9329a6521762b12c2b10831588e153824504d1588616682c50ca952a60b7811503fa52a2002c90d25be0014262561f81ee4b82b0ec0ab068a038293dc22f24f604f2922c10f2489586e285857eac33010427892deac2f140c25b56158136032a4aac95512bd584e05492b0ac131b9cb045611884e5642b07c05500ae523ab06c10107260d341a494849c63014c0398365072538ae7158eab1e0a0f04718560b81d63872b04c32518fa0c8ab03c73b1d315816714817b1d39580e09d96019116238c20e4d8d8d023632affc52701ea02f2afec3bd02f204eaaf6c16f2b9304540a74d45961a4afc5894d3f8d02341a69ec3f31ca931ce3198c732b9212b46a28c758cf634fa639c6850cfa34f42568d9498e318c43198c7118ea1a0463955e9abd23d1c2778f589c7757b471d8ebeabf70f04a2755f98ebe1aca720c17f02ee3902afbc6e72be61e743cf86310f12015c93f92b107ca0fdc09955f581fa028406e55f3808e010c19255f1a5be1fa44708420abdf03c4a45c095016d31f63188637291531ee63e8c7a9c5757bc71a83bb1c5557be1de83bf1d5d57b615982ad1d4d57ae020803f1d6557a627b84f31e854c4e1229312abcf05ec6ff55e1abc2217aaf2c0f101f237daaf1c86310be21bca58d327296157869938140abbf04041a68392ab9b1e443ce85bf0dba1b942a88e291d323a5c74e959d2b9957761eb9590abb7013c0258e0aabb3028407043758e760dd2762cec51df20aa476c4ec5856e0ab476255d7912a0542aeac761271156f607880952b79574e08b8f4aaba30214041842eab9f022c046842eab9b14dc2d08d4aab9738dc2c98f34ab9318c43198d9d1b2f364433d8d96ab8f05d42d295c582a24cc42ec55c38cf6344a63ec67b18f957066238c4d095a310aadfc0f1012a0794adec0b72b77069c11755b9911e053aadbc6310c660b3435c808b085d564631886372b2156d62a484dcab6718f474a55b182e20542ad7c901112956b631886331afe19f46be55ab8f221e742e155a99eca3d843f48f10ab4f143435c55a581a6155aad1c6cf0bed56863188637058e09fa9adc6fd095a4d6aacfcf490b263d82acece950b263a72acdc6310c6a12e2accc07b010a0424087899c91fb23f4430437586660dd2ac5c0452b15565e75f8e43077e3c3aacac6310c6601e403b86b691df11cc47788c2ab270a8c20753038f221e242859302ab230b1413f558f9d123a041df8e28ab1b0e043b3558b8246028c95855898c6218cc04580890d6d561e2618f50ab0b1cc490a55838e221f0c95353dd8f7e4f7296dc50125b550a621787e32852054a1efc04d07be3fba942d2850bb156069d68568aaff2184471925a9c4b13ac24885930992177456ac90d12712396348894911ca107a518c70b24690f7e027902700a2415c71283f7207a28c43de87bf2afa416c56a850109f641741ef905295ab1efc3de804f204e014482b957b20a64b6c82e83df8fd22c3c56a901b0b260f7c7ed557d831216dc51ac4ff0be128c6027902707ee40f4712805120ae4a247ed8a3520b606242db84ff0be248743dd87fb20a649fc518905c946b4a247ed804f204e0fdc81e8e2500a2415cabe859320a613ec51a557d809e409c51683bf203649fc32687bb20ba1fa456a4a35a5123f6c712805120ae487424a957b0c9628d482e52db85824b6a587c7e90c7a2c3aabdc495097128d6712804f204e0fdc81e87e915aa28d42c983bf20a6406c32884b89463406c1df863d146138960279027080238941fb903c9c4b1054027902700a2415c7128e23080e0ffc94185bd285a1e8a2dec5bb0b7a1e8a11ac235114a4c9c09d528983064a22abcc25104f555de15e82cb0ce955d61d487df0819113e1d782eb089d55ce32d82c7246954863d49520aae303fc9c6556f8eb61d3c377556d88fa4852ab5c4ad2a6d55a616282828edf1c8c34d87648edb1dbc369876c932b18ac4ca5567830a)))) (q (q (ReplayFast.packedGroup 6 0x18c08981952cca5acc073859d26d5192ea6f84c8880700d4b2641458fbe1ae208dc033006a5ae4a618891264e05bc71294fb0c720ecc13f40638236431c03191a3057246d40a28501235e14348d985a70a0e46b4248850b236201bc035811302a6225448683558a6e13120a2c06323460ae48da82b122de0aac8c7811b218e01bc0358067054a044c01980351dc63b9c1aa8123024e52d487b87850cda54a419487d50fc2100c35c84df235618e4324864f235e07ec8d68491029e224444a88f910fa12c4b0a902906a6192c7d483230a4e09ec8d8814502065992325c027003e03f40a1808e86ab018c8d182b9236a0ac48b782ab231e0a9401980351dc63b9c840964d235a19a413f94b30c72192432582a3075a49841aa87f5294e538c35d43558652018c8d182ab231e046c863806b00ce044c7718ee70f2604c494190f706aa40a40fc94652c29498603191a300660ae48da811b218e01bc0168027003e00d48d98e25235e5ab49a587e10b8538962c98491298656bc259464b806a018c8d182b122de0ae48da964d235a4204155918f0236431c035865d0cde46bc93091b30c96169c20b8e24a4c300d403191a3056245bc15c91b52c9a46b4155918f0cde46bc2488033054a19a413f86990cda1974a59811b218e019c7718ee724c217c40c991372d7a1e8c09896baad7b046c8638067025e5aeeb1490f6a4c3018c8d182b9236a0ac48b78033054a09fc32494b304f60aac8c7811b218e01bc0358113005a009c00f8ee31dce16749a584c924c21e8c4888323025e226487b815103ca44dcb5ac193284919a601a806323460ac48b782b9236a59348d690810556463c08d90c7054a0ecc1d383e524c6265c3de87bf0cde19a435e91af0e12192ca7191b2ad4f0724099552980660a8c1d69528a4c3498433683ad0f45529e33482a30e521aea3fec5dd294e24d2325c5a700de01aca7d859326510f6e40191b680c700b4013801f006600d47718ee7075a018c8b782a70566463c8da83f907b619bcb56934b0f461ff496d969d0c96539e0ca96688c973b9c771806322de0a9c8c783f9075a00b4019801f004e00d415991b507b619bcb56934b0f461ff496d864b235a5a74089811b218e01ac2ce96a702a50f6e031916f054e463c1fc82b3236a046c863806f00d60a940898ee31dce46bc1ed842b084e1ff44039277236642042d394290b265aec8d643dba35e018c8b782a7231e0fe415991b5075a046c863806f00d60a94089802d004e007c01980351dc63b9c1ed81950a1a5acc2ce934b02a61e8c44a9495121a46b424884c90cba1ae4b4e966887b746bc8d981130236431c03585a702a6224447c932700c645bc15991b507b65aec8d684912d6a01bc03594fb0b26539ab5dc0352a8f141c25b43db80c645bc153918f07f20acc8da811b218e01ac01a8ee31dce0eccaa387bf07b64204a7d91ad2d6f141c25c40638236431c0358113006a018c3ef83f90faa1f848c782ad236a5acc8d996ad235e169c0a98891264e23e4b5b83b307ae4204a7d96b9ac9a46b2b5bc06f054a00cc13f86390c9e46b424884b30b265ad6840818d2cd15ab628084dead4f5ad48d940639dce3b8c1d696a700c61e8c01982a507b209fc3dd811b218e01ac089929323665ab401982a504fe19448d687bb2d6b2244993806b02265ad4840859302795ad6152818d085d018e8da82ad231e0fc48d5811b218e049c098908121ee07ec0314a3184f628c413f56b18be220148db406380d6046c8638113029e22449938063076604ea031c06b0236431c089814f111e228c4488a7100ce0a94019827b05de018c117913680c7018cb4256a7ad625a9ab59c195100e5acab58cee31dce52d4840803507660f6421384250b1e59348d696b123665ace28685f0ad63046c863806b02265abea7d8883111e5ab62d28152ad4f3b8c77394b521020eb408d90c7054a044c019827f0c9a193c3d191ad0b1e04c487b96a7032a06448d991370b260794ae456a78236431c037806b054a044c01a842f0d32201c35591b309be164c8d785a72851046e1528ee31dce046c8d183f707f6463c15682a7236a5a948b7411b82363b8c77382ab05620ae48c7916f236a101cb5356ab804e007c2818d5ead4f58bca80456b8ffe540208dc2a502425a9c1f0803302560f943df827d05de00d4b5591b52c9a46b48d182ab231e1ef41d99081025243dc03580670226056420091ab023644dc0f4823482370aac8c792db235e0ac4152811b004e007c04786bd284a03fc08687371f5240a48d885390ad55a9eb5591b52d4e0a947718ee707ee1f7c8c796a5054e45bab53d6a7236a5aae15682b92d53463c1fb91a2ad4f0ecc090908100de01ac03382a5022600b47718ee72d4e54043df87bd0d661ae439b80870a02142c2868507235e46c48d991ad0b2604fc4448921120215642938fa903aa44dc93d856d03c65a8c29980df20515a9e090812b1dcb1e141fd83e4823719e4037806b02263b9477085010a16143428391af236246cc8d68593027e222448085590a4e3ea40ea811b226d5a9609680332a020f64a5956a383da079c863812921ed5a862c9969f896e46b2b4ec3a1280d5a6e01a848f02d616742625699892a5a5e27d84b6ad2b06ec87b569381ea149c05c5691812a02e2b47c1d12101) (q (ReplayFast.packedGroup 6 0x40a47588093040e14f4066456b8326009c00f856b235e13fc120808e8ad7046c8da832723620f6c84080350ad646b4334c505096d15ae028812921ee13dc01e806303aa3ea4201c09501ea37fcb4943dba10205dc0bd8403226d0c9e2849266863b3b8c77384ff0b6e055c2b585f082af1fdc2dc85f0823742040138327023605dc0bd9137063a46ca08dc3270cd2046c8b79081007a018c013801f07b6055c8d9850d063a44dc3a9808f0be2039c07e81090b3a40a48d896a3265a260486381290b6e43dc8d7809b09d24f2cb244753832a468c1df81132346018ca7a4157a10219a419380352a16044c03181572362591407c842183aa44da0abc11b064e420433480352a16108401680c5022604f444483db00c6142cb32866b235a58643a9831f05ba055c32d86bd0eba075489b80eb20524a34aec47538a161c2c3a986bc82af1e343c5802d03aa072489b813301d6055c06e90288cd700d425b442180c6044c07381092c8a46c21edc11b22de420401a83db2c061f8c0318113280d0f6e08d87e307b6044c840813d1116238c8b7806323460efc2104327a10219a47d483270cd64a0c8d9817b24c2044c09e88890f0a018c01a94bf296a59948d980f101ea03a489b91b120520614a849677235d4986031811309ca142c9308864a97f044c0bd813d111219a4031803501ce52d6b0c949523594a0e33480630226009c00f80350a1a1feca4a91ad2506431c0b7813d1106223ca5a808f0be2039c2ce886509de46c49339657226d52d60b795aea507143433480630226009c00f8189011e039c941886509ce55f48d75283825243dc04a801f0a1a009c0c4808f00da05dc0bc91372346499ca5a80ff2d6646c4814859d0b6e46bc24894fe8cd742047718ee70cd605bc0bd8179218e46cc8d192832a0119ae7d483272102044c013801f006a04f4a5f80e701e203d40749137236240a42859267011e46cc0c29677235e15243359508acef431c441888f29855426013801f006a1524a8484daa97f3ea41938113210219a4031803510ca1394a5f84f12d3d52fe8408fa9064e19a4089806310ca139409e8883111e00d48d9969f09ca00d47718ee709ce13bc8d791b129d2499ca809137297e431a254c4e50c7212a4b12c4b9235958561df96248cd719ac26e4327a10200d41939603a366542e2c99547235919a60268669218d0c9e08d916f2102143401a8ee31dce0c9c86381290312542c87b85f10c2a55f42dc8611226e46bca8091b102ee525429b81eb09d246b4a53c52710ed0c9e031811302de0c9c3f19407900e468c1df9602864f05bc089832702760ecc1df94e723450c9e28681131106223cad78615226e17c42ce9656863b1434b5a4159863a1b6c193411ba102056489b811b006a59348d68593080718548d9411ba102046c86394070cd2056489b81850806018c0898027003e2194073808f0a1652968d880f52d09501e7718ee702f605e48d991a32d4a4a0e2dc96b28cd300d4028804f235e463c0b385010cde137a2a3c05110c9056601a96b90236431c013801f0a8e19a48d8850b02b2023a334c11b218e04a487b908101f2498c8d981890a1a19a2931c0f902ee044c9314547a102046c863812921ee05dc2018113010e020c0738547236219a48d992638b2619b60f5927a8cd342040bb811b218e3b8c773950b080604ac840803d00c600ccabe85f1235e16742dc80512a025a9442b94b324c614dc483865d0995151e073817700c6044c081902900962194253c5930c2246ca201c11b218e00d4272866d235e100c8d684f109de46cc8d881890b6e59942bb84da823742040318113005a007c01a816f023646bc2808403235a19a427884ef236646c4933913725064964ad78897117e129c814854909ba038432e866f06520a3c8c744a782de13c48d9801f022600d427791b10a02499c89b928324b256bc44a887d112253a4034802d00663b8c77384a71f52497ca5285330a86151cb2386ef21ee0c2c098812f04f6501c13e54a5803e496428080352949129e04984a6a50707c427791b100d205bc081810920523ea40499677094f01a453893270172129c09e526783260434b324669823646bc20191ad0a0242040b7804d007a018c01380332506529c04180e710ae218c447886f0cd252fc89b9425021a03fc7d491b1205202ec177827b04fa0e9c93354a782de013401e8063003e00d492c95af112a529c96f55af832644dca5fc11303e2053aa53c193226e140407c80eb236240a42a494a58bce136a941c11b235e100c8d6908102de01340a68063022600b400f80332366164c9418649294e09eca5295af24b2065c43281d51f520c8c07a80e905ba46c4a5f9028ab5f164c0b7804d00c6044c0738864a94b05bc02680630226529443254b5810650940868fa90a4e46c2a52c501003e00d40739259032244dc07c80eb236240a42a494a4a94f4a0c3269081023646bc20191ad02de013401e8063005a007c1d983a704f253ec1f2888925be039c92c80c503223ea40789136a507100c8d6908102de044c019827f07665aba930c0f52361046e08d866d89ce100c8d6411ba10205bc01e811b2366100c8d685ad0922143402680630226009c00f8153112a243496f84c501ce14cc0478193226e03e48d8961b0eba46da334c50d009a) (ReplayFast.packedGroup 6 0x8c212dc2450511050e08d808d0cd5049602084ef25bd046e0318113006a046c091812121ee431c026825b226e07940b88125236246ac81480eb028646cc93181091f5200ec1ed91af0b5a56c444a92df09ce585c8d643db84b644dc08d812321ee04948d881432366063c9e591ab205204848638113004e007c01a83db0b3a17c4b2a84da87b703acb454143a796096c89b91ab205203ac09291b1023604848638171024643dc0f2804d00c6044c01a8143235e585c8d6804109e2586442b88951d620f6a0a1c25b226e46ac81480eb024a46c408d8121218e05c409190f703ca013403181132c6a13ac44a92df2c3200ec8d68fa90212050a9e5c25b226e46ac81480eb024a46c408d8121218e05c409190f703ca0134031811309fa142428191af236646b4b1a9619112946ae09291b10236040c8d581db1f5146ae08d8121218e096c89b8171024643dc0f280f1235608ba931c027003e063c284808ea357050c8d6804102360484863825b226e05c40268063114e22a4431961909ca46cc0c79664828704948d8811b0a06050cb32466dab7602e2092c25b226e046c09090c7024643dc093812500c6044c01a80f907ea151c7d4866d008246b48d580fd24c646cc2d2968aa4c7009c00f818f2d0146ae08d825b226e03e409090c702e2048c87b81e5022640a48d591af28ca1d728d5c66d008246b401a96968cdb046c09090c704b644dc0b8804d006a049409383f501f2018c33647fd89fe023a3aec09b2c9119b642b81130236048c87b8121218e096c89b817103ca56e21fac4e509ee13a48da83f5235d151e01d80f902e2597a1facee31dce13bc27a91ad23665254a7487a287b751ac0a885330b3a136a193c7f70ffe49da12dc1d10237018c0898027003e420408d91b507b60c9c8d984f90eba0fd4336818504b646c408696ab011e46b427e85930a8e46ba12dc75d0cda061419391b32102498c2c991ad04b6014402591af205213ec07f966484b7420419391b324c600d412d80872d41096e8408113005a1d7409490f70cda0c9c8d992630b2646b41ed811b236a13e403183f5007a4b7c444813b0766217c538885711723ac40c28027003e00cc04781d509f63ea48d78095016e0bbc13d916f077e096c8d191ab279640a410880dd065253cc3fe53cb83fe59228d5c3f32355498e3ae866d030a0fd408d91b5064e46cc27c83db2102018c0898027003e219409e80510096001c44491af205221c407f808f09f646b4b4996848cdb0fd43ae811b236a0c9c8d984f907b642040318113226e19b48d685931e9621943f4804f2d511ff61fb918e8cdb04a487b81130cda04a487b803d00c6498427d91af2996229c3a9c1eb045d0fd63ae83272366420401a83f50b2646b43fe913701f21d4a3fec1852d5652921fac3f5235e039c3ae811b236a0c9c8d984f907b642040898027003e498c047818723461fa42d087fca4c7498c1fa91af0eba046c8da8327236613e41ed90810226140c8d684912c6e241c9e584c90cc2463c1fb91a30fd23d2a9e5c32723660fd498ec5a1235d498e8d880f901ea5a1489b43f581ce1d7419391b3210200b498e926302b60594b3284fd099e46c406f83f4a63b164cb4c91aca4c70f6c8408113027a039c3ae811b236a0c9c8d984f907b6009c00f888d1276498c8d684fb011e061c8d192838fd21782931c75d025243dc19391b3210200d4941913724c603ac8d8902909fa152426d52838eba039c0c2966509fa52923aec32723660f6c8408113218e1d748d685930b4a499e09e949b11051d76863811b236a0c9c8d983db2102044c2d2875d226e499c09e8883111e07c44c0526789f24984026803d00c6140c8d880f92aa5498601a96a08ebb1d748d784fb218e013408d91b5064e46cc27c83db2102018c089803524c2468c0c8966501ce5a844325261a35e13ec27c8113006a1fa4b5087fc8ebb431c026811b236a0c9c8d984f907b642040318113006a530c448888f264e04f40ea8fa929da1d4e8d885032d410fd60779028864f046c8da83f5236213dc193913701f21d4c8d784ff07b6420401e8063006a499c26d85330eba431c094818921ee5994930902900965a8c9e5946a8ebb00f403180f90eb9499e07c85b70eba431a930c0fd226e03e4840803d00c61d74863812903c11d7602681f125c11d4e1ed811b236a420401e806324ce46c4284875d218e0624b3280e72996229c3a9475d805a4204193913724ce46c428483db023646d40318113004e007c0198ee31dce07c43ae80e701e203ac0478fa9029e40a40ca88971122468c45f932702760ecc1df916f24be09ec18585452bb20ca4941835724c14a0e284857f0c3a1d9a2a5d491267e152a3aec327226e07c43ae526787b6046c8da9081007a018c193913701f2532c98e5261a31e1984147524ba36e1fe43f995008ebb0144031811b236a13b41ed9081007a0c9c97091368ea70c9c89b83db046d15ae04a9692864f1d4c8d7856b218e013408d91b5064e46c427b819307b6420403185ad0a6e1d7428291ad09221314483891129da22647d4898103fa5a523aec5370b5a01340318027003e50940478fa901ce03fca76924b20523ac410396488ea715ac863804d023646d419391b109ee064c1ed8063004e007c27f9425011e3ea407380ff29da))) (q (ReplayFast.packedGroup 6 0xd8e1b18d5d0c0236aa1b1c6070bfa35a21adc3630dc60d6a3fcc47b27f51fd6315870f10b919ae34c94c48bc30ea49bd44a98f9a17349c944a78e4619c218ec1152b910c2e27784910a6e59c20abc16f297104beb3085372ccd046e96f89390bbd018e25b9699092e154200ccee31dce046c0468089025e431c00c859d00c646cc92585f080c704bc86381212102046c046803502ae5a84031415789d612a48d7406380324c74185811b02ae04bc86381212102018c089813d10ca2234027893b231e178415f82c123461fa48da430b8236023401a80190b3a137c32e8157025e431c0909081010a018c089802d061646c407c80ef226e40a410880dd053204f4194918f110622e4147430b806a046c04680190b3a136c18e8fa9025e431c26f865d0e5a055c09090810256018c089802d00663b8c7738543094e46d433582c50576497c8d19263027a1bbc3f4878511120c2c1f28951050218e4348466b825e431c25391b50236055c090908100c6044c8b7866b057e468c3f483bf2c0204fa335c11b011a00d400c859d09be1f7c93144a7806a04bc863811b011a00642ce84df0cba055c090908100c6044c16082c7059a463c8b791a3048a0efc09f949d11050c7607a80e92d0d00660ab812f218e0484840811b022600648d784a9063a46d416382cd094e45bc8d191b3077e19ac994813e8cd7046c18e91b5003246bc25391b3025e431c090866b21011fce5389690863b0c748d9812f218e0484840811b011a00d4b50831d236600648d784a902ae04bc86381212102044cb1345b98e0e195218ec679003246bc09790c70242420408d8089011a00d47718ee7063a16dc8d185f109b6137cb2d872d2a0219cc90e87bb0f7a0aec8d6916f0c7a0efc63444a98236023401a84a928ca46d2254c035025e431c03481570242420409490f7023602140318113005a0b0416382cd231e45bc8d183bf094e46cc8d5813f111221c4459944f2c460bbc2549691018a3ea2253c12f218e04ac0968ee31dce1fd4abe4019825e431c095812d0236022404680351dc63b9c00c84eb09ce13b48d991ad236a1fd4a4a85f10b72540200cc12f218e0484840811b094e463c15f91a3057645bc1df82c1236a055c09490f700c658cc44188891116241c45988e30032014408d8085005a14cc29f90290fe6037a00cc4cb098a0064a6044a78ff2468c0ab812f218e0484840812921ee046c48482c722de58cc08d8909058e45bc12284a72052021401680510fe6037419480631106242e45c82889213129c814811b010a00b402887f301be0374194853300c646d433084cb11fb243c45f828e8ff3129c814802d0236021402887f301ba0ca406f853300c60b14166916f236a0914a7847f382ae04bc8638121210200f403181e3042244dc970913701f246c430b91b6894f14fc09790c700a2055c0909081007a018c08984a7003213144848907264e215c07580ef226e46c409e91ab0c3e46ca253c05102ae04bc8638121210200f409490f70236018c25384cb0cc246d416382cd22de468c1df87f325be2224b1947f382ae04bc86381212102046c0428063022600b40748fa9018a04ec17794ae894f04bc863812921ee026c0288121210200f408d808d022600d4484884f09225a7a0abc12f218e0484840812921ee046c0448085011a018c0168ee31dce01b4032817b02f246cc8d182bf063a055c16282cd231e46bca80916f236a198412287ff0be216740b284a72052080404d853f019a220426544a781be0374299832929e104be08d8089011a3b8c773812f0b3a129c0b7817302ea42048d191b3064e17c2253c12f023602342ce8089094e46cc2f887f90fe646da3fcd3cb234604bc2ce811b011a022425391b30be21f8c0428063022600b47718ee70ff20b0416387fb231e45bc93b9261048a420487b83bf083a236c44794ef029e07e481447f9825e167408d808d006a46d4a039263057645bc3fc86390c7a58923fcc12f0b3a129c8d993cb236a501c08d8035011a498c15d88fd00d21fe487b81fd22de137c32e91a3011217c43f180631dc63b9c3488967264e242c93b96332101242e48588a7029a1e2c3c6813303a208c489b47f98236023404485f11dc63b9c93087f9236d23f608d8035011a04bc2ce940724c60aec8b7803f09be19748da8089094e46cc2f887e3009a018c7718ee7284a43dc930921d235a18f427988fd0d21509601a811b011a46d4a12946589e65a7aa12c1fd023600d4046812f0b3a501c93182bb22de00fc026806302264b7c44a814ea80f04bc2d691aea79704bc2ce811b011a022425396b12365498e26d965309bd498609894ba894f169409741438126129a097c12f226e5a3c0a191b302ea044c93391ab823619ae0469260894f03a405c4143825e44dc30f91b1028605bc25341438286129e840812f03a244da210c30b0ddd0fd6248968c87b714dcb464143807a013408d8063006a050c45983db024a4b7c8d684f7236a0b0416382cd231e45bc8d18245077e09a431c96b687b703d47d4812f0841050e44a811302a504be0268063022600d40b883db21ee04c40978123210200f40a191b101f20fd49b5414387b643dc091908102e2044c0f895b111224c9c09e84a702850f6e08981e52b62223c45183da8287050c8d643db82e2) (q (ReplayFast.packedGroup 6 0x4b5a19dc8cb12ae0cec39f93d5850a4f52b85c285082a102ab55c62b0f8a5aaab84c67927b90b7e1d282dea52f161438a82d7103a1bdcb6d92970eee1dfc4a357078b9a165a97bc2cf12d9251e40e8941128e262497b86cd088d5c160bd811aae07145c2fb5667903a066c94bc515252d42f680a820721790b7e16f9666ae031264b7d56afad5e06dab7fc04700860562aa3c733090e485232ad4e12a8e1952b7ec4992a8d5bee9e1954727b95be601a81b6a7ff1efc9ff447f88fe50e2b7bc6d90ed15bd6b4c8656ade70224041838aade3041c0625297a52e5b6ab77d0e703fa42c2b76c70512d95bae164838aadd3402c10390b4892f125c28f56e783e207d47f24fe39fc642cc10390089fc707c40fa8fe2adcb164c89d56e3a0be081c7e756e19eda081c7c553b788ca4eda969c71325a55b7e340873e88a70b9c22955398f6a12b4a9c96db8b0a5b6ab6ec959122a4d7ab6dc5150bed5b66a92873eadaf21a44a95539aa721912b6ac49709755b4e3da86f30d0a161425685150c8254e42fb56d18d321f4433956cf84e200e22f0c4790bc15b3623f9686ad9701c44928568ad935a6432c56c78f8e17343f756c5831e052ab61c05909ae00e2b60c2bf05454e7e2f88a35273d5afe33d8dcead7b25744bd56bb831205aab5cc2cb0729509e3ef94269b8316142fb4db7821e0e5224fc49f0b2135de6e08d770bf236dab5bd5730d7648d2b5ac5f10312065420452b9a5720a8ab58d5430dc64852b57c0310b215aae40d8585130d12a63d584a8ad5306bcb4f56a581b60892b51c65b2ae609eab50c1af285d5a7e1d4847b08ad4b3e39a92cead3b0b9c23f8456ad2f0b3428086bcad2b1c243b5568f85421f7ca62840b0cf210543f6552b8e5e0d74a958672ad1719e439f568785ce49d2b42c12102d55a06172829b04ad59de37d87af0c8559be14f8256accf09b412b5661835e597e1d19384aa47545cac1836b06da26d4a9188cb009e012c19f5523ab0626d44ac95211366253ca8b86850f86548c3f581812c32238492d55238d0a548cac155178e221bccac186852a2d4bc639794c5054219e4978565b8e520b741c0870906ba49fc18f54f1933e1b2ca78515b85c21c248ad565585c2550ab27c2dd0e121bbab24d219298a136e28084daac8b0ea422a5451a8a2560a4d5c46105a20da49169333118f231c4d556439022187c3b653a9a7524a9a7b3c57b1ecd58dea8a92f3282954b61cc845b2a5936363428d8ca96b0ea4a5a550d8d5e5432356c5050d5950f6319943ca7df20849f7522190324882097c0f5025d0f3e0c683ce9c6301dc718400580a20012afbc6d52bed49ee0bb927aa9eb05e4a7a534d90424d329a8c05926a112d627784b4a50713ac94153bd8f624ef2b1ac11d2d1554a64b895289c4b13ac712531f82e24c7aa67c2cd299d267636a899ca4fb00f493e49978576265a1aac4eb06a912be27c84aea51705e494551b58a0646d26afc0551abd58ce0bc96328ebb03bc3ae562781de593ab12c4f32c855876318969cac1305d4b1a40bb81de02eaafdc2a72bf556fe0b895beac0705dc09e4749859a1d222acc4eb0ab153ee0ba94faa9e70ab4a7955058562541291bc507246d4e1e3e2938690cf18b443356018a0a17c2249c62d092552fe08394bea7970b1c9e5518f8a16463aa59c2c7296557660c1966ea89f0a9ca2755998daa5662a90c6f32a41572636a9608a9d70634a7554c7884e531a4cac719132955063839540a8871f7ca21544d85865132a36c0ef28d951a607d946897d31bd45f4498f8f92263a4c0c16f130122163e4888492f30af44bc4969859225a24c2c7db130952be07e94aeab770404b0e43df80960f7aabdc4fb2af556e607e95d8ab5f1224ac2559b8a0a566aa6ec7d729b94f0e3df93c2a74713ec9d143eb8dae0faa932c04724c9542e39a80db06c948863159221257d45be23e9542874f0e9c8b755098b0e1f1c4c454ff82f6589aa04c3812811420697b89ab104d08ee3e79080847308ec11c808ea9e348fc22054e9ad3219c2a6cd2fd0889530635f86c529194c1e1649306a97f0b0c1878394a97b0b0c13d45db8a161d8416586bc8baf175c03685daa97713d407d8856a97314242f854b588f24e141c544b581ea149c25a94d9017952be05094910e6a037256ac5a106aa2b542ec43558b420d529f6c27b27da09f2a52c08d010e0e2c3948394a93b0ab431e8267848a099aa4dc7bb0ca952563938392a6b30404070961d26b1520e0378067017a5364258546585d20d5c9ac54258db2155aa03c5e50b814fee2839482a797193c13f53938e121da2941c5a10bbd12be0c09282801b010447f8863001a12ba994c1012719488e07480930a7a593c9118568a63b1b8c376855aa5170efc0a041a7834e08da925c02b096d4876163864f243a0bbc922c27d006e593290ec2c70c9e01b403484e529620ecc13f8037297946d60248109011e00ac25c51af91a222a28d6c10301c146ae08480c4a3470b2c922518f8ec24a2a8b7c3a5007143de38085150a55357e0c28d5ea103210c96a5029874a0e9c9614fa9a70a44a46b4c1b303624ac21a2c3451abb04044d14c698a2614aa5dbd2ab0e812eb63c587931019262e2e087d3131616fa484c6350c661e743c885bf111713f426e436386c62eb45cb85f9176d) (ReplayFast.packedGroup 6 0x59be1d5966ea82f1bfca0b474980a61d22a14c17528510ed63d683b4aa3f19f4a8f9386b05f12b49de46718fae19c2c16c8471a3560ae1a39788b053211c679582780a201342d757a9a62a1c0416b97a8b04b1a5c32b582381b649024bbc51312ed6086387873caa7f211ca9f57fd8a56157431254738c5251cc3d444118e12593c16e8ec307024cf43b3876b2ffa1042a4cc1152931607e16b8440a5a71bdc969580d8c4a1f642e084fd2f19600e3ee9802aa3f547cc06581d87024e4ac0dc8592771563638487292b196066388873cb02f1c74b765815a8322e8abc0c7232f0151d64c9899110b2486ca3a51afa35e08b29f8c72727e157160ba95c4b02709449e557518e025d42c08c6290dfa603e40e871f05ae25b245bc93b116d554640e82d50df225b23d4c7a92aa160363d486fd0c856016c028c54b01718246d4580985ba1ca41c0835cb00f12fc442580588d62f8a9e2c72906bd04fe9e2813eb00713642e4580182ee149c33656f584b25bd2188c30506221bbabffc73f0e7a52ec3f557fd858e3d9ab8fc629095a5c7a5b0cb5728322d82bfdc1ad01ae08920b2c1ab02ca088abfcc859127e10e441357f785c20e2abfac7072d9f1efcb6757f3a9824ea2360c5850d815fbe95093b8afbf009cbf757c9914608c2a8ec7090ecd3a8647384408d8f1c8cbe4423384663a82360d7df0d821b1ca8e88228cef5b0c33b57078f565c1abb0c0872ec15fc637a8822afdf01d40a557ed859249aa9e7c629279e4ee2bf5c10313455fa626984a0846706740cf8232afcf241cb464e9b8c5a18bc74d823390a622a4118c23100ca08ca14ec2e505394eee9dd8992afcb11849d457c98e0e5f22bf1c2d72f8d568e16e9526888f568c22357e1903a0b54b76c5132dd94dde3d59376afbf205c4c3898913622694a3a57dd8d02198abedc6332fb31acc7b257d7a4ca103abaec7df2eb95f5623b92a6afa70e643e1948d88e61c7c16b948cafa3248447057cf81b61cd4be6d2cf0dda0d82be5c399282140fe0fa903eaf931a5c3b357c78e42144c42e574f8a2e5d3abe2c0db044d5f0e3718322af831c1c91a57bf8536102aa3ad47510454eaea0c93ab2aa95ef615c94f4ac431c2419153c18c565882333c7170ccd4a6e22f82d50e064a6a49fc93f10b24f046e057bb88e65e72bdcc5e1089e0a8abdbc39905ae1112abfc2b52afd5ed694481e0af67117ca1a508188ba4202a8ac399279e5452bd8d23f28055ebe2389636af5b0af41c754978756525abd5d1f123e61fa48ec57a98c561c644a256cfaeee5b3abd3c5030aa14d0e2e484ff26855e96023804507d15a160c19684a9d31c5c910535f8e4653a297bc91512b218a437e92f726bd5e8e0df8226ae2b1c2cb8a57a18d2e506291dc485247553a634b94e924695e7e06d835aaf3b1c7c953579b890a5a3a4f8c7df13e15e663889488aa3b54744cf5797890a49c2b55d2bf2d5626c29c7c67d270e4e3c4c7579588ce1782bc9c227044602a40705081a102230abc8d04503ea454a968c72925a15e3e8f891e90b26425a3fcc1af0ff1593e394964eaf1b170c2e0858d09b95e2eadc8220af130af41c557878c56145cb105785903e1ccc96854c9810e5322bc1c48913f95e0634b8768aeff122490a577d83365b6ab9ac11502de5cd2bbdc48925455de61d08149084a0f92338c72b0ce131a628284bc92ef25dc63449478b0a251abbbc049008e196ab67d6cf0ca95dd611581e0aee71f642df577189064892245c73309162102b83c5832e0d215642a8288aedf18ac38c851712d95db60b3858f026554f694884ad2a795dae2ba92ceaed31a5ca6254118c565042b8ac27929c25c549ff576792521ec440b8629252212b44c487e50b294d363f0934caecb061c9725763a7ba1d7c9ba5761810a1ae2366d23f0d995d7e27c811aaebb1cb4338575b8f62205c2c1970e8d9b1b343bf8440aa572134435429d853a54aabacc7d50f7a109c40756a38f765a8a9c0c3a32701572eae58f3aaeaf13c408d57558fa219c2ba9c1790b2d5c9e2569726aea3144c4b6574f8e4225b221ec43d0fe95d3629b8662ae97015c02c86769217093448594baadbf1c3cb6f574983325c72b81c5852e055d1e38085150a595d165508568ae8707acb6d574184a20a8ab9fc70f0d021f14332573d8e16195ab9dc041007614c2b9cc0cd2e6f3b2c117466d812a03c43365735a882053ab99c117027508d608b817704695cc601e80410b312f4648f88ff09612f3e34087c50fd92f365e78bd128322f32b97c60f11ee246ab96c39708ad5cae1d4847d283a55b2b58c47d2d615af64ca96bd0e7d5c3e315970e90ab22fc42a568187565a02b94c55f18d14ce699c8644adb31ed437b96d925215c9e2cc942b026a02d40f05725895a1ed431485150dee256448a896d25221ce4295540b8f7a502ab91c485284d5c860688110a5b3089411180d125b154d6a9a942a832f10940a48161032d5c7e2ca892d0f05588638c885ca6eb11ac3df93c327ba09e49ff93752c42141c0ac80c324d55c760b482229ebb1eac7ae571b8fbe19d2b63c7ab2d8d5aae3d596aaae271c4cb895719895a5482b8bc2a108155a5ea62969724315c5625181350b313d763e38f5cae27157c39e5711890a5a92a6cd4d92db5251e4a396daae1f1f344c4570d92c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef46628b8307aa12a43de869312462564a008259095a245437d88170c52335c5f0871d0a261c24ba8852f22520b3c05a983b1821248e4ac84a9252219e45c188cb0df6205c1ea87bd0f121c9c2ba8be10e124e4c1b38381182244a42888922a2531c7c314977b25ed248e38f91290aae3244063847306791a4e5c189590952500494882b3095a245437d881707aa1cdc31487bd2e9a5c9cbc1891512da14ac297871709ee03d434989230ad95e0e28a8d00aef71194c078c90ae9b2454289986d302d5c9e367986cae2f600c26c93b52886059c961570da83236f2b85c4f701ea21b2b4bc6ed0a9a0d924bbc4ad12ed579e16b974eaac70f543c29559908e4b52a9ac8472f05510635c876ca87316142568598a7571e2c3c285c89a5704540b79440977f12b4a9a940087ab0f543de8d0093cb19ec5df45318ace14c4079874093c31bcc25689e5272d22de695859487ab1ef468f83d509521ef41d987a513c2339c9dc85fb116d4e7639687bf0f7a1e2c3c2955509b2178c9ce444788e6603c953877b0bea111a5c1c7bd1a3d0f563de8d1f07aa2e0a9bdc10f0afd2e0e3de8ce687ab1ef41ea8d0093cb4abcb9449e18f7a34621eac3d50f7a34642c284a90df6205c3de87a526f627944f08b83095a36b49dc89a7134a256448a97251252500494890f7285602742cc85950d121a1c2b382f32bce02da9bdc4a90f7a4ee41d987a50bfa22de66289a51252269c48a89590b0a1bec40b84ad2e4a5004948942b0b32165412386890d0e0bcc0bd8265116e177a977c19b1b594b1e9488f6310490f563de83d51a41365e33d98209a8b1efc3de84852d2e3512695c23d2ff90f563c2848b09521ef46738d191a3e205c60883d519ae558c64882d71a024ee44d3972519890f5625486f30f7a347c3c283d51a261cac9638c9105ae3404693c8170c525d3c4afc9a727710f5638984a90de61ef468f878d0f161e243c387850cf6606c4af897d132a1cfc67a836706d2122490a92ef2ef62f8437183d507b20c7a605d74d0e792cee2c2972689531ef43df8d0b09521efc6704667934a253c4d389630f8a1e943c687850cca5c2c3f644a98952267c90d937b28721f0c3df8c0b0e3e199a360c7a50f164eaa254cd9728724e5c25487bf0f162cec2ff85fb0d82349c695816930054dee3df8d972872556467d86032e1a06649bd570d8f1a5a745b8568f833236b2aacd4390f86365c25487bf0f7a1e943c68c8b05425564b478d4513265a5c42c98092f662f72aacc48516e2180c67d54399b2e61ec25487bf19f65374395956d191612245b8819b26f736b465f528f8dea54426d6d6db251e4e5a6a2c78d0f0a5c5a5c0d4272afa48623c1c7550ddd1b063018b8089531b04254871f0f861efc3c1899f2436199e953847708e62dc43fc8c8a895312a4c3d451980a2013c33342878e361f143158585102e1bd4340987730f2208ca44985b009e0a1c2ea89a7134a0cac4b189572e9e25b4494894f0cc61cf428c97312fce5ffa2cdc03d0082166a254c6c11b2e1efc3d2878b1a0e1f1438d8d450e4a1cc46848cd10d0212a46778dad2ee6172cc3c4dad8dea12fcaac86629a8b1f143d2878b0f0a20e44238d451a12172c2e686f50d0233bc41185bf2e1a269a6a2c84730f2342264bd38b272d1b063df8c0b2a8e61ec360846f0f7e341c95f89b110b21e0e6cb93970f7e32fa360d87d0f061b0459dc7bf19f51b063e18d97105e1efc3d285ff0d82180c2fd8b3b2ff226c495f8d45161635ac5dc80af1b592cee6cb86030f7e1e9464b8bb916be4b049db87031675325e6cb87bf0f4a1e349bd92bf258226c4380893f03325a7464b537ba87232323c1c7bf1a0e61f43df8cfb1b2e1efc3d2878d0f060b9c9bd845708b20664413899f127a61fa3c1c7bf19161f0c6cb85850c56205c3df87a50f0626944cf9411127a10ecc3fd6db197d1e0e2c288171046209c3618433086a1e0c42d8dc0b0fb1efc605587b8f7e343a4c7c7c52722263ac3cc7c50dea1a04ab058778dea5cfcaacd559104561d625f82850ccd61ce07f80dc9b3b120c41e4d978f7e34326cacd8f1b3a19f46ca4d8d9b1a365ac38cce519c21a14673586f8d4a1db2c36c2f30a5d61ae3988550b0d31544c33c4ff09bd6196172835cacfb1f4c40752fb8e0e1a94b3e93350ca61d9497d880a95731c2455c586382160e52c30c12930bf02a40db57cd891227ba94fc849266902be0b487e10e6a036c242923b044e5f3494f829b052a617ca2c954b0b8602bc26787a106c222bc206585f8326023c27f85090aa54a7e242929f0b8e542c26982e9292d5f3606d8735021a042cbe6585d899e154ac06c7d9108a1794934980cb0b71eac37a93bb1eb94c4e1539312b0b3024c065549582023574a4a80e2b0af08bc58acb152bd961563ff85b30f45614e8e990870b26471209fc17b022e04fac28c5b50aa5613e94884ad2a69613633c8656affb172c2c997fc95ab13ac56a584b90a622840d05849934a2092c23c713291161160e88624b0870664b6d8ceab0835e1c4cf583f8cf260f6b3b8f63277160ee1c08320b07337fcaf7552785ba0e042359526b06f14544b6583588ba315ac19d38b24515f6e31897daaf0f206cbc352d190424b42bc0c7072f0150063da94008ccf1f2433358318fb220f2948c7b52521) (ReplayFast.packedGroup 6 0x339438a8c191971306e1798c84983314544b6895e982f4bcc914447f8f8e130c38c847e9703211c9d842f3845211f4114878527fa1b8c420422984520bcc6754b1b88be2f9258bc50109b92b263149128941f1c24a0449b5903a5f8a4c8c6fb0e7e1cf407d9677055e1904255803f0d925b2a3f8c5d52ea61fc24aac7c52ab90bce1148d2305e608a42548cc90d9361ec94842f393221e9425483d50452255450786c9076633ac37d88170d1a1a2c33c86290b0a12b49cb84471b5a269c4d28959122a24a4a00976721ee50aca1c85952e62047c07a809502f626d409d8aef111250644388ac9016e14ec17996ec941f1a3433e868b0766350c58d8b171b3626d625685850df64e5c6d689a7134a256448a89292ece43dca1594390b2a047c07a817b226926461148d0482bf1e2c3c285e702be170a4aec10106925e224aac2291a451b261148cc90d831cacbbf8b67197a18042fe93b1108e32dc9ce8cba8ccf1a1438a8369291116be9bb89550cfa22121cdd2911eba32ea114c3d509521e94114839b0bfe180c2fd85af0df64ee44e189bf16d22db41ee866716e516be1cd860304522de21cdc22907aa1f0c25487a51a0629ac5338b6f0df618243058ced199e0f7467e839b0cfa1c5c60485af17b61b0464485e108f25eca360c47508be4ea22d7c7a5095208a45b78d030c1233b45338a6b0c16333c1ee8cfd0e2e1bec2d78c8908ea4b022d7c3d509521f0c9db846f3035111e2e6843287bb1e2c9ce85752e2d0e6e3e197f884530e6c114859d07aa257425498170f7a1e943c6878b0f0a4b740b485c30b9212fc60d8cfd17023024ba6986c873708a41ea895d09520f743e193b9134a253c1cd848525ed0e6e25486290df6605c2c293b9134e267c49e921b247e111c1cd84a90c521becc0b85852772269c4cf893d243648fc22385ff18050e6e1ea84a9277226944a78929302e1f0c3d2878b0d824b742ca87eb095a19f460c422984520e6c2d785ff1999111e38f84468b5f08a41cecced073717ec3028cce84530f544ae981709521e941cd873501b60e7411485cd0bf615d49678553097e306c2198d2f090a0a84b4b4433895a4e5c9d293bc84530e6c06d839d07aa257425498170f0a15d4967855300b2147428d80db0e6a1214b4b828505360a8426f80810072058c1149271033210549c78da31b5a34b21cec3d512ba605c254839d19765c64679439d8a660f544ae83dd302e1f0c25483b30f4a17342fd839d19fe51443d4439d90321f0c1ce8583086648a44d389a512b2255c494894f1a8a5b1ca9e8d30873b160c9e7439b87aa25741ee98170f86206425483b30f4a1b242e685fb0b060e6c1ce8c330e221ea4a3989931322216490d922908664a9a1cec7c30e3e0b5c23992a72a4626c442c93971a610e6e1ea98170b0617344ae84a90df60f743e188190c520ecc3d287270aea283438f82d708e64a9c4da89b31196603c498894f131214447ae96c7073a0e6c2a885570d1a12fc06380d901a616bc19f833d02e653bc46d925a941b17ec60446c987aa25741ee981709521e943648473180d1b2667685330df61614c1093b90d921c4438f89a7134a28345078959122a24a460b84ad252243dc29785950d161a3407a85d510d9257668185fb19ee340c4ae8c26970312145c04c278bfe336260dc7c3272125761ea8169275612fc3c592dd09521e94c01895d090a036c4c7c23d044d25763e188131a2a11fe33e954887bb60ec1ee895d196211fc61a495d87ba60ec4ae898f08fe306a4c7d83b07ba25742ff898f08fe309a4c7cc2d302e263cc1d83dd12ba1614254969d08fe30f2616d83b07ba25742fd8c2c931f60ec1ee895d0bf6263c616c47f1859263e64c84a907aa19f43d2898f050a4cba64cc78b25b925761ea98170bf617fc2c284a90f4a1e2c3c28ca119563264b4e8c8d0cfa4ddc9ad89530b962574c0385bead3b1e943c594192aaa19e42e5935a87bb0f543e184a907ba5a742ff85fb277226944a796cd191a320c3608c86ad9b0f5425493b90df61e94333c67d0e2e4b042378666ad3b32241eec47f3076302425486fb302e1e949dc89a7134a245449483dd1b5a066411e846716750f761ee8c009a8b1bec3e187110d0a5c64a90873f0e7a1ea4b3b87ed09560abc07d85d50ad25f4420c43dd87aa12a4c0b93b9133e24f44d2894f134e25643e185ff105e1efc3de878d2d9a5a741ee81991b8236b4288976b0e6e1a14a9087a91096164c84e8d450d655dae661976b196d5c66b8c987b9ec64e5ac1dc7f9307561b69cb8cbcae9b1c7c3e189a5133e253c90d92a708de5d32c1dcc9330760f543e184a9191217ec64393b927164bdac1dc71f07aa12a42378c9330431f0cc0dd7ef254d605e66f981707aa1f0c25487a50f161e142ff85fb19ba05a466585c330064eac2e58ce3097e4e4633e93911109605e66f97ff8c062daabfcd7ef2fab1c7cbea4d7b8cfa199a5cdcd7b173617ec5cc4d7b8c0618246bd57e78e4e1542bd9c4590cce48a2bc1c30301e60c02bbdc98d19d95d3697b8cecaac708f411252f78f4a1e343c592f6a65b05c49968154a5ef4a8c20a87ef25bb172c4c651298dfe490a269c4d30aa12e0e0be823725ba1062491c45f17b51a4e9488cc687ab558c3de8d210f7a339c1ea89a70f7a2e0c9cb8cc487ab)) (q (ReplayFast.packedGroup 6 0xc849098381070e103c246899102c608749a452138dce1b541908381070e25c2796d6bf1b9925fe4bf8d1d1e5a109ca044f2d9a3a348c3188d0f18ae1edc37994731e5a325422e8cc9258e33aa796c97f1a3a3cb45478a8b271d0f161cc845d07893cb662b959128e618c4687863317ca098c75f86b310063b026e7cdcf18ad3bf671785931dd1373e1318ebe9aeb3b0477e82f91bf927de7608f11077e39124bfd39112fe35d433c879f0c621e246878d2318ae4ee44fb89a712b259dc12c81dd07c535d633c83b32b4235d26e4c2c112e135d637386310daa343c69193b9134e2564a0b8f2d17c935be3188633162f021c04286b6932b18cc31a8b1692ff18cc31893910d6619e468e86dd0dca0d9c165929d27fa142c28085550f3a18c431985e912fe37246e68d6f242636cc37a96bc92ff25fc6e78d750f5e611a4bfc6f30e1e1cfc4bf897d12c221649dc8d79132a36e2a78c1bf08a951ce318863328e6343aa60cc1506d22f92a3cc6311a1d51ce33d8d16a8a31cec77e54258cf65b629c8cd1d28121e443c493911015502642586310c66343c68b867b2fb526463c8879f0c6618dc151840b132212329fec10107264fe63c8879f069a0d2420553d58c6218dc18693af858609f29cece9f2c0e3a1a9c8c613101d4e3e36e86e50f3e1b547d453779d2a37c473980f102ee60e29bad51b01824ac29b7c80d0a1a4a729abc1292c254cbe3c886310c661e2435982c1101a4c4e28686b6907b1f8423e883ca617142c3b852f78db61b8c3b352f384525e949fc52dd81e20bb60bb822c836b0bb40da969ea5af145428b8cb6a56b042cb7552998a124c2a938c65d0d0a51e44d2526f98120da45ed522b8da65092910c1af08f60ea40b4845103ae088a89ac50700c544a638087a70d02555c98a4fbf8d5e1ac40474fb58f0a1e2c61e4fa7a0b214fc9044ea18f4e61e26d1c72b0fae5d2a6bdd35722d5351627f85090aa1350e96788e7304534c634d97549a5b0b54381984127c532ae023966c99433e9c7df83f11f6932663bb979c987b015402c85c884f309e494e4a5fa6de033217fc2ff016d296e52d8a5f011d30ce04997388a8713f4937857f0a861bba3fec0590ff930b63da971e9837161cb874c1988be0b542398a878e3e1a2a4d7c71705aa1c1491049ad8e065f924c8c40b0432103a473c4fd09bd1ef61cc87b31d4112a63e684a88f530a7ca3147a58b0a4eba3bfc0f52e091df608083928d9b207441289a7133e1b34af3477991ce11123b9c77d0ee61ddc3bf89ae8eeb11bcc0f47718c6618c435c46c1a72e3d8ca00469392b2505a345c9ad0d161dd4915468ba54e1dc44d64667b04661d4a85465d8dea2092321c2c704f9190639186330e0e5facbc043af875e0bac22b45f58bea25b2255d0d703da4112254c719253111fe051803887ab5304bf994f110490e6e1148047008a0f9a179c70b26e90a1e38a86f51046269c465836912de4f54a4442298f0a12a411483d5050e0bcc23f87c70b9a0e6c25593b9134a253c3d485fd2ab22dd2255c3d5095212ac32086851a3519061ea82f3050e12a43d285cd0f8e1fac4cc89590d2512ae114884704521e1496a439b8956197425483d505e60a1c2e6839b1a0512ae67e8d0309521bec3d283d5050e1f1c17985cd0cfa55821cdc433073511fe114848908fe0f5414387c705e6173425487a50f0a5374a9a833f2abe4ee223fc3d505e60a1c2e6822909521e94ad7848929ba345423f8cd8873708a43608d2e867f1a1433e8d10850f0a1c34582290c82121c244847d07aa0bcc254839b132233b419f82292a7e33fa19fc22909122dbc237822908fa121c39080c907aa12a434286fb05e60ecc3d293b90cce52244d389a506da2564494894f095654843218041067e27f42ea87f10ef21ea219fc963119612a41ea82f32e3208a4b9f833f0d821ef24fec04f262526466038c012a7e5c64607439b8736180459f439b87360f763008b5287371bec16b8d26850f12a434582290c82121c1ea82f30f0a0a1c666839b24d10a1e1ea82f309520f74b8c8cb709520f5417982292a7e5c643d2939d197a1a142c293b9134e26944ac89571252253c3f88287181a281c3878990850f1a149dc89a5129e161449487f1134e255c4ac8715050e29d44c843dd87aa08a4a9f84a905e6335453c8a7b07ba344433e86c919851a2e114864109121a2c5438a8319ee2de468a83dd12bf33643008d028d1712a41148641090e122423e82f3192633dc5bc8c132a7e346c3798d030e360b5c3149667198d19061ea8229095218a43c2963d0d16190467b8cd9305a1c4c37986852a8e53746098d151a061f1440d895f12c6255cba792b506561cfa4afc3d51332180497b8b788c8308a41ea82f30f0a190425493b9242a5374386895f1a225c64660495f87aa35ec25447bd991a0b5c606439ba77226944a789a712b260a4342839a8d171e1441e82288c83211c4fe44ab89561a2c32042f38f7a12a467486fb102e0bcc3148c8519be306460295e712bd306666f87850452122c5b586010f7b337c3de8229199656bc5b547bd8bfa306466582290f0a49a44238ce907aa12a43df87bd0f4a1e2c66e8c0519ca61c49658ce30f8a1c3c9dc9879134e172c4b192d72ee530662548ce90df6205c11486290bfa306c16b8cdd2a7e) (q (ReplayFast.packedGroup 6 0x583e75995eb048a4dfa6ffc6310c6e51346f8803b1bfe5672001c2850f3e1e4420a840b11b6060c07396d91d2a5ae43118f43082a1e7c31886370f12583c1d9800301f203d474a8df1289a074c1f157058c6218cc2728f492c0e3d1caf4861d258d236e20a96bd11b55b6607580f11c2e37c410e834d0142039c06e56cd89ca4b1c27696cbaa423d02b5ec79f0f124f541f28c7c91b738e40bc82ab1d6609141df82891172236c20c560f855631f47598245051222e446d960f1d2a073cb5e8e392d7f05e420c56bd98fa583c0e88e94ac1f3d0c07c817d1d660914af582ab009e18c431982891172215c272960f2bd1073e1d98c7d1d660efc0e756b9ad723d1c3f48f450c423d22b5cc7e30c6218ccafc8f4880073d0c155804f083a236c47088b90512000c12292df1d6657a42748047058649647a041cf877638e40e78f18ad3b074c78c567781ea59b60ea8df0ac271054142814d291d583e7a4960785961d7c35b55d582ee04eaacec1d905de02daac3d3511e81513e17e944eaa9306b495851af99f6098c5ed467f82fa03dc8d7837286f72f7433d867f06f5383607580f71c19505e536941713e94cbe3c88789265e202aa9ec67d0cf63462a02d40503ca079c7014e2f9c9e0484717552380a6015c1b254738e7e4aac32e536f8f2218c4319878926de202aa02ce4b03f2381a9ddc0450c6e18d4054812300714e3e10e8132a71735bcb5c5387b07e1da29bac79f07361e249ba5305a98234727a6cf4d1eb2198476a4f539ea63d92963c4f309f23d1275bcf410c7a3ada914cdf11bf2164c6ed4f539db619847a94fa98daa1b9caf986dd011e0e249c99549063d36de1648db69dfb56747144ef59eca3d2431e8ec09d6b4e3c74f4e478f6a4e2a6e7cefd1de9306e72295d31cfd25fe373879f28e51dc631886330a1657523b3c50d07970b2c3b841d98c6218dc9d741c385f23afa0a7c6310c66070c20a8d0f1a46345c37d87af03b211640a78d21183620920a7c1d908b2348c3188d0f0df62a2c547814f03861d9c4bf86dd0daa109c2158fbf1006315c982836707120e145f28c1504c6505c1688eb483b32a2c6918a8f0c62343c0a781c312fe0764b08842708563efc62b83cb0712391a1e5c1c303b2109c62b814f100e584469186311a1e105437386d5063e2f941e5922c83b3348c3188d0f0f5e1bec3198d170386105469093bb270d053e691814f03861d9c3188d0f17ca0764ac88dce83b318cc68b86311a1e053ca9181c3082a1e7c31b8789084e108c690827d07d24e1c22c9832829f1b74372879f0daa2a3c5458fa92a46070c20a87670f3e18c431987891a1e345c0a784271a424e1c4cc899312b22164b3b922904b211641f4414f992a1d9cc1a8f2b029e072c73d414f8ece3254c1a8f2b029e075c74f414f8ece548c721811703323cac0e195910c62343c3d786fb15162a3c17781772a7a2decac38e5d03b20c740a7950d258e22446fd8a712809561e54586331a2e2a3c3b386e50dce18dc31a816902c633e401c80c101660364271958719b554f60f481e51e7a0fcc72e552383ba1d9c373879f1e56548ca9e81c108aa56ce691959fb06a3252a9ec7670386564475f8f2b0dce1b54a9e55238ece3cac0e186e70daa0f5c6918ebf2a4654f66fd832505fa2f92a91ca8f008a1b9c3cf86370c6a562c22a8c9508be2f940a380c1007154360838313038e11b4a1796eaa8ab37b478c85271e454e46318863509754e2e37d92c6a613567c7224c1ba7164e1a525c42b100654324c8cde11d0e0be4740444b86663a0a0e1d5230386112c3cf8789132207741f34a399c9238140f68e60943b0b0415141d98f3a1b9c3cf86d50c6e18d419081d90182071ca2a4991aa46070c22586e70daa4c2462b8d230c62343c3b38be5282e23ae4a689a52459112e3cf86310f120f8c687953d1a45070ea91960f0dce1e7c31886d50f124ff40e183e31a1e348c5458c571c560484958844b1d5e098c5f280c10649112e62b8a8b0dba1b943cf86d5306a118464a8fa917c9070e0e184690f3e1e444bf81c32a460c4c909840b08de0e049fe8633132212341cd8b2b14722c6450e8a4b02d2205c3d9941507322bb44758c1b160d070e9fe95232c1e1e443cf8789089611b41cd83e70386051c0ec934927f225749c8840aaabb0af44b8444ba7ea2a549fe95232c1e1d9c36e86e50dce1e7c319863508ce112c22b969f2b660e2ca248107021e4d2409081672aba5ab42aa8362ab670b2c0ee955c8897583c3c8879f089635a4205807b2f115576acb8c56aaaf0ac415a8ea8aa4709643b386311a1e60f4691476792fe1e443c486790ece548c424880aaa93011c37386d5064609cc084808eaa7b1b9c36a831f18ae391e7238be4a61f18c431b804705864c3c13e55218c6618d42db84dea8f33a9c31e8ecea81335a422b4991ac1e1e443cf8381070e0c4c4b8899108153af658c867d16491d9e31994790ece5482723c4611c8d1d9e33c86d512fe1b74a0488490ecd0f2e4d288d7134e25643d786fb08c2098c75e86450796164c6755409a812548e3188d0f0c66548668b867d1a4150265478a8b12fe19e44249408a8e735a422a54098dba1b543b29303021e48ba9fec7910f3e18cc31b840d12f2523a9c8c21d09194e3ead98e8093231e44373879f0daa) (ReplayFast.packedGroup 6 0x532c1b98f41066613742a48e1691b7032c7838135051e3accb5e8ee9056a229c1bdc8df2d7d0c4e4c987ea851f229c46f81d382f25852065c0cb1e91033e37e95368197074c1478e9502ee033c065803d0c66493c7a38ee9056e03dc6ff86e70c621b5431981c9039637c4191831306f62f7a3b8c53309890de60e58f1886ef024c05b42f7864211b2147c1bf019d074e067828f264e18c431b81d31be2010c051944d038e3acc78c83c103763a540bb813b0226045495880551ca9074e065828f14e20ddc17b8e170126074c05b42f786ee0bdc06587711e8e033c147932700a65d340548eb305660de474a8177296204ec1778113022a4ac472a8a952d9a257419488db1d9d0de63b887910f3e1e240c8861f0c46494c40492e486ef0bdc065810f019e0a3c99387910f3a019407880e902763a5470b8113022a064410780a91caa037c0b5861f0a9216fa198c34d2c810bde1d995911d660f0478c81cb019d074e17781d2819f0bdc0678e95051e39cc08b80cb264e04ec0bd861f1e890bde0678e950766564475983c103ae3c62067ce73019e37c4065828f14e257bc17783131dd2074e164810f072a1d8c7a440cf9ce6045c6ff80cb051e4c9c0e98e9502ee04ec1d995911d660bdc06782af05663ba43b88f4685ef032c319863509ca01a417b930b1e8e5b342768e552d723d0444a84dd10fa14cc2a496471c2d0bde08480431e8a4b1cac384eb1e8e061c7a082cd24b1074e1988ee903a65a7408b828f264e04ec1d983c12b223aca0e9c19101960424021828f249a05ec0b78f451caa142492e8d5f1d9e0b1475981d31e320bdcafd43318196010c08b828f264e0b24198813b02f605bc7a28e550a12357a198c6370c62513475983c12d39033e7398117051e4c9c74a817702760eccac88eb307823c64067950d1dd1033e01e8e9502ee03dc43188a70ea639ca065c135007a1e743cf86370c6a3d0c1bb80cf1d9e013c44b80cb1dd20aa44ca8e9502ee0cc479a837906520ccc70b8053183a34f402180fd014200e49c780dc9a7b30744ca80cf1d9e032c77482a9009e0ddc01e8df106264dda60ec0cb1dd2033c767803d009e225c15489951d2a05dc7a1837706623cd41bc83331c2e0ca460e8863123e086c9ae937886f33d0c60e837706f10cc6154804f06620de460ecc1d1e9126560658ee9051e225c538966d0626522cb8243138c6218dc17782f9290e3aca065c28f249a033c767889714e2265470b80cb1be2024c1898e95016e0bbc0ec8fa91d650c4e4ca8e17019637c4049828f019e3b3c44b804f06ee29c401e81772b3a3acc1538863114e08bc0f98f352c1e34f2065c9951c2e0b240678ecf112e013c1bb803d0c6218dca2681071d660a9caea8313038e0e2c73983290136074c74a817703ce218c43d80caabab18dc318944d1d660a3c9938f19078207240ea8e731d2a045caea4995851e225c99380532e9a3accb9c8e9502ee265402180a12562044c0ef8f192ea70f0409d4995807a033c767828f249a225cba68eb3054e0ddc02797391d2a05dc6f889951e325d4c17781cb26ed5d4e75982a702020b241c5832911b55d3602982c9051e29c43188637008e564413e944d07660bbc6f894b1291605bc73993571ca95ce6147924d019e3b3c75981d51be23ea60eb8f19132b0bf4afd48979e8603d407c8df103aa3a52067c3771e860afc4b880cf01f603bc77483491c2d0dde2728fa8819f033c1fb8e55022a05bc6ff803d2cee4daa067c2bf12e20ca41f88f3507ee395431886372e72225c44a88d310fa0ddc77483491c2e0814c2c80cf1be214cc29c944d1e823acc4ca82b31e8d0dde15f8971065218c43198637055e0adc7598f472c2209f435982ef0e6e0dda147c891051e5ce61fb83f11caa3cd4af681ef03f63a54b82c1bf1ce55ae672a86330c6a13947d4958726163d1c2768f4109ba137c2a4859d1c2e081c4c0530b859a201c985558789ca1e443cf87970c661e247a284eb2b56561a7d4c6310c663d0c27a95e91e8a201cb2c4c1d8c6218cc39b873b1e8e200c359428f9d9e013c45d88a5007a1e4436e86310daa18dcb5c805507e6061c420814f1e9230747a396cd055a0a3c3308f412e0a0a241228eb3008e5844ac882c504fa0f4c4258fa91ece13fc7a187691e8a51340bd8df101ea217ab82cf350f221b74420814f1e921b9c3cf832906720cc423b84731c2e3ba4164810107261d8cb8284572e3f085c9c657059e862d4c1088e9502ee5b6607c822e851f3cd4319828f051a0cc423982451dd232347598c7d276e076260ecf350f221b747a48ecf0dca1e7437386310c66200c92796592bf23d0c280850d1dd20d747a085510b7e3d1419885a10a6e3072b5cc8911caa05bc08a81532cef167431986350b4a16b47a298671e81583e1038e1702020d34b2081fd1ce557ae02782ad10bd37fe027804d1d9e0fdc72a41cfad723d241428dff2c1e3d1caf582ab082a013c3c8879f081e5b343118f43039e1074470967725bd583e085800306520b2c7a4875f072537fe00183290556013c31886370586513463e8df1076610744708f490076042c1c9875f0ec63d0caf480f525bd000e7a4800302fa060474a86211e89000e20a82850006523a46dc04f2c1d000eb8288db008a0aac027805502424ac404880031bfe)))) (q (q (ReplayFast.packedGroup 6 0x44c6ff88b511b618dc318944d00b60194034806701ce000c02087910dba189c299854902b63d4472e8ed91cf63afc6eb849106ea3acc0f582451c86210479e814f106220cc7b2876311fa04ec4418889120e226c42688b3098a027c04e80012c4616a42fd896d0c7e069421d88d491fb390c31b8631289a3afc1e0959712d23caa0adc6371bfe18c4a2680a1029a14cc2a480e711fa07ac0ad48fd916a000c3c886dd0dce1e7c3198e671cca392473a9625048a3acc330890f1082115c7378c8d117e053c23994f282b718dc6ff8631289a02840298043256214cc2a48791116a019c073800309461b747278eb3108239a40a780dd0652056ca3c8eb72c4a198447e415b8a92014c02180a125621e443ce8631175e17ec5d185bf02b64a641be947c9d6708741a680dc9c9f1e743cf8e4e9cd302840298043256208ac0b1822291b7142c46d414d8142014c02192b10f3a1e7c0a68e4e9c1b38340a84e2f89221312706c895121a13126ffc0f701f21e743cf8e0d1bfe3bb402980a100864ac4717814d0392393e0ed81329c5f014c02180a1256238bc727847f1cd207ac7599651264e22941184eb380a6010c05092b11c5e04d400184a30c22373a74ac0f12ca250ccb484e73822e079c93d4e5b89d24b7a72bc4ed25bd39560a093272ce538e631886371d8a513471d433182020cc23f9c7f310bd360e08b88649b031cdc1ca4d7f859a4b8a6bec7910c6218cc3c48d7f1afa56b46c1867b101221246c0437580aa0dd270bc1e70eb937fe07b80f11bcd37c60bf81711cb534f6028804f1da131e60be8f0c92e30a944b88e3a98e303e4b0549f38c6631c44f9953d0d0a31e263dc6310c66581a60ec3b325112a5674088b51d06091408980a101fa38a43ce879f1c9604cc0e394ef1d1a220cba94a23859a49aa4f9c63318f631c21e5c6dd0c621b5431986b307961daa4cac16f2931264e29f8df491cf06acaa4487f917e21fa46dc6310c661d8494e4003a722000a469c5830b3123467b294511eb5233e46785a10b4a395a467cf4f0b5a396a43cc1852d0511fe02a812908fd1d4e43c80b6802b223cbe44003800638e40e88e95002a05fc7a286131e9100560018e3903a23a540ed8df1038a39cc0ee8f19002a57bc53888a501e21d4a44bc0f12c6921ce3c8879d06f7015402c85c486f3014c9f2437582424ac21b9c0532775073e319863511cd032e538948a802b0bbc17e82fb1d66076477440038006032c7838135056a0ac477496bd1d65000e00180cb1e0e05e400a8e55022a0dcc6f883750276225c0e7437581963c1c318863707660efc1de8eb31e320c641404373802a395408a80031e86032c78381790c6203d40e7813b07660efc759927f291d073e08a804d1e86032c7838179007a18cc31a88831112223c96f84e509d23d0426f859d02a500560018f4301963c1c0bc803d00aa0dec1b98889039e21cc70b804b10be49341ba8eb3077e58cc09d8e7302260054132847f1be20bf41bc447f8c6e18d4021847e86eb000c7a181cf06f6032c783817910e6385c1b98889026a1e7c3c4837507660f9409d8117039639ca1bac0cb026a5af4774804b1e0e05e401e86310c6e49fcad082811d9e3d1c177837490e7000c7a181cf06e622241bd805501963c1c0bc803d0c6218dc4678ee911a23acc02393571ce6045c09d83b3077a49fcad082811e323b3c7a382ef063257ac6f88a7110e523461b98889119e3ba40018f43039e0dec02a80cb1e0e05e401e83bf2c6604ec7398009002a4d5c42f8043249a37c417c8264919f032c78381352d7a3accb198e73042e4fe499441cf81963c1c0bc80e701f603bc07a80f91dd2385c6f88e95039e02841088ecf069203721b9c003112e0dca45ac2bd069225c21b9c03d00063d0c1bd80cb1e0e05e496f804f1d9e00240658f070c620dcc93f8eb3077e288a1bdc4e509ea13a4b658f4486e70ecca7a4003800639cc08b80cb1e0e0dec1d9837286f7032c0018e73022e3c1c1bd837386e653d2439c09501e602da1bdc0031ce6032c783837302f204d401e87910f3a1e7c3cb86310c6618dc31a8789077e0ef47598f19008e5af413f95a1256e0a0493f83191dd202347a382ef1d9e37c4079804f291621bc43194cb2d9a3d04ada934e8007000c0df8e948007032c7838179026a000c07b80f101d63ba46f88e172d7a010c0e3805326ae38ac72a967703e25262001c0cb1e0e0dcc318863700060ecc1df83bd1d663c6402392b7050249fc18c82ef1d9e37c41bd80b701224ac409496131ca90dee437887311a6264a1b9c6310c660a9415c82b51e8e3ba43b0850b0d6d000e0658f0702f2234411681f71e6a078c319863706f621bc4678373116a25e4767800306524ca40fa8e16916b032c09a879f0f120f9c7598f0702f23ba446d88b5039237c245ac03d05f202dca5889f3002222d442f48db8dce1b5419081c7063d0dce06581350c6218dcb5e8ee911b60a0493f82ef2b323b3c1b9832906664e3470b48db819604d47838179007a1e7c31886370f120f9420c94f511c20024007811525be071c72a96cd1be23d1c05b82ef0c850dee065837b1e0d23460658f07114e22a4468828f1d66264c1d988da9327032c78381352d7a3ba415a8179007a18c431986370c6a5684140927f04fe3d1c1778ecf011a) (q (ReplayFast.packedGroup 6 0xa84b24969701b6542c967835b05ba1d841ca4771992e3d72325c6f52581189e23a839908ba5fca2e2c22907425e92243c47f011e551c5338a8b0c0626fa23fd54700aa014c02c9219090e11fc565855324821b642d48b09154e11e42428a4d13d617f40cd8af10fc217247da8575280e4eccb5b8b2316522b64b698b1288ff551c243805300aa11fc4f58485131d16a602b80530dda1b841b2448780a6015424385a90b8a121431382268c7f2ac42fd8ab48c4f08f42e2c5c5139e18144e445c58c12182c55845a980b2015c02a87e10b921e8420984850a931524301860b156915264e485ff13a5121e02c921900ae014c02a85530e6a490498e933d0db20d941b3846f090a121c3f085c91f6a4ecc2a48575280e5adc4ef89e72a2e275a2a4cfb500b2014c2a980550c0615d4a0396b715fa2c04a8b8af4890f121c304860315b9121e4e785fb13a511fe3008b088877050c29c974486f30404bd64375820613f42a4857e86e75414a4f9632863b305410fc47517f904960778124839f1f6c93441c78cf654da0ddc6fd2ad5053629f853d23f1006e000801b029a075472541a38006128c984415b8f861ec4a3a87ec829b006c0ed801b0392056c00d804300020194073800309461e743cf86310c6e04cc034814d1c52381c08a80ef01da3a647438509289a236c3138e811d6a3a0c0ef8e8d078204eca4f962282b7006c0ad81a303760754000806500063a747148e071cc2164c08a80ef280a04f474c88832b56073c44796091d2d06ee31b8631289a000c251878900021e7c0dd81c71d3a38a47408e071d1a0fa42c983c101de318474c88db1d69068e31b801b0c625134000806500ce1e743cf8069026606ec54a415b8f3a006c000879f029a3a1c0768e072d4e01a20a6c1d5003501a602186370c6a0de202dc5930639006e00d805b0c2203d40008e990c423d6a02dc7910f3a170c000805b0c32185c751405b80b6006c07480f500021b743728e991cb238747ab823d0aa201a4073814d26d239da02dc01b01d203d40008069000618cc31a81cf2d5a3a6472c8e1d1eae3d642d2823d029a39dc1b98e3f0b2635f200dc0011bc2006c6fa805b1bee03bc6ec823d02b5016e30f805a82b7006c6fa80011bc201a40ad86211bf9056e00184a31bba1e443ce86330c6a37e42e185a52d5a37ec0a68ddf06e648a46be414d8b4a000c318811d03fa57145d184ad16fd016ead581ce803737743c8879d097e006c2e485ad1bb604540018491097e00046f084a300b6078c21d8537132637dc6ec861f041e48a4a548dde80b700046f086150b5a000c248806500d2039c25192291bf22e642ec81fd040e24cc6ef8dd9120e1dc49b4401b800207446f0400180d2000c07880eb1bfe0004af28dd911b622d46fd8de5029a37d424886610036377402d8ddf023a07940ad84c929be56c20adc14d0b5a37d202dc003029a37d424883731bb607c42d6864b1301006e07880011bfe579446d8dfb01d6376445a8de5029a37d4330805b00a64d5c00d405b800618c4319804702b62c2a00dc00101e237fc0758dd9116a3794af288db1bf605346fa866100a6000c3c8879d0dce1e7c31886331bbe006c022818300b637b422a8c8d086a37bc10e95d90b7e4a640f582c31772056e31e8de280b700040788dff01d6376445a8de52bca236c6fd814d1bea198400186310c664f546f1863d1a0d006e07880011bbe37fc0758dd9116a3794af288db1bf605346fa866100a6039c00186310c665dd49ea8de30c7a006c5858eb3256237bc0f481631771006e00080f11bfe03ac6ec88b51bca378c12280032bca236c6fd8ddb022e05346fa86610922016c03480410122056c6f781e90036214c48888a12c4a13242fc81a282b7000c46d8dfb1bc618f46ed879f0c621e2410e83f31bd20f9c0f583bf169900066ff80f901ce18c431b8043289a000463881df1d76028479181c91cee056c1ba8eb31c7e3ce41e081e924f9056e0008c7100a6010c0508e4f2561000631b8dff0c62513407580030f2218cc3c488db00023884704863d02b6386431f85a91c3e121c02b89791c2a087c23f83f71c0a203c70788d503d21fa46b68bbb098605a46d7421f9c2a387c70c822b00061e443ce86311c0617142d38e2503de38045d1958b043d121e07580010b52056c70c80031bfe236c71086370c625134704863d00d2019c07387910c661e24705866111aa121c6e286911012259c3b1924d1b6e0bbca4e448785921b7437387e31c461d8c1c98365090e212a46ace1f1c421e4431886330f12203c70787e91b8916a6075800102b638640018dff11b6388431b8631289a382431e804301ce18cc28488d50c4e382c3308b0d0b512356284863f000603ac000815b1c3212446ff88db1c4218dc318944d1c1218f4021806901ce1e4431980550312023c15e8e0b0cc235ac419857f2ab2243c0a78605099120ce12280672c5518fe000815b0dba1b942ad462780ae16a698393fc887701940348e0c82b71e443ce81cf02b618442e1415b81d637fc000800311b6388431b8631289a382431e84fd013e548470f8e210006056c2c981db1c01056e31886330aea185c6c793411b1905362a4809e80030724029804301424ac46ff800125d2058c727409f8c6618d44454001829a014c02180a12562) (ReplayFast.packedGroup 6 0x27743388335066e1f5cbe3899f10451f5e00f81c700f601fc1c98eea8ce3007c58e8701137e2884b1b97711491150600f8b1d0e0228843d988170e4201ec040842d0afe26fc00e81c701c2011c75c90190192277498a89a7133e5d444da83371492120c8c2432f9506008637b8a21102e1ecc411855f0dee1c84289807b0102007c216857f137e00740e380e11442008403f89a7133e24644ab87410e7a19e419785411c3612fcbe3867106560a8c812432f8abe1bdc0228047066a0cbc19997c71da63cdc71e8eb907e20efc784442d873610b4545442f8dea5eba216c01f14f22a0cac28a21038e281437a846f2c6e11f451f407d8f9e2114934401f94420e6c545807f00fa10b421781c7003e0084023804915061f5c536870711d2196c15187850f1a103c205953f2a1d1f5e4e5867900fe020431c86b90fae28fc4c2875f0ea223ac02180471db91f5e3eb89d0939727544e58a3e93ab1c94ab649cb8fb6272c53689d18df6071c50296370e4a11bc42049cb808e012453348438e4a5dfa216ca8307362a2c02485f314da2944421842d0e1201f403d807f01022aec52d48eb93ea23aca0b49c7a36e3ec417e9176937f0e6c545414d829a414429b904e9357255c02380492eee1964378968a91ab0f041df8fb28a470e64a46439b87362a0a243c45d144d0e6e24385230752271c46a846f0b8a397c1cd93b713f1121e2438523154e271c23b88d507521ec42378711008e0124a0f8a21137e27d40d7836913565a7ca448a6d0db661324e3c487138e272c4e88ad3152e560a4e8ca51138e148c2439397133e486cac192a90f962b9c91089e30c062bfa4e5c7a70f622b4a4e3ca5100fa01ec03f8081138e26c442c939714b5271e24392a9257e1f2c53085232442291c4e589d913a217fc4e394190cf21a6436489d4948f180c3058acf15ee2acca0c86790d321b245794523838e281424386f5150e148c2398ab68a47148c5239397133e48fc5578a87890e1bd42e28459144e28fa522c7c32751289e2398a868a47121c37a8a4508e62a1cb1b84590b8a289a181c4610e0218a413188eb244e48b44d388c512da148c1814ab7ac6e2882554c7231a612a1e16b8a868d17117c3454487890e2352474c7071551121e53c81c7090e23a472f8abd133e48fc5028aaf947e2abc51048e98f62071c53e8a05147e1f0c94d847313ea5e744d888e9282a288423585c4890f2adc1d484870b8a0e6c23289f988b210543d881c714fa28144fa87c30e3e1c0ca1a93a9134a11dc4a789bf2d8e4884530448794fa28842439397245a27d44fc82e12be61164a0944878f86071c502899f24365f544df9221090d2ade0e38abd133e486c55b8a04957b01242f993b914d92ade55b848695772a444fa4ab7a4422adc3e497d5137d2ade91089bf0c06182c57b92f515652abe23994149553011c0249824954f071c50249f98e1227e2552c4692dfd2a761148f12952f4a84bf84a91895a2a4254ac7110e7d2a469168f63244d071e03e807b00fe02040e34a678e0e195a526c3a1073528a6026936a938f48844e349ff85ce50bc1d492cb05421f7ca85899a93f71bd441449eb83fa3f7a4f3c5270285277e309883893af44841e09144932743b4a1d90b6931f1c0c40b85152e8e0bc43fa496982fa422a4b3c0db263a542a46ac08100fa01fc03d8a5a88ff1bec38189fe86a7024c074875330b1071eaa3847f011e071c56b847f011e0d4c243ca610bf6299a1a9c4870cd6071c23f808f155211fc047954715ae071e243847f011e598c0e388d5004612140b4896706c217941a985c7074210ba1a9c3610bca008c242816912ce172c3f080470092551c15084dd0b924eac2c094cf0cb210bc1a98aa516223af447ec7b526b50d4e0b4848506a60d5e11e822286a7171422c8047009205a401182a109ba4eac1b0848512ce533c32c851f0fc217243ce87990b02172c0cc823d044e0d4c1ab93d711fa1ec441289a5133e24a449e859512d22a742568af292d35b6c54849678fc2103420487a1054213742e448fd958617fc58148d5838e121c335c0db247612140b497a286c31f840b485c32f1a1e84b9141c788fe023c0e38a972a8e2a942fd8a9c838f121c23f808f06c2071a2d7c2dd07290d86aa383610b5e2c1c56d8605156516be2d785fb0bf22b1a2d7c8fd15d90d86242954701b619ac5768ae90f620d84a6282a10d2e19e41ad85af15c919aeaa388d516560d84a62866b0d2e19e4592985b163d235606d84850bf62c0c3d88361298a0a8434b867906b62bec2d7c3672f310d8606d8023008e012426f8d43230e1b64bbb86570f761aea0e3c487090a11fc04780232a8e235426f81c70b5e1cd406d9823263a0d84288836712ce17ec5798af7230e1c5ca128afa92cf154c2ae8adf15c612b437e87b52a6e19ec8c38ae48b5f551c23f808f090e23540e385af15b623f62ff8aae8b5f551c23f808f090e23540e3802309be0124302858315762adc25687b50b5e2af435b867b23f616849ad45af8c0a2adc2568abb0046137c0248ec313f616bc2d088fd0be22afc35c867d240523f602380491cbe21245148263231516be25680490b5e2afc42491fc838f008c26f8aed16322c4458387b50dfa12b428a85f9158e036c2a985750aba071c58f48d5890a008ca62872f2432))) (q (ReplayFast.packedGroup 6 0x321cc148cf503361bd43d39637189229442c08cbb19431454ab29314992f4af426c855b0b1e0a7c20085c115b218749da4c73a7621cacbbf94dd16f211bcab695471826324c422982d0336347c6748cc70f564a5a1eec72b2efe0f745bc86cd8c0233621eed4dd08de4ec4395956d2efe18ccaa383dd18e62da459f85f9108a211c16b8b6d16ee2dd43d386f52c6e1b345a489d514a2163455d96fb16e131ce395977f2ada0f74300819b199636b465b43dd87ba320a638c2bb2e811d4eb3f80930ea515e62bc95a4814f029c0624c1785321a7c4f84b0b85c603040d693208ab7506495e82c1053e13643ef872d2e962c2c2df980302ce062456c8b190ab52efe40d983695031a943b24a4f9502293c5324baf8fa6179494f4a4f949e2c7c52c4ba38f9e2032591c7b116464e94bf84ba18a0615fa5ccd2af10492d363d88b228ca7194c9d94b2b8afa0e243b649b98e1221244dc8b0d16092ca693b96c4964b1a94b1c4b238b0a5cc258fc7b10b0a5cc4495891500760104380942a963b320422e8c4291cf57ec1e088b31112011a00ec01d11cd2c6600e9298962300746b4497f803a25fa586c01d1f7d08e600e82388ffb00743fe4b0b803a5c5a584c01d25f52c1e00e93f08cef007433b4b03803a525a580c01d26992bfe00e96c295fb007496c4afb803a3d9a57bc01d1abd2bd600e9028874f00741d34af3803a4c1a578c01d23451ab600e86ac95db0074a1e4ae9803a4fba573c01d28b12b9600e934a933b00744ce4ae3803a4d3a56fc01d26912b7600e922e95b7007498d48af803a22ba56cc01d25852b5e00e92b095a7007492e4acf803a496201cc01d0071023e00e808e958f0074384951895873ef417c9182816302c428f40af803a02ba55fc7330e560a8a55ec01d0a124be255dc6fb1a4d2ade3e9985493b301444ec47a590361e92181c81706052ace1d192f2955f11ac9ba47bd88ba1ef24fec03f13f92a9e3629726954b206caf34a4d8f5e2932092c04b0249087e23b821e953b1ed4a1c4a978dfa613a545c6fd177d2a1e3d39876927f1ec449f4a838dfa54e2023c16f008d29f608b95fc94f3139c717437986920de24ffc47913fd096e153825a80471f3c0114a738b1a5fa2536c0e930b1299e1d6976c94c308a4bbc4a5b84524f1a52ac2292a352946114952e87c708a41f143e984520fa21f2c22907c91f0611487c0841f083cab847878f0e1e243c58785079d293640b93ce94931c1cbb14a478452494251fc8172ea128863d99080940b206cba74a038e0e4d7a3dfc81b2e4919563df865494032124b2149f980ae38c24facc73000525d637b97288df3007428682cb12e902e6b138ecb0df1011e08a813a801b149c006886f0172001c009804693c72774337c66f26a12776114962e93b303e472d442d8a4e10b23ebc20702de04542d687d72bad27564e88b789397272c8ab820b202d27465a9845f1665272e0fb81f5209926fe00e86e7281126ae0bf817d0fdd268622f8b7892e70ff43d14919848a0dca1f3c22907cd23ae114928891d3000c6f785271e71235e2d696348fe700ec3f9487d83ca0542414c0eb1ce51fde7db8fc90fd23f1a3ebc87d121a033400984c48ef7124427384b28d7b0b143d183d92966193435e96590e461ea237fc4ef008203e40be885e8df307d41174671831e14142f887f7096e12641e745c58812503c20645418f861f246de44dd8f4e1ec46c4447f8f4e1ecc4d044418c0a182c5d0442d81e25a421e4c4ef09ee47ea1e2c03d00763dea1e1c709064605643718259270d0e6e37c82d106d20c0219bc45b05aa0e6413187b70dfe269c4d2899f12b2231446b923f244e0c04bc183c50792111427982b502f2360a19ac17502a10cbe173835c865b007404793070596202a0e3c7070d4a526a040c01d00aa4a0203fc7b126e6370203dc69d0ec9011e020852709de4e52022c6d30dc60c9200ec01d149a0e6c545807f14fa011c3bd87c5008a29cc23794dc808f105403f801d0b8a116453e8a83008e1ebc03d927114f101ee1cd8a8b00931f6caac4045803a171422c8045147e071c50282d71506011c60b8440808f011451f801d0092011c9e18a6c808f0074023804900f65384536407b93ea01ec03f8a8308be2a9c541801d045229b453e87070f4e29e4412871506d226ac4d3407f9cbe007203dca83003a011c02486f129c211fa022ca9d0039010e4d38828804721146ce401d803a2942010d05d23ee0ce48d0401d885a2954553801d0041007e29f91c6803b007c00e855f14f1007603d801f038e01fc011838f010210b42bf801d01c22884021804506d2150417c832d1eed011638282d100f6007c0e3807f00460e3c3908513010210b42bf8a21008a011c777908322e63bac1e183c112e65bb44be89a70e82209458e40218046007c500802114050cb60228043008e3e1c7d18fad077e0cd41998ca080470cb4197846f0a7a01ec040801f085a15fc4df801d038e038402180230092537426e814d0a4e14dc7ba432f865e007c58e8701144258dc524807b038e007c03f839315490cb600f832f163a1c0451087b3102e1c8403d8081085a15fc4df801d038e038403f83371c364c544d3899f2ea226d41c98a49205e11f41969048866f0cbc00f8b1d0e0228843d9881700f60204216857f0192) (q (ReplayFast.packedGroup 6 0x264e762899293cb1a144f2512f806606da896c6f72c6d44ae15a82a92255448e0998ad6a2431a14ae1448b81fa02842459490a10307ac840510da26245248778919224d442e0fa8fdca18b1cc4860c5572177154c28d84dea16703e427b9552a15303e411788a71152218c4ec83c8a10307c48545065808203e48404f95809a4192761c0f71f29264e4c98ec31fe2081484f40ed81da3e52850c1eb21413e960bb8fa481db03ec076508b946200dc12892629f7f422c7df50af8c6e1e8a846c03109bd422e27784f7238542062779552a0ff41fc39d908ca0d7013c6f9506580a2013c8625061a49a09a27cdc057057a023a7cbcf9b1f2d275e4eb83bd077e448a828d0c90a4e4332827d143206607b48685005a28607948684eb9a00a3ae4857504985660ab48b6502981ea03a482c5025807a5782786c2b91e1925a672d8968a03302a410d81b69dd305e40bb816f21653b767748edc9baf375c7cc43779f8a0ddc82c4fe9abfe02dc04990529c37014c70d4fc7acc603127dfd1cf09e646fa762cec31d8a07cc0f78fdc9ddf453c8ae8eef21e6459c0bc84029f6f260c4f781cf04293ed67da921109da48227dac4f709d2482a7d5cf8d1f5616b47174f779eee03c407c8fac9eef3e6407a913e9edb3ddc7da80f501de3db27dacf9d01d240427bbc0f101f203ac7bb4fb3a1e6405c0fc90be9bbb1f546ee4fa9a0b207b48714fa582fa05c48304fa380a603f40474f95a8da51a48174f138a063c4a3a2d007040e42c23a1c23f0482023a35fc7450d7e1d0a7c3c6f50f4e51ca7bad0332286421c41491009edf2f6c3008bd49ecf2cfc604860118053c4e0848f12992f325c5e94f6386d230427a8c72f2e953d3e88c916703ca438a79ac1771e693d261d083e681db03b480844fb80b213ec0474f47823a07f4ae34f4583da42a27a1c04b1fd1054e08a81529e8305dcb3c81408917122c0704f3d8846020279bd0e503da417279ac17b02de42ea78cc17102fe419253fca770d0229fa789d6632355395e0288e569cab05dc72a4f0d89f257c2713c1eb1c4d1bfe99386fe9e131c2c4b9c7bb246922063cc878f0a1a14042df440389de100a3aec5390eba220453c4651a51208a44b943d184520f443d144bd8ca212f2783c30f2de13bbe028804f225d3bb67768eef056e0aa48cb4eef9dda463415691a69ddb0aac15c82b523253bae8cc82a923513ba615682b922553b7689982ab22993b4ea68877a9da306243fe4c418b4e5824a6f84ca97ef3104636847317ed3b3eb44841896030ea45804ecba01643ac0fc90b49d8b429487681ed1ff53b0e76181ff03d207ec7ef4ec39326079c0f28fe692e716cc4b94ebf83d627ae75f820113d53afe7f88207213d3ae6835912f1d7244b210ac2152889349e7a58593001e005c6934ebd85520ad48604eb989ce1f5a75bd6fd0f451f5e29f87d69d673f1c2939204958714f429b9056801b13bc00649c7938e3e945614dc585ae3712584c7bb16113a5e2f286249ceb4d0c573468b85aa1a2a60cc70318312c660298b188faf03a43eb4e7389f20ae43f4811a9cd313a4b384e6584a609ea72fc2b9007a05e4a654e5b82f605fc0c0906e9cb32db4727cb7b0bf62dba724c02d02c6037271fc03d2bc5354e327924497a305fc6a9456989de2f442b44e3d821e1d84b0d4e3184a20d2c283864f24ca59741884e2f822a595a710d5012acd387e40b95149c3b442c88685271f29386e080808e9c1f383c7c380f91ef5383e07a80f120e9383602b82c1011d382e2d9840e98ef55ecbd384bc8aef15dc2b8808e8f731ed43dc8c769c130bf431e8bdc9abf16946af4e05a202446439d911c9c071b6c36995229bff531c93289609bef11cc5104df5874a09f26eec229084e202a6ecc037006616424b0c3a1084e0f9a2cfc7c712c2253ca0886630b3e1faa6ebcf8d03da3dba6e2c71510b936de2569345280136be87185271f1d363e7cf915d0a4e459a6a1cd43090a1bb456c829b2a15362634b97c08ce70a843394d8387a609ea6bec507093212e26b8c095034135b607896289ad300ec07992de9abf05d42ef93310669355622a94f70f3e0ec45834d3183fe0d4a693d6930a4e536a64bccc306d23002639c6310f761e8a610c3a107c5274601e817701ee215a4b7c0e92e6e29b2339c72d28c6135406d848506ca0ba41728b030072058cb91464585860f8a1eec7d10d321eec40543b78c520f041db96d70c890db6abd963b18d216fa19dc36d067634521b6c33b0fb60f741b685fd0c0219ccaac8d132a8e211403e93e71aaa30846b8846f08fa179437a8c8d281a58dc62e46738fb655643d383dd06da180419d86730676338a339ccd31a225fc4398899f2ada24f4646977d19810f7619d84892efe1c941ee87a70ce617e46888cf102d2338cbf8899f127a5c0c0cc83568ce756bc19d8cd287bb5f3419d88451a250db65b9833baa8e1f6c39593b129ba5dfcab6846f07ba31cc64b85fd13822cfc5a989bd108a211c16b8b7716ea1e9c3e386f52c6e19cc19d931516cd0cee38a89a7134a255c19d894f0e7a0dac1b687ed0fd613d4464c1812c5919ce5a986f52c6e2d243d386790d0a19cc5b8828527ba2ccc4e8896f1192197264bd4dd27621cacbbf8da3192e2db46d193b129ba325c422846f0e5655b43199547180e) (ReplayFast.packedGroup 6 0xc5455f89c5215e09fc3dd897324c2201c0db8d3f012211247f1896b046e5b9c45288a714e2237c05b841b077a1ab2224cf6d0891271630993ea92d73db47a191592dd25b84b7183bd1c7e0aac75c47458a2a01fa356c1f51ed10c569fd83148793042c1c9838d037a533205ec3c9017a184c9f3802304324d9437186d3276249e4849936703960c8cbe6937912d617bc3088f6f1ece04441b486ad0e8a375c0f88bb91fc24144774922292d7201c76291b7210e46a41de8b46879302f430993e7004608640cc93650dba1b8c36993b124f2424c9b387cf103e072c19183151f0a5f349bc8f430c223ddc7d581111e6e3b144e28fbf15b60a948ae43158a0a31a43dd8ebd101502f60df80238c264ec493c909326ce4f9c05e87bb0ffe1fec6348615004617b40f0873726f60e3417784691f3a5f348c6831507923d14200910d03ea07ac7fe43c99f6610044e9902307923db47c28d7b158643d44b582ad10be218c0388a7110f6244470b96252bfe3f0a4e9cf8520f23e7c88f8eee862b3db47c2846f0892017469f8401062925ae0bb817d211d008e3099279017a1fec30a87bb18d21ffc9b393b1004607843088f771f563f2470289d3213605dc08b89e91e9e25ac8b949e9812a56f411782ef11462d3c23649d39c0a3eac83781eb2b7a19b4177855f0a4e3b145c78b8d0cf6470a011c613017a1fec30a87ff03c6008c0f0861108da3eac7e48e0505de56f40bb906f213520ee1009058817b184c9b286dd276249e484993e708de4d9c3e7881f0e6e18540f085ed149e184405e97cd071a0cb47ce8fa5231a11a40738f431076201c75e83f11f660c5618a8ac3225e426c90881772092023241dd18d0e6e0e34177846f1a7e3ecc224c315158644bc117907111490c565be8b4116962d5c8968b94817b1854308861303c24d9436e80bd100e3eac7e48e052f9a3e947a7831505de20ea18ad5bd2b7e05dc83340bd8c2a18447bb861303c24d9436e86e30da64f9c3e7881f101627347d28449217234fc7bb86132762293c2f785ed26ca1b4c93c909326ce1cdc05e89e91c1a038c7d98ec5225502f637186d305de0c841638abf1f2a02f44e98314817b02f47b344499d6e4fec22482f69d7b4ecc1f6436b83e242b205ecf951a7e404411788a3114a241c4478a7106d656f405b95ff017a004c88990a70abe39a21b5cf7f06d641947e049e982222c5c072802f2d45274e69f90111d7a441488a82b520c90cb62f785ed06590c5618a96ee939b184cbe644ab8956454a4e2c9c513d2274c6d689cc9e6f3eac79b904f0e763ea28c2c0eb01e23de28b3cbc317c62f2cb1b8bc69f533ea48b350dba1524b8404690da9c2f44548fe8e1720a5457676292e102ee421a7aac1772aa52d3e2188f54968f5cd48684b2f969e2cbc22f8b469d873b0c8ea512ba30a4652808d15d1f3e450c879912b0805381e3c4879f0f3a2b8a51cd4051471112e2258e069d87465433091ca81db3b0c0764feb861e5cf27a2d0111fd6079c7a24feb9ffa07947f5519785564672196c32d00ee0e4a8c9d059223207e4871518d869a4952802c10706593d3e7d58e0503ca3d3c802873b21c93f267d88fc90e763f1284ed087213a1cec84d51739f5638140f390589f673ecc8b9900303da42b27c7c98301c53af67c281e51d7a3e3c20190dca30b013c7c28fb1238a46a488082ab080545ce0f381e51fdd43be080832ca17345cc8b35011a17240440fc90eea2e7438cb149118a00b4014880507194e20dda41dc83b08d93eae92b91429eff3eac7bf4fed83ea07c47f6496196ee45cc3408b7284330864b1f42719bfe25841d0827120e137fe4b083a12fad37d66ff846c803f007c81743e187ca37d41f05173a2e62dda891c79f0f3a448a8bdc3a707c945ce5b58b6d30b62de28b6ce2b2b813d0e0268f42a0e3551cac9408da15241c49704089811a02228afc07900ea17c241bc733106e1cc4bc9514f810e020c2f84eb58a1a1aec044c0890be13aa675a8ea906294286a6494310be12afe1288abe862b07c48504307862a0c1a7d2c1891f4945361658e1aa28b2dcc33d8b70a2671b543738324a2630c2418b86eea2431b5437383229f4b207c0b587db2a0134de36c93c8930f1b4cbe143138f5a261c18946858d0a1a0469b4d3f9f4a34fa849c4ff09c13d8e7b18be0a1135994b3181b68aab11845e9442195b2155218dc31b084141fe8bf91ed0c7a4792598cb3108ba2cf2838c4f309da47e2837c17702fa41fa4ebc9d720d241bc1dd9070a0f741ec8449093077e45fa83ad12120e944be808853f22bd41ee84483bd077641ea893d083234a0efc8b95121a2920efc893510da21a41d220fc17d083d42268bd90890782475a811c051009e012c81150af805e44ba7cec30d07193e1601e804100763e12518ca3104aa42ba7bbcf771f39436e90384e724013d0e0288f429dd313a427790da9a7f3ba482f817320dd342e8908d3f1a150df60808e1b06fa03740718031015a137cc3550c595b21542855c7370c661acc9ce4f7781ee3dda7cecf7701f603cc7ce4f7d807a00fc01d8f7c9df300c4b7c4ec5967e0da45994eb583d607c48554ea98e7642026f3c55309fe43124c8ceb513222f725ddc00302b2379c7718ef91c123aa25dcc1f1219927964f28bbb0d022ee21e4c4e90791)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43d787b318c1128628184fd09411a4e38186929a8336646a094011b8d3dce06181109edf2f5c5ee84ad17a52d7ec088c0496b30e84213940b0faa5f5a5aacb5916be12b45aa4f6797ae117c6424f55887e2622053c109014d3d3e625846117b53d1638492c49e871b64370876a9e6f1c8c78c4bc9877e0be45e449d3b0a2274a78cc50928813bbe0ca92e48ef31c0c16a87788a131434284876c9d2b149c74a4ee988e2288275fc7e12f2d31963d687ab18c93af66728d09095a330a75cc52708752c667388b190ed53ade02980590aa50a7e14f80389d6b0e0c1c2808e9d270e1c1c4808e9cbb1c9cb7b85508df7323c2398c0e8d271bec5ee4337934e0cdc3494ddf8df658da2a3c003094657a474f8f591bf639ec2a38e5c923337a46ef8ddb1bc624646f24e7180a643ba1a8c35124a939a60b482209cc714f429b900e869f1bd495689fa86870d0c1a786ee976f1bd45db89fa9c2f1e342054e05840240326ffcdff1c0a07ec0ff8fee9c0b400c10290ac9bff413486c81f92221379e04d80b89b5f41447c648ef96a62d245bd8b7311de2cfa4f5cdaf13d607c48854b4ba4ca11ac93f487d823a21f2561cb4b1cc6080c74943c995860f22006c0f5001902e607c80b88ce3566c338443b89d210ea619c1771865375eb7396e892d305dc4b44daf83323afa6cec81b2edd15e6393857890fb05c443e44418bfe11026c1c1e9046135ee15394609aef085cc304d5982de53e20a9c16f02a5354e40394e69a7f05dc78c4d3b858e354a133c2a704cd2c964248b2498eb0b146c149bf8f3e26fa539c51b14e52cee37e8b3a8fe31eac3f8413f807a04fa298c6f70a611046394841095fb121457e47f381e21fca21dc0f50875189e3d98626986703c46194b578e1e44a233bc7dd0ced2d3e8de820322012d2e0f581f71ce12bd62a989d30aae016457a42938526103a18ec31d043e11c464a4b47a7665a642e44b298a0a018a55fd7211c1a0d724e9c5530b62273637286dd0aad25ae15a841e8d0b1bb412b8ad884f31a1413c49619aee25842ff85fb1ab125866b286051b4d20ee31a86330dca1b74c3447d78da61b6c1ae44e5aaf24e9c205444981f203dc87e43e1a0da045c873432d81d603c47b940238586008a193ccbf0cf63302011c3e10505006639b86132762008c0c78327003249e4b358731229e3ad4a5c85f11bce351428e832d03c603741a681c50c2a3d3a196c613003249e430a8023038a063c2f885050e6e4ec475a92690f0a1cc46a286d9246a147451a94b91bce453cb358327139a03744f2834d0659106e7c881fd1f150dae1b590f303fa42fa1bec10327190dae0f5836a865b45ac8ea90e5223a482c07b88d684f331d469d40198c26008c00c818f0c2a0714a5c83270e6e4ec413c832d09ca3ecc84985cb0fad0cb6a6990a0864f5f34b4242798032184c011818f0c2a4ec439b8eb529720714be696851e9e258210cc50908910066309873700462734b428019065a184c4e6801900465a1439b93650dba207c0ee86e30da64d9c1c6832504320c9ca754219a6ca0b0c55f936729920e3436e87cf103e4ec432d8b2904f2202a00cc02303b6273430993650dc61b4c01181dd06461844011861326ca1b7440f87cf03a207740e296850da64d9c9d88019100e1fec93b8b2914a20e84a058591081e00dc95c926480334d9436e881f0f9e1b8c9b38f4f1d8a377459496c50f1a006422a89d48047184c0e7861313061cdc20d90a10e6e184c9d8802306fa06244b589ef2a1e106c75a80350cd208644c195b90c22424c076909d1f5620ec01e817707e61004776902321b5106e011837d0312184c4f7950f025604b44c195b90c224ec4849881f0b961f3c639841a90773eac0f58e048837271420d448b9076446220dc41b196d0df624589cd0c264ec439b837d0046122c0e4896b139a184c2728fb313a52b0e0fa81f11fdd0cb62f79367020e0e4c164832c891725ac011848b1586184430993b10e6e072475a8f4e9587184c0e789d38916184401189cd0c264ec42e5909329221f5e4e287d689171844309927900461f3c245896b13a627a60e48fb293a7184c93c80230f9e122c9d89093139a49e45b489c595863e9a196c7cf26ce17b41968f9b0cb71e34207426f84de196a4b5c1d5004520fe7f690bc879342fc103901686fb59ac3088de7069a0e34a64943106f9008e1e480230c261cdc4c190a089cb46349b092548793184430981cf0c2627341e48023229e3e3a1e4c6151eee008c30993b10e6e379c84983c9031258044f783f31f0a10048118eb50be23eac84e8eed09ca3d521e4c6132762008c39b8eb50c264ec46f390930c2a273401185cb1e6e0f2456187d7972a2e4c7508b8e8d5b03cc07a91d08aff08d41d989e8890736bc86e4449820615fa10dc4831b3a20fc3ca941c8047008c10d936c883733646688ccb086633321e4cfb521c63f1484d92090fae4162138d1e70a4e3eea10dc7cf0c264f9c9b286dd004608a4138881f0312086a138c023084e008c30982290f9e202c286846b04524d9436e86d30f9e4ec45288dff04e24eccab943158a6e39a210dd5012a1d02f610d93788047184c9f38023017a0cc439b92790c224d9c9b286d30dc627341e48f6d04321b749d8909308de1f3c3f1881f071a0bbc0e583250586) (ReplayFast.packedGroup 6 0x56546b795891c1e1f8c00184a30f3a1e7c319863705ee31ec165938b07264ff4b0685010bd20bbc1948adf2b9a044c0b184410022452c4bc83531e963d5c6fc8b65294d0d4e7008ddb1c4e0d4a225c05100963862008c01105560a9c75542f78f3e3eec6e483e70dce1b5422582f69b9318c431b95a108d6190a225cd091bc63eec70787e300060104373846727ea5aa4ad08dc9221a523c8a5804f0022112c724816b0b3a5d5c8408e9c889734248a5804f1bc6383c3f1912f089618248404d09800613bc2788f5691df44b44018845029e21240e581df1d52381c00184a3100657a46f193d51c1e11643cf8427085638dc6848329270a23ba703c7910f2e015c45a83f71c0d38de00184a32bd238ec008914a91df0b24a6483931c3601cc8118f3b11de38da707ce412c09378e3f180030002383c74e8e991a4e3782008c04f0006010442f886114e222fc144825b00223aecb498de291df18cc18e88eea2971f8c0018de51dae3b546938e2ca103000c020885f2eae29c47ab8e79085a37e2754c1df1eee072c00184a32bd201043c8879d0dce1e7c31886330c6e10a42139611133a26442368e4127ea5aa422b89712d820fcc2e18e4d25c23aa4840844110d944be001804101da112caed8e4125c144b60ee81df225144ae2778d26a253000c7b084f10fc6000c7b08f5b1c8a349c6fe4f3b8f221e5c1f995df1c0d3bf600184a31df938de3f180031e7638dcae98e6ea23f0b1c1f1511d9d023a346f08e091d3d443688691189d1306040bf8e88a233555c76f51158c06333a725ce9d02ea392a889d14516e93936027804d1c99443e6b78392a21b0abc1548ea6a2170c3caa64d75982a28365068c0697bb3bd46ba8bdca0cf0b042074559a9f653442ac4d59a87e35627e4cc7108111e0e3a587829dd73f247754d37930e056469b92a504fd1036833840ca20b1024aba82a2a1f313a426390f1a75a15b2171c02f004a00b41718b06a1df428c0f68ff8a1cb1db4a72876aa1c71f842074cad82f605fc83649f7855a395a4f9d7db13ee27ca64eccad0bfe3272225c44b1d0d3a9636d8ea4a1bb1c9c915876aa1b714fca3550638572465a7c0c03d00763e0279ac17920c534fe69f8f34a0c705cc83150d98a7a21b27b1cf631a312b9e2e0805915cd41a63c2878b0b85417e077853d28d516d66658ceb0bfe337a2d8c5b50b613f8601e803f20d1398e731912e9e6b3cd47f0817520bd41de83b90d9241a13cc8ff4a29822a28a283bc4f521b5396e8b187e922c925a64b48e5b20ed430e02690c2a1771f8485d5077a0ee452a816c53d0a6e40b283bc17902fa41da86dc4ef09ee480a86cc4f109f24802862c2b72ebd42f66228c570bfe312a4b9c69912e542ee0b4945725454086027804b20413e5e242978a9ef73e5c7bd50b989ea4a1285ac04f0096407a857c4f50bbd425684a83bf230142b616a881d27810da61b48bb69e1349bc67f4a818e0e2a02407d14d0aad1aae3dd86ab1e12141440750a78b0e161466e50a1999e157c65e4d57a14217fc2fd8d56a143358c3028da4873b0e742ff85fb19993e4e7c990f90a4e43f238dc62b0e362efa84fc199194142762bb90c4853f1f7cbae965309aa0a7a605c7130d02302a84dd5d12b9e0b1404050938e06490a847c70117a52fc6a2389fb17e141e6b40829b061a48f41ad497786d2301a41ac62912ed1a8e16b847310691a862a98501201d134639684d10d425d5214cc7d10d460a62828c6792c7131deb6a8c7692cf1a7482846738f4e1faa331c7df0ce512fe3e2870f0d025cfc3318285097e259a7a8cf1f0bbd19ce7a886729f0f1ca438483812b1a1dac33c855d019d197695094368ac71f0cbce45358f762022260c62b102e1bd43d386810f8a19747c389a7134a258c4ab894f2e7e198c39e8bcf0fd60aa426085630a6a0604430896d117e0b5c16c8288a0e30b5ca74431387320c4a24dc7b10f66311a058c49b016141be5ab8c8c8f2b1e544065067ad82104a832d1f10b4a435a6a1c6731a8522163d3865d134e26944b1894f0d0222142d087ea9c3f1ecc70f505189a25d722a6c54d242d413e3d3955f286d412e17397f69e6f3cdc3b550498e520e04b4a5023844a0fcc1104fa19f42149c8be46e98dbe1ba42a85011a1764b3a14cc2992ca5403e36c86e10ec909c613891ec9ffb1b7c37485569fdb43ac0fe90b49fcb3e3c8768209213d3f8669f8f3520ed3f2615582b52329342e8c280e9202d34261c6942f08d904c609896ae867f342c684833f1a313f16162827a9f071e7c0ec83e891ab3e0c46a8fa09f8733dc643845d18913d9e7b38ce89f832ccc5bc846116913efe52d8ef922f53eee3c48791101d1aa635486a7011d094e12993ae96cb2d948aa8b6521e207fc8094fb5a67e1d6c3a78344965f2b4c931479b8f362cba7d5c0a12bea0a6c01c4a1d8d362872149c7930f420a4a7d4c7d51b8d3e9e1d083e49f4b0d0c2464f9d83ea30ca7cac98727253e4636d86e30ed13e3e0fe8203216d3e2e1d989d71f0b3c1c187802f29793dae07880eb1ed53dfe0f381e51fc93c3607c80f723992d965b2910f03ce412a5b2c1e903e63ffa598cb4916f211745a9479b9662116c2308b6484df1c2c137478f8f1e1e6c20645c58faa171204cc099012e25b26e3c229296d36660c08f0c98c3)) (q (ReplayFast.packedGroup 6 0x363446843d380221b7431886d50c661dac3f986b307a628b20f3c1df03b607240f3879f0c6218dca2683e912fe28bca3e947f1465079e0ef81db039225fc3cf86310c6e079ca3e8a33183651fc321809f07c9079e4bf801100061b74373879f0c621b5431980c101860c7c56b91232bee079c1f295a12b821da475e833f10023cac1de8e4283cf000c3c886dd0dce18c41f9884106ba058c5338e49029e079c4fc8b5508e635d2519c0031d1a3c9c71a8e6d1c2620a62c988289463000c02080012aa528be3cf86310c6e51341f4801100060304891976522d92016703800309464c24402483b8dba004431886d50c661dac3f986b3107528ae0088003094618c431994550dfe3cac477c2791a71079e18e81e691a3004431886331b2900360018f57001a37e2402c0031eb637f4477800c8fe7004436e86310daa18cc3b586b311a256a468c45e9919e17a2008c0110c32004430a87f285030f94140947f0f3e0f94ae4800309463b8c71a8eaf1bda51545e48f048fe7004430d801103a2075489446ff80063abc31e8f2a8807100c15c82ad1d8d100e78782ab1db10c9e0018f2b1bda39b427987f283cf3a4470a81e71cdd0046008861308061bfc3188637100a1e7c51583e3289a1e443c4880b11b60c9c0298a3094570c9c00880272d8a1bfc63e8805080638ac19386ff0f221e24402880b11b6004402989cd145618cc51980590bca4bb451743278dfe1e443c4880510160b2c46d80110a1a4dbc20186d50dba1e7c31986350bca17bcc338b19261e3a4c80283e3064e25fca3f4805947200442018805100e57740ed913314a928e62138a3894ab000c3188f311eca37f47048ec09497041c7e34a398dfe004463e8403100a000c31895c11e6239141e08ec093bf51fc79846ff8022184c37f4873800618c47b746ff8dfe1e443c48873101657740ed8a2c90e71bfc2018011100e000c373879f0c621b5431b81c508aa076c191864307c651fc7578ee31bda0be47b746ff8022184437f483b813e28b237fc6ff11a21e4436e86d50ed600442f289df1076355c0a746ff88060044001879f0c62201c1f286ff22d9100e0ee80110c2221cc00887910f12100c309880a90033c2c76f873b1e1d100e439801110021bfc0e584028dff1b7431886d50c665af4163876b2625112e22580031d463d6c7608e451cfe3c4415886ff2c65100e2018011100214343c887890bde39c40ef8a3180063a8c7ad8e231bfa13bc2939222880721cc00888010dba1b543b5839310e64cbc00886330c6a1794c338d3d03be100a439c1cb10e528b637386d50642000c251863117b921ce008861110e5100e00180411d463d6c7228e7f1bfa05dc20148738022201c40286dd0daa1d941e981950006128c3c886310c6618d43c485e50bda277cc33883b029e355c0ef88d11c0e39c47a989c51dea35aa225c44b116a34f209fce9d1c52398477e8a2d027d1e6e74c866d9dfa003221dd133000618c488e43d38006128c3c8879d0f2e18c43c482c507a628c2099c003291657fc73b409f8006128c36a8637058a4fb2034c0011d3203ec743401180d200443c48791026501a604f81c500d1027e03480110f2218c436a86330f12072430b81cb10124c0c46d82cd27124a342be809f12120204467843b0bd3000c3188a99159a12b4570443b8f221e2440486370c6244843218b1118363cc2034c0110f221e2409980110c2e0044034818d0f2218c436a86330f12202498188db059a4e24946857d15f6027c0408053147221cc4678221139d01a600887910f1201a4099c617101901a6213879d00221e443cf86310daa18cc3c480690c2e202498188db059a4e24946857d013e24240408133119e10ec0298a4a88772b7c8118a39139d01a6008861700220424ac8879d0fc61e44373879f0daa1e24404930311b60b34040813300d228e40ef822108aa17a418f879a802300440e2866c864f000c25194551e4637b4709843b1e3900463c48791064e20347dd88492b2a0044373879f0c621b5431b8b6507c6190c1638aaf0646443c52a93f915bd2d9633683271f760044ad08b6522660d4a5b2c1db0cdb00443cf83271f76000c31883e52b4245b2193c327038a004419395dd16ca44cc21383538dce1e7c22a928928fe0d4c336456b8006010442f955314e23a64730856b1bc119b67468e6d1ca6079400184a31d1a51546f6866d1cd92d960ed832691df3b041538eda90073a340bf8f26864f0c9c401961111dd27e600184a32b962e6a477d341108a053c00888ef0f3e0fa489981e128fe06bc4bf8eb70a91200e1938803225105069938003094652c4914814091df34243f180031e4e3c8c6f68d271c690c9e0e48b652682212400180111a121f8c373879f08aa17a4b0883e918360b24083839501820c9c74e8e292ba63982193ce0f0006010436e86e70c6218cc00088ef13f2448c11b95c11d7a0fdc453944b1c72218c1938a5d095a29ba477c10705920e5417786330c6e25e4aef83f31c72576c4f588ee98371e7c1f486e70daa0c7ca3f4b6583921f8c401800318363d82477c0030082217c970924d1c523a0cafd8e808bd3000c7938e352ba639b21c9d1192aae0abc755401183ba00421a9cdf11c950bde7448c791d3900460e581df11de44b44248845029e3eec6e48d091bc6) (q (ReplayFast.packedGroup 6 0x1a047508a8716ae5b7c5e7859f0ba20aac485443b8f8a0eda201c18121710f4e5bd8cf90bfa34121e5c60330150ede38797dc872718ac340831286e725dc5ec43599fda07ac0f890a28387070c7f281f121490d4e9559712867f1f0c3f6432783ee3f92182c305040607dc1058ff0860b0c1470290ec860b07ac0fa8ffa85ef2ddc2e68b6c85033ee484891dd23c244ac8ef425386b2123210fc78d0f290536256814c800713bc00141e78e3e1a8a0ecc0531f55070e0f58f8e834f02d468541a381d21d4a0a7c1691d7d051e3d38c6482830c14129413f8f6a2cea099cc3d1ce9027e3db83b6811b20846aa40698a02278a00ec2b50cfd006e07b896a802313ac620400d8e061a2a005c7b51b6d000e29380f52d262a842b740018002016402a80110f221e7461e915f0bd1000600180010036043c46d86dd0c2e1e4441c861100221b54005857b160a5fb4484801c8007000430b86d50c22006c46d8003160a003200ed5a912c1006e36e80010c2e1e4441c814f0c221b5400d928d12120e7200dc6170015003648486dd0f2220e446840038c22185c09f400180361b7400086130022000c31886d50c6600343b387651eca3d6c6fe89f50a4e23ba00dc1db0002184c36e86d503be00343188637289a1e7c1f480110ece1d940088eef13e5003600086130daa1b74a71800b802218cc318833f2fb1000636e879f0daa000430d81d703a2075411f8241047a25fc005813f0eca00341f295c913bd0036165800d0dba1e4441c814f00221b943ce86310c661acc5678a0f0b7e154424689f90346110410f8b8680171b9c36a83231075000600d800b038a07740f38d09000604cc00e82f700d20bbcae4814715be22d420180011d32378474180f50a4e41aa000c1e7001607740e2801b0266007403482f71a120002034c79f03b20f8c1a940018002000cae4814715be22d4201856b009e070c529401d92fe004431b86352bba063416492e5226610ec0a3803915be22d408094491c765bac06b801d13aa07ac0fb8e6e803b10ec00184a30c62515440186ff15460c9a00dc00b03ba079c37386d5064601a40e28d0900221b7431886330c6e0d4c00d8769003a0964aee827d05ee0a942b5833f14de60f4542401d8daa1b743b486e7064600443188633177628ac439833f05f637ea00dc6e70daa0c8c00887910dba1b943ce879f0c6218cc31b86b30c861dac42383e3029e596428085bf0aa20e72005c1e7001625fc046800309461e7c00d83e52d7a5724a3f8e2b1e4e515471a859318b1006e0f3800b12fe078400e808d1c1e342400181330282006c42381a705de5724507809f076655749948e991d3a37847148efd1d3e3db4aed8d271c7e1a3425a41a78022000c3c8879d0f3e1e5c31987891f060764bb295cf28fe1bfc2e193511e4e38d478e8e251ca5027e0008d0905de572450783b32652123404f88a5045e0c744748def1e72488c70a401b9c1e342400880030082128c3c886dd0f3a18cc31b8635109621041f9833112f2006c2e18e4d139a138cae688cf19e23d34a2f81a705023e0c35a428185de57241d9809e834f229449a885f045e42bc341883e82831b7436a8765027f004400184a326121fccbed4133802218c431995f90c49027e0a0809f1bb6024c700409f94e2050405b8dda811b1b9c36a83230f3e18c431b82810dce1b5419186dd001a1da404f8c1b14550036008879f0c6218dc32183e92b6d002e09f93d50396383c0f3801100061e7c31886330c6e0e4cafc808d07ce04cc423814f001611b44df89790806069c006866c834f00440018631009e3b647638ea7161e3b5a006c0011c1e3424001804125c201c442f8e27127629c40d3800d0b263d5c2168e78801b383c684800d0c1217620d3c003094637e49148dfb095e37a2005ce0f1a12000c1778381242624644b8800b14621e6a005c04f00163b1c7538e2d06e6399a099d3d50f3e0f9c3198631002257e43c886dd0c6e212c420897902660bbc1c6848108d904ce2018e0f000624643cd8001034e04ca046c6330c6204fc00881e703960e4cafc93d51c1e34240018e071c760f2c423808d07a60ecc22585470cdb3a643368de08a8f0004518804f1c5a399c76681f70469112e16487910f3a1e7c3cb878907e6512457143d3a5ca11b49fa96f2811b4f547038e3b1c1e0044001804109461e443ce879f0f2e18cc3c4938508d60e04bb295cf0036170c2098e4d0a8e4d4424695cd03c602321e5c2c900221e4436e879d0f3e1e5c3c4884b10820fccaef8ae287274f5400886dd0f3e1b541c983e707961d944f943cba7aa00441e5850108950e4e9ea8e0f1009070e6f285271da904fe0e58e0f03ce342400880030dba18c436a863307a620040e1813f0ed23af419f90ab1ebe390c2c98a2c827f01a47078d0900221e7c31886330cf21acc6e4884707ce0e4c0a7846d137e11bc09f8a3100a24acc53a413f8f3e0f9cac7813e8387342470783d31002004400184a30dba18c436a86330c6e31d44ce8769132228b46e79229067e070c4394a2d80061fcc7ac8e431bf63a5473d47f3802218c431987f2933b00443c886dd0dca1e7431886330d66596428088470b7e1544468c39d029d200603480110dba1b9c31886d50c6611ac190899d2b422d2c1528769067e15ac0278ed88fe7) (ReplayFast.packedGroup 6 0x93468d8b7919d20bdc4228cc72a8e174c68f8c9318261eac217c19b08e24a5a17bc1cf0d9909360f385430c2e0bdc2e9824d16ea339466192ef191d0936aa387d9108a1204591824d16ee2d9c4e08b53087a0cea126c7b12fe2269c4ab89a51646551c1268cc511b6300464087a9085e18d4660424d8f625fc44cf893d1646161440d85152efa0cec520824d1921120665c8b6b19ce301464287a70e2a0b5c0cd848085ef174c17b8b750bfa33ca17bc8450ace1ec4bf8899f127a262c5bb82f71d420cea4c5c98b0bfa32ea4c5d77d0bfa321a2e9d6b103965caa2a1c1e70a86174c9738b7512ff180466a45d38a864fac0e78ce50ba62e9c474c5f91721174e6618dad033617f46544543a7d6073c4c185d30c4a4bfc2a1897f11d2236c5b348e98f62161440d8515163e23a41ef833b049a2dda4bfccb90aba4ec44aacce716ae338a2a1cc630dc61b4c31293b13062207cc0683f3174620444c587bb162e150a474d2ef1215174e0e782770ba6236c5bf85f916f9236e3008cb68ba7073c4748dad033617f43008c9a84ef09dc5b5456796d617f466e42778bfa18046a541e783ce340c0f38cff0ace185c13b81e716de255446d85d28d571f543dd86ab00c629cc137897092ab4fd44bb85d38ba625524bbc4771811255630492bf0c1633f467687a9199d174e4d888590baa5fc22b3c1e719fe09dc0f385670baa174c5b748db88ea32222e9c5d32fe2269c4ab86f50e22182c312855d0e7a19e4408842b085215dc66745d58f62337a2b3c5d516de1374bf889a712ae1bd438886090c4a157439e87410cf24fd478484692caa11bc30585668bab2dbc37a871119be1ec4bf889a712ae4fd41d486250aba1cf43a086791e1220442349655270a0fcc46745d3afe2269c4ab86f50e22182430586250aba1cf433c856708de080c0fb8209139643cc6bb90be8acf5fc44cf921b2b06192c6d3970d1ac910f69cb89a5129e269c4b187b10e0218ac38787c50d022a1c7508b57179e255415585d30baa159c2c08e1f2c5909de68281e783ce185c13b88db12fe2644bff93250c062dd430185ff087a2da43d48e58887b4e5c301899f1b5a1c0428a87b1087925c601c8ae70242299a21ecb5316e610f496048db84ee25fc13b81e70c2e4c94bff89910c062dd49cb899f0c0626946d681990bfe1c0428a87b10b0a236c4b58b730f522da24b5c6031cb1236e90d862b0f924afc3fa898908de0b3cb9642779a4609dc4bb47f1991a1ea639693b52aaa13643d4858f15b1093698a89a5129e24a44d38957133e1c043408a871d4250445e78b570fea5b7c3f8824d0556174c2b3832b26fd09de69181e7264a212c5bd8d1d19921bdc28a8ceb1b5a4e5c0cc89a7133e17f4300895919f2336c13b8d170fea4fd41d48c15270a0b445f24277a83219e434c92911a1d079e4b5899d12fe26443018b752ffe180c9cb89a7122a18942ae90f7095a128c6d69747012a267c4ab85fb0e0217fc28a87110e7a1d0433c82b712e226fc46d82771662079c72c97470cfe2334a0c898f16e5236e33c8b8d302a279213bc2290aba4f0c32c8ec504ee531446d81970aee19fa4dfc7d51022202421584290f7615dc5c6497196b62d544b88b5b16c22d5c5b1497792ee33224d1c19b0f620e6422e882500fe267c36797b086d31c541b4499d9992348c4b5897799d62dec9778c9492d725ac4bb89918c062d9a4bbc97712ff180c5bc497787524fd438086030c4a15745b58dad272e06644d3938512ae2dd43888ec50e8125c63dd882a92d733241d493f519d6348c6d68199270a0e34982914303d62dea48cc5750c49225e44b8fb08a37146c6a1490b8c02320a484cc830abe323a477c5ff0c4a15d45c348e996d217e45b648db96fe2ea45d38b57174923469c683c88f5f1ec43d78d90895f110425748cf86fa0f22464c10326d122d630182e38bfe2e52000c00105c5149600085248f0700043c145b1800216c2439c0011f4921060008fb487a300041e8483f80023ea241dc0012261029e00080a6900b00047a248038002371a1a1c00106852006000967a860f0004183431b80020c6a328c0010ca11fce0008e208f470004718431180020c4235ec0010d791e7e00094ac868b00041a245438002150a3cec00129291e6e0008ab688230004208479780022c1a3cac00125a11e4600097848f1300046ae47678002593a3a9c00128c91bfe00093588a8b00042a246ef800249822a5c0010a950f6600083d887db00041f643cf80020f3a373c0012add16f600085bc8dcb0004a8046dd8002294236ac00128351ad600092308d670004a2e46a38002268a345c0010ddd1a0e00087a28b3f11bc90d859e8cff17fc5b4466d8f8a302a31ac94f0dea1ec438796df150e3a845e786810552013c2e986350e7918de0b38ae68c6b03ec464434f8e220d3a319c491099118c63d387b11b4117a6b97856c8bb31b6c37187648ba31ca4c0e4547924215b21e5c3cb0a8d16fe22e8e468b3f4afcbce8c0c8ad707dc95f42f785ee2daa046c70905c202322a3cdb90bfa370a271cbab0bf62ed2257cd510c122e2a21dcea10b4210ea201c7a72fe226944a789a712ae1bd47508a8716ae5b7c5e7804f0552159c20144818a2a1bd440b97f119424f344d3444b8f4e5fc44d2894f134e255c37a88170e1e)))) (q (q (ReplayFast.packedGroup 6 0x72c4cd82bd2f710ebe1d487d507d60ebc22b840d0db61b8c40087fb0ec917167498eb504761234257836309ab1c9c86044af8faa0404738895d15ba385a220c1dd1be903563ea83eb0eda1fec4038b0d100203549fa83a90daa103c6ec8a1c81ab1f541f5876d0ff6200440386b10476035424685c481ab08ec1b180d521b90c9e30185fd19f1070e19381c286c70d8c2578363088217ec3018b88843f08ec10f430399c2311c6428ddf1809087e42487d5266a5034312855d0aea15f42bd8add043e20445d687610d7e4fd4390830319d61a4c40b84d4860718943b0872127ea0c0c31287610aea1c8435b84d08e430b8423493850392588235fc84910221f5499a940d0d7e567c67586790d9b343c7238cc88d7f21243128811175a15d43ea9335281a1afc66f88490c4a2eb42ba85fb0c0617fc477898d1a951afe33c86b719f632f464486ab1c8d1ade30185ff073a26345b4456789a217fc65b85671889194e65e8c890e020a1c329430399c2311c6718cb917ae301438b8302866f33846238a5d190a0cdc5eb46ab88ba312a333c7070d521d922a1c543178d134e56c84d30071194e604963718951756bda82228acf2f545488cd08a8731145fa8ac9189913566648be5182a336c68782d10e4220d2268ccbd17b6312c5488cfa88971c0c3808be686070b4418142f783ce018cbe695af0912174c42294dd2676112c6818cbd19fe428417b444b89125374be688452a8e56bc2258cc71a36347c28a86f71826345466c8c9305ae1a043fa897b2e25112e24494dd2f9a2114aa395af25ae13442258c0f27a2335468897a91985112ead792d709125374be688452a8e1bd426a85850f622c8cbf8899f127a17dc0cc833b2e3a1fd416b8c01140e30442258c0689ab32e44aa855f199513466488c8f191a32044848b5680c7018c68180631a36018c0f384d509a20cf421544d180c6331c0f3806309a2150c26a454f84da0f8a2a1c6f70a2a324c60993170bf633dc0b485c120e2345426c8c2689ab018c69144d180c6340c0f380632442348c215c5fb19ed09363ea96a30ca631ca031c063049a33fa19ec42b13190936031932503ce1bd41268d050baa5fc44cf921b073626340b485c1085632f4644833d0eee1f2460482d72f8e333c26c8cfc88571e843f08169090a5fec26a439b99be17546448ced069e121419497f1134a24a44d389630dea160c3e586052e62333c65e8a692f8a198c0b18cfd0a36350c315844b0cce608c24e8e1f1a021bac41f8c4a869f5fc44cf921b067a1f2c676433da5520a1e2398c08849b018c0f381af2d524fd43fc86db0dc61bb41708d05197a4b2422c8bf119be269c4628f09069e1c445db86790aba30246258bdb21422a441cd85512dea33ea031c1e7050e018c68e8cc30a2a1c0467287b1090205a42e085ff272e36b44d3899f0332486cb8e822108de12141ba92c1067a093461187a918710cf63f88c9c80c70a1c0f38063067a32e43d885fb0856121465d898d02d21f84bfd87a108260a6c573442b8bfe32ec0b485c1190210ac26c8cb688573004239864b19810cf6031828703ce0cf46d6819908561214b52971d073910ae0f3828700c617fc28a8711067a36b40cc9397133e486c4d387b10dea10ac4c681692e3a1704110846f06ea192c312884b09a20ed40068c0302d217041ba858d0f161f8426c947b099e153c06c8bc515ba1aac4b8967d05261ada268cc8d0f52320a215d397133e486c4d385fb0a2a1bd421483b5180d10a62fd8c86876b11ccc07877725510cf62fd833d090a5fec2a18cdc867b17ec28a85ff0dea33740b485c1190a332c60284d908e60b5ca748ce280c733240f38ceb00c612146d681992d4a5c7467c82998bf2336a031c28703ce33ac99281e31b5a4e5c0cc89a7134a32540ce819f053233e403183b51a410a6646586f5131a05a4b8e858d044211bc0638c150e2a0b5cb1b833d0f7e315c98296fb1a1d018e3ea9397133e269c28a86f5264a16742fc84290c2e336c60a82d70f7e1fd46878d170d321eec26882990e5a5d64bae806321165b22214d3970bf21f544d38957122a1bd4312855d21ee12b42b3842b085215dc66d45679022203433c87bb0e7a1c5461b4543931a05a43f087a109ab2b9414d8412876b253c498892916461614b8385cd0f8e5b1cc2d98271d360ae41da94f4850f079c91082871a3a12062fd8cf2850f4fd40f396a905c20e345f481af2592077c0ee8459059e48840f182870e2227ec4d385fb06e60d3c5db855d09ee3ddc312884b0fc612045df8cba89033bcc7428cad266d0a1e9fa81e72d520b841c68be9035e4b240ef81dd08b20bac37686e3059e06d423d932503c64c14111822502c6057401c82870aba185c8d683750aee0a9424087b1104a269c4d2895712522d347d891d322861afc8e580f109f232b402892e0890330ac1b48bea850f3324a118515134e267c4ab87f525a6336c2a884d51a2d093664c980e83cf0934681824d03ce33fc3ed881f0dea150c42295470ba613746808cbd19be5fc4b8c89a7134a33ec5b78a65191230242408957125258742388ee90742160431a8cfd0e560a1c5ed846b2e29150e5b78983039e4fac6678cbd0abe150c6808b57276233f22a1d40d0dea3224240cc09087b5ebc62542f79a022d5c67e424d83ce) (q (ReplayFast.packedGroup 6 0x269448a829916260dee11e80d4853324a428a8585095a22dc54e408d88b2567c2308a8f19f22f940d7808d05310db63e79534850308ec08883d284e308ec682411190921f8c2ce85e50fa654fc5d787f1105620443c68229106a0444468827120d20db446383f303aa06fc0eb8a4f08a2348cacf880d247233ac682899f127a5b6c1018bbd13da1a6a138c5e50fa621243f8882b0222204441a82290f1a2ebc2ce87370fc641a41b688c7251241dc1f983f703aa06fc0eb845105020ca4824956928fe09c48f4837b08ee0acc34a896512a222e449c825b233641f42c985d688ef3e848bf437b84e241fc31e8fa0850321243f8882b0f1a179483487d30f160dec088822910222344463876d07e6075c0df845103aa403c4578885175e0db441a88cb0e0254fca22828108ee17ac5a185ff168117ae18e8c051c3a12b4100904688ef2fec5a28c29185e268c5ff42818bca21243f8881111a2231c3e9882b022207540eb906904521e341f981bf08a24a245d7836d11961f8c329828108ee17aa140c2810c062cc2468c23d0221232e088823d0bca21243f8882b0f161f4c408811106f6231c3b6900f115e221445a8d02918f179442487f110221f4c415878b06f6231a088c5e50fa621243f8882b0f160dec0888624906b54fc41a8cc8918f15ec4684835918e20d446d81691195236e42487f110561e2c2f287d30b8523462be8adc918f17943e988490fe220ac3c5837b1022231c085878b032226341648afb011e403c44288ca88af06fc22b48cb997a236c2ff8b7c918f179442487f110221db42bd857d0d6e2b72442c4cf2fcd20d642485751d2d05365cb814d17791fc635887f10d5e1d0c2f288490c4a15f42f287d3011e2b740b08bad0b8520363808c6110491fc62f286b68fa3041c88547a5813606823bfc8030742382a3b7c5e500311d2e27485272b0229e236ac53d1f391b366ac89808d7f205c84943018e064dc446383008d6f0154991469b934a24a44d3891512b2161438087b1095a50049488a9d21ee50ac2ca82b309ee1dfa349c7010f620e6422e87a5309119fe1d4938487cf07741f3433d8bca08f419e429faeba016414f465b8faa21242f98c73266a1264334454f908a4f9a1c9c7c507250e961d2854e8beb1d3434545c58f8a22122b3c7a72ac10cde25781cf0ace0cdc17b4567809212ba2a1c923191112be1908e58881b1c0c84743dd963632521cdc67f16dd0dce286900f1a890d3e0c4957d0be25f9c286900e84ab1c9c2ab424d91a20daa10fc0d505ee172c30986110bca087c0f197cd04aa20841d481af0ff25aa49fa92cd270a0b3c36d82eb08b207740ef838d17d209346308c69104a269c1a78373260a421c8e8910122864714c008fb086e72fa41c688170e220e6c2fd83731df617d4880439b89a2337a1a7cbe9104a2694494834f090233fa1a7cd9f1b6a351cc178dca84ab172c2f285ed081a0d3cbe684d504aa33ac64a8cc91a0a161425783dc84ab0e6c12a86f50f6217ecbf88cbb190e301c4d3899f0a2a486c1da434faf9a0d3a206d7cd081a13561ce8cf905323412257cc9508b2567c22f940b1bba2f9412c93fb2786002c68743dd982a1c5428a82d70f621bd440b882500fe269c4cf8199177e1efc3fa87731a1e345c237872d07ba540c111440d8cc6036c808434f99e633fc2fd8d1c843f035417b85e50c26087c9f58e5927d60c8619383211a09087e06a82f7095e179410f807d066f006419b8ba711d22ec219bc33719e5087e10f83d317364a3c4cf921b173610344b587b1069e329a257c0d505ee184c2f2898307a6260c72c84418c060c863048cec843f347410f8321174d10362fd87cb0c122d0c954847316b90ebe1ce80db180d0cde2fe86071ac50c8630485fb176109562fd8cdc843f180c3048da481ab212406a869b02221dbc36d821f07520954408947127d10956424821f130a035434d81110ede1b6c3b68c170bca17b42f78e1b24565aa41b1421f9092035434d81110c4a035434d884902221db43b787090fa21c8c5848ddd182e2aa42f285ed0bde386c525922b064259d401a814b066e0782088c8490c2215f42bd8add10210356424821f0bda17bc06a81111d260ebc12a847b035e089212ac849043e17b408885ef1d26103430885e501aa0ebc26a8254881b1f541f585f3038e1a943dd93b3058637749d38682875f1f540808e7112ba12bc10e8add0cb509567498eb5064209541d784af044a0cde0cc869326563184412899f127a0cdc26890a725ae17da1d7c255047611bc349932b18c220944cf923f134e205c8b3833709a24b5c2a1839d2a5a325212ac3eb1bba20fc12a940a86430fac0ee846d0742109c6ee883f07ce09563a58755268e05043454111843e035430888491d4a5aa4424821f0c2217b42f780d50eda1ac41d78f43161a15e4403867930de3a943ea823b02221c240618f732c420c842358b4b04aa103c10e948482231a4c088844106064cac63088250ace0cda181d4c718e2502a088c7d508de1034088932b0606159e2b386cc82232d649b6821d03b60442206c1dd08da077c1d083e702222d2c10e840e875f3a943b6872915fa12140e48abe81ab087c11d85ef0bda1794308884901aa3ad42e283af06c61c9c26a86b302021b6406e908d2fcd0ebe1d487d5075e) (ReplayFast.packedGroup 6 0x414a231c50b021e02047f7811529fd003e275901702ee069c01d83df0556217c926800f0b26414c9fd901b077e588c31c9530801f0f7c0d3901702ee00ec42f88f914e24b7c444928b10ca409480d800f07660b1c05b82ef1a760a0c82986390ef5116e2c984118c22416a17fc3c1008d0bd61eb9578851f403cbf34237809e4df211acb1505d908b60c7968502424a2493985b31005068e08a9602828705c4a3740e587661b3206ec0510082139c97040b98a660e7468285f919f102d62858e0c802b005486880b52286186430a81bf047a07540e881d723a2474c8808fb1210e46dc356809502f602e45a780dd11122234438893b29165a4c4e391c507e65a648e59691051e4d5494140dd94fa0fcc8d440b9a202045c8db8fb10172221cb998a7d07660f048d48b3122ee0b14a7b859e817321bc44f948b134235c205ac01521a23bfc77d822b046e02e423b80b5220204a40e481c503963ec484391b701e208bc4528a7101ba40cc619896f0126050c05b82ff0a260bd4be3891301ca474cbfe8f4108c22e72072c61129fa271206ec0b908ee08dc05a910103923ec4078822f1146241c115801521a202a46bb80dd284216749fa80e506fa4e342998e9723a2021c312957d239613a43a5969b08c5037604193f501b902d605c8477046e08ac00a90d100aa3c0405a95bd1f62076c84381a30186030411690332922037416e823503120bdc2ba8f43100908d611b80b908ee02d4ade8fb1045a40cca488533295e076c84381a30186030406e811703be46dc115801521a20154780841103ce18448e88b2901f2471411a822f24f613bc1de83c1114621dc8d49177120e12941628fa31da214348e583f71d86131a116c237017211dc05a95bd1f62076c843811703be46dc00a90d101d6026c11a822f077a228c8d4889b034210d424d41a39f6208dc59b8b39167a2cd4a3e93972066269c32989152e8d02d60cc80b9046e0054868805505de02d484388eb03ba04840c19685251246dc93983a115d2275205ac2ef034602e423b8237016a08d20d1c0f101d63ec4a3e9032816b045c1778237045e228c44d80b51f62077ca3e91b72066116c3d240b5845e228c44d8117076604d41778199045602d404a85eb03c102e611b801521a202e410b91010346421c0bb8117045a077c7d880f10afd17ae0d0843108d9118e25b91c4845b068c843801521a202e410e91bd042e440411b822b00aa46dc0f084351b0651f493e88a505de0ecc1de83c111e2118c8d49177043e426a0d1c01521a202e410e91bd042e440411b822b00aa3bfc77d813503ba076c0909289236e4f647d884351b0603c404a8c891926321464088a3114a16149cb87b1043e226c53889a519220684a458929023e271c2cb898929d61f9c8d440b9845600548688055206603ac11691010ca2060c94483b301724744308822505ee2bec1f982a5170646a205cc1db1f620054868928903ba026c11b80b90a7a05f40d185eb23511946819822d220203ac11b822b210e3dd40bb822f11463ac4a3586510a7a4742328c533002a434430898530a7e05a4328422d81d608dc0e481c5039606bc7d89087236e024c7ce81770daa08b429f91d1114a472c3088a712d3202dcc2982ef1ecd194e0bb8de6802b194c32d91d10c22474c2d29143046e1a5484380151c5d1a560e281db112e440232dc65b03b63ec432d8653228603e40b88237045e2294538869b2d264714b4c91cb11ae1a5234dc0950d2b0714880465b8ca6450c07c8171046e615c84346538c3206fc880811d0c2a474c0fe85a5066a2244538889d03a2421c32981d51f61194e08e86ad012a522c0d0899508b6075c8db4651a746472a2f5c3d7138d08de11b81f121a1175eb2680372795167e8db83b3078234dc7e29176851f149c9fd91c4846f078c2cf81eb03ee44048de81c507e646a423b85d7039646dc11b81c91f6108de843803d23a603c411b8e55114a0a3cc29932722ee57f40048d9927f647522ebd08723520ef40e591b68b3f07dc8de859f0312078c78081eb220204a49cc942129fa100432881c91f6203c48438eeb23523ec401e91cb00a2078c23b82372aa6229414784ed09ce45dc8ea921d2389167e0fb849b87e646f223bcf0102fe05f40b8817723a646a4868908707a70484b4283fb07de1e1c2d9868280031c2400043b1859a2b3a1bbd02906ee40a47f4437b8ae61a821b6c1811ce50a061d881b1270903566d68c46815f035462b80af18aa126c623823d144a087c0318c531896310c2e5836c81ab315411e8a25043e02bc6288c550936311c50f8c530912537462797f1134e26944ab8634815f02bc4218c56815f315411e8a2501aa314c057828086db16143e18701272e32842b389a51252253c2cb87ef022e5ef2057cc530f8620bc62a849b188e08f451286130c2e312c62185850bf632849cb90bd189206644cf80af0f52167cb8e42818f8620bc62a849b188e08f46218701272e26944948c4b0b0a42f448c85cb0b2a159c82895c084e31ca457d8eb50ed50236140808d04e2044411d8c6d0bfa2d42140c08d06da28f41bd408d84e20a0404685f307a6114603c924a87a70dec1404299838e1a942f987bb10920fac99a86690cb64c440158adb16564e9a046c36d19920db43d8811110921c04046882d134e))) (q (ReplayFast.packedGroup 6 0x1cf40c08511297625b445c832b04960a2202bc70f0d020edcaad873c80ab1c4c260405383e24032013c6f31b2d009628f86e68043185c1e4400f801e008402c805514d618442e085fb14c5003e5478073001e015c01080550c46009441b977e804b009c012805300aa06dc4f589c2801f2a3c4c197cd039e014c4e18a09001e295a015c6fd04f500860108a8f00b2014c53585ff08c5008623b802b1d6e295c01080750912270a03ac1e300ae15fa010c0213062153c03a4021b062015c0108da300b201e403b89cf0456276a03bc057004e0094029805500ed01e675b8027004a014c02a89c900ef06dc6ff40578fb611f42ac402194f6081423784711b46130c03b80790d76015c0298a7f0041130e23787cf0ab1003e064800e840b11bc238859f040a4f9c50d420588de11c42cf8a191d6e282c6d18a1700b2014c02a807700f21f8c34086bb3062086c50889bb0986415410290de8b3f16a4701879088e3167c5048a4308e2270cad7846f3062298c53585f914ad167e237881f00e6015c029807706b616a470187330b5e1a2a03ac07500f208f42f886248a930b4438d402b88ee01640298553138a00ac11d8acb022218fa015c05300b2154c4e28ac5155a00aca9f86b71596014c02a861515262ad42a4968f044100ae02c8053138a154c5568ac100ea00ac03c8ab10be217343128a93096e483c0ea8eb28aff014c007807500e6016402a807700f242248c9853921c207e488b455987524c3223bc47714c6184c35b447794d617e423b44b98f42438a24dc2ad2aa511de029805908c7154c52b445b8e46518a228c60b0c02370a208c7c32a9e560a1f3d15703d644421e6d419257a0b043ee872d2e96510c2ad858f0bce42721d3d419257a0b0435b81610aee1ea21cac38d260a00521bbc7590d150c66b8093c2861b08a41d3868285ff0f9c1f1429d93ba1a0a06acc3f18aa02bc5988b1d0336035213dc5850a2a4e8210dc1af043508ae26191f483bb080c0fe90d4834f440c0fe90d282e70ad415c873e82a73d8c00a40f38fc24bc415092190e5e0a7417484d70cee2c0c0b39426808f1c043a240298c9e35f41e8400f801e41140e5800f208a075c80180291ef201547f78d6d202d00a600781df2089003e007901703aa003c80b81d11ef2016482b8057204e01547f780291fb605cc80d8153008e4f2c82e86612e3629da023c02b00f212e47ed80551fde0ecc023888912a2015c8138173203603cc81e83cd02de003c80b845900b2415c03b83df0c724ffc327905d055a19842768d690d1e005439b986282a701547f78057204e3de40b9901b001e405c02c905700e600a403b905309ce12440a983b30452011c0d3888905de0bec480827d002a18e425883950a4e36242f997c1231e41620a9c0551fde015c81381732036054c95b41a780b2415c82984e700aa3fbc0b78f7901e6011c4418889111a241c438890112760ddc30f905b0b4e164c2ac85dd0c66547c3bd417385fa239a0a9d05300aa3fbc0b78115001e405c02c90570c72054c2c9861520b5054e769813c801f016482b8057204e00a403b822b02e6054c80d827b256e0bbc31c81a71ef24614bef8fdb08a2414c24881dd055a520c82e852720b2003c20841dd80b2415c82984e705de01547f7817107be37cc98f85270b26104482c41a782e6054c80d8077005209ec02b9027061e005415480f703ba01547f781710456016482b83df007a114482984e713d24b820a9c0551fde05c402c905700ae409c03a8077007e0a9c0d3905302a6076c7ed88e705fe0bbc4448f1313b241620a9c057204e05cc02a8fef1ef20bf44738152834f015c81382a7007e01547f7817100b2415c1ef84e7034e3de48c282fd10be239c5388fdb2bde071480141a7834e07760ed8fda834f015c81380551fde01d4039807700f20c320b9c057204e01547f7807500e601dc03c81731fb6069c8c280f7002a077480d830d91ce0bbc7e341dd804a3c1a0d3c3b300aa3fbc0b98fdb008e22244808871264e00f40b8822b08b203cc81e805920ae015c813807500e600ac03b807907be27dc82e81a720360f340ee885f2c9a414c248830d0c724ffc3bd84b108b641647e385271ef10c3602b902705520054079903d00b2415c014807704fa51341778f7906ee003c2ed880720b5077602c90570056139cb269052834f0ecc02a8fef02e63f6c0238889116600f40b8805920ae015c813807500ee0f7c1538245289e09a44ec92df1ef218e482c84e7236a414a0b9c3b300aa3fbc0b880f3207a016482b8057204e00ac03c83d7203605cc0ed8f7905fa0c344fe417383b64612079c0551fde11dc079817308c63f6a0b9c0f308ee015c02a902705563fbc0b981a7039a070480b90031d9e21f20d3cf790076016482b802b00f207440d381dd061b139c25b905283bb03cc02b8055204e0aac7f7817307be58b2079c02900ee0ecc0ee901b04f603cc18c9045077a054ebef8fda81e701dc1d9802903ba406c13d847700ae015481382ab1fde05cc02c905707be3de401d849b1fb6054c1de8895208a0c3400a80f31ad2395c273905d2796414a24dc3b32fbd07761df83bb1fb60774822447780aa3fbc02c85ad20ad118e6958152801f142c15284eb001e0aa4153903d002a406c08780811fde169c231859327f6) (q (ReplayFast.packedGroup 6 0x6767fd820721490606388871319b504e616b88cc826f1bdc1a9939681971cbc15092190d5a0d9426b80d7091102de2f282f6813f04746af400d88ea003204bd42f0bc2066422c807e80bf33ac015c09f048e1614664851500560b84234805f012e5b6c0cc867e812f12b44a18097122a5b744ba87091ba1017e04f802b050211a41708cc90a2a161402f8679048e18e41d49385033206ccb6d8943012e5b746bc8709053e3cb46e8402b8056325204bc4ad0f6e18e44a1894110b6256449489a9280216641e0880c8057017c12387b7019618ec015899f012e544c6a440978056267c493891300be032c31e824704c218ec01f8399013e0bbc3db86390a2a097c675858528562a7413285950a5603d41e084f9165a217c538948b016e025ca6c402b99d6091c02f809f0196332428a893d0c7a097431d803f07320bbc3db86390c52206c2c296db10d206740cf81370b56168c433802b0b2a24ac4948915134a50ac12f80f529162cb4a954137848e017c04f80cb199224f4b6d819f033a0e643db86291036161443485150c7a097431d803f05de18e409b802b0b2a13dc4958929122a2694a15825f01ea522c596886f11ea214443385370cbe132a09bc24700be0e64065863b0c7a332449e87b70c52206c2c288692efa145431c87e5026e14ac48a89a704be348a09bc05f09f2091c0658261007e0e6421887b7026e04e41328181125e2364ad983c6826f177c49988f70c1e15842af811b16422bbc0888b26819733240dd81370d9e1b141238399013e0bbc02f87b719d618a440d8585095a2a0ca008a8b10d21cf44ad85a30fca245c496852b04ca03d406590ae826f1b5412383990f6e18a440d81bb026e21a20ddc24712a606eca008cea84bf117440641bb9a9211749234137999224f402f86291036145437e885d19d612b4a008a8b2efa002c4ad84f90b46245c29580f50e7214ec2f4409f999233ac1238be51522348a02fccc919d6091c3db85150376017c2c288fd10362a5c07a84f52522254c49e96db12b624b454e82651a4612b43798a912e32391ca45809f10de168c7a8405f99d63324123929112b624b454e8137152e254c49e96db012a12b42c287b704ca25344d288fd0a2a06ec27a80f500761bf4314881b00be0b4c9168b2d04be21b445082b285a74a444ad892d153a04dc54b8953127a5b6c04a85850f6e099447e8515037613d407a803b291621bc435887510c6226c492856d0c022cb42df81a080bf091c948895b125a2a7409b8a9712a624f4b6d8095095a161447e85150f6e06ec27a80f500761bf4314881b00be097c45082d3291621bc43a89250ada180429d85370342217424982d910a10b4e40d86290b0a145425686fd152e091c3db81bb2522254c4ad88fd09ea24b449e96db012a2a7409b805f04be228449c8261054a09944a689a501ea00ec31c82ef245a0a0c159856d12360b4c42e870d06de374417e884923150bf627a8dd30b9a105c2f4974305f90dbe63b8d7885a70a94177828300be5b6c16a82d3034221342fe9743091e177c25d87e3082e0bf68929179231208fcb3442b3927a5b6c28a881b05f9097e07a803b124221c42b680b70a7614dc42e849305a6214a123c6390c52206c62d8a3b146e319c28a84ad0dfa1ee42c28247152e4a4447e81bb01ea254c4ad85cb09ea24f449696db153a099404a81172e66220c444889b124221c496f80b7054a0bbc12f8283056615b417ec6010a76068416a885c85670bbc152873706de0bdcc3191752a6245c2123cc5b18ce091c4d3939718fd091e63386fd095a14544ac8915280214aca1582b301ea13dc17e8097154e22c412342fd98ce12b437e89152856145429580f512b2500431c87b9146e28ec3148bbf0f7e14ec2b6886d123a31fc5388265124e24a449e89a51b82209417e948a84cb16142568a9d02f61652123c247154e099225cc4b90b851cfe42386848e7b1ed499c85948df3076c1f446e787e2308236ac58519d5032e06589348da3081435b44a1840a1282366c31d0da22dea35dc3a104525a14772880084e7108c1398c208d6f1f8440140db85ba0e0424280db260101ee391857b00f51ab60b497228a37121411e85750cd65a9496781ab0a351aa623d9224874f13641e683a70b810a5e391869f052e4f6a350c38d00291a6e3d687c313590f3626c83cc8d2b1b8c36d81030d451a1630d861305ed0c36b0f90b30e81003e007830c81e7003c079433d801e0cf2138c00f04e1146e007851a89a7003c2694667801e199a0f3c00f03cd0bde00782f680c7003c031421f801e087a19bc00f066d108600784208cef003c354465b801e3efa329c00f1d6919460078e928c7f003c3424633801e45ea311c00f200917ae00787428aef003c2bb45dd801e35fa2edc00f137116be0078abc8b53003c563459f801e1be22bfc00f144515660078b0c8473003c11c44c3801e1e5a260c00f2fe912260078b0288fb003cb674477801e2c02238c00f14910bce00782f288c7003c57d43b7801e2bca144c00f15e109ee0078ab28497003c971422b801e2bb2102c00f15c9023e0078adc80f3003c56d4077801e22ba03ac00f15b101ce007926a8073003c01c4059801e023a02bc7a70dea208c4d2894f134e255c4b1862b0e1e1a045438ea10f8a5b7c5e7805702e6) (ReplayFast.packedGroup 6 0x3ca414482cd1dc23c4c17c8dea80db18bc315803f1d920a3445d924d0c523ab4133802907de01a41f488c1129222fc719803d00ce3c5c0c3804f00ba218407385dd1e521a4434787e306e25d947704069805200fc764862f0c5618a4090928929d60ecc75682a72945019e014803f1d92019c719812100de0a9ca758eac80cf018479284f100520fcc78a803f1d920174317862b0b26019c4818905117e2234146829105520ca419c8ee11c220404b8f806c805300fc76480611e4a18bc3158f0305560a3445d88f9005238cc0348f17028b13c403340699e0600fc76482ab0c5e18ac14688bb249a00a471981451d5a3e9c0308f251182252403485d71e5105163178629077e09a2014c0611e4a3c0c317862b007e3b24155828d118225240348f291baa01bc78b92890a0e308401482c70c9e1f540a2406f8c5e18ac01f8ec9051a22e402780611e4a017402084f110ae07440ed8e8b00d703c46f540698c5618a43f482b909f21a4201fc3f71e060184792805d0c5618a401f8f290fd20ae427c88e480cf18b43148593096500fe1fb8f03080e0ffc6ea862f0c52019c0f3840707fe37543c5806f037601ac770806705820fdc78180611e4a017402884eb03a63c8407d80691e2e1264b268c211d5a4a2401f8e33077e55fa0e9c50b15ee3a2c07b80692dfa3c5a037c06b1dc2019c16083f71e060184792805d0c5a18ac2ce85bb1e36014427584c9121e241c471925b07664a24719803d13a252ec7458f210a162bda035c06f02ce05a40b082891e42074c2dd858d1e3601ac07780f51c2207646f541d380de019c1fb8f03080e0ffc6ea862f0c521adc0e9868280df019c1fb8f03080e0ffc6ea862f0c5201bc0f3c6831006074e4ee92891d5a38cc1df8269249a23740e9406f880e0ffc6ea878b00de01ac0ddcf1b0a0219ba037c4071baa01bc79080f901de3a2c70882110fe501be07382c10a162bdc05a8e8b02ba03c40758deb1c220d24afa406b80c23c94275805100ce0fdc781805d1baa18bc31480691e2e1e8c6108ead251200fc719885f077e4182034c0611e4a13ac028805d0c5a18ac31480412c3201c44708911120a132425985cd0b26107460e8e3280cf0b041fb8f03080e0ffc6ea806700de06ec15882b5025a3ab477082510f460d2c78b81e700d207a478d899704fa060c324828900d6021c353838f06f20d0421093470d15079e3c580611e4a01746ea862d0c5616740b485bd02c23c6c14484c91e42241c56a85371236164c2b68e3303a21cdc0f341e9893e0c42035c62d0c520a248a680591e42384408385391bd6149c2b440619baa0624030806b03d23b241fb8f031f4e06ec15c82b1056a1e2c2d98f291d5a3b842868e0d24fe55e412887a30be20dfc3248973257107a60358dd505560a9c15681e91e063ab479487e10b6616dc1f7879b0a1a1af20f4c2ab055a3c0cb598f2880d708340f48e8b0c5e18ac0358ec9051a22e4451804f00c2084c0f1823084273a2c719803d00ba5aec01a86691e2e184479080f909de215a106c1e90c5e18ac0358ec9051a230448880610c5a16740b485b71e360f6c2668f210a6614fc7089491119207820f4c62f0c5601ac764828d1182244431681e90b3a16dc78d83db0c3e3c820f4c62f0c5601ac764828d1176013c0308e33007a18b443c8e6b022e213c04a81d51bd501ae03586151d1501ae2008f1500c20fdc7d38f031c66062413082471e2e14140f481f705da228c453890711be074c756806b041907a60c481e9042617c2123c18904c20fdc78184011e2a0184719803d04be07a420f82470fc60144abe8f1a83d3078c0f494211cd5091e130805d048e4b842798f2884c303e407b8f211dc20af42d7425f80c238cc01e805d0b6e3c6c0fb805109ce4b8407c825d8c223c82123c50d1c1a17c407382138fc6107a106d8131e5106ee6ea82ab05720ac47648f291d5a0ffc203829c80db52ac735406b8c5a18ac2ce85b71e3613b4264406585520ab4770859f1e510186030806503a23a2a030c0611e0606246ea82a5056a0aac15c82b11dc23b247948ead0b5e0ffc2039289005214341e88f211e2e016470d85b3020e38440348deb1d723c6a032d28900c23c0c02e8dd50766106411688df03c6229c11840618242062402e8dd507a60fcc1fb81e302d24a2476494c70ce2108c1eb804f229e3c5c3fe8ead2d6652e402082a7047a3c848548e8a80bb18bc315806b00ba3a2c0bb817d02e238cc7818e5107ee4a2476494a10c5e18a4032405d80ba3c940bd806080cb0ecc1eb806480bb0174728816f00c101961348eac80bb0194035862f0c5601740f1820d042608447358f151c22026c0368ec9051a21fcb25406d87ee3c0c0bc806183a238ca02ec06100ba01ac317862d0c5606ec708806d022604a40908e6b1c66026c0bc884f1e0622ec1fb828d1d9101b6036806b02da3754317862d0c56559ca7e92730b3a16cc78d88030992243c45f828d04b906ee036806b02da3754316862b01fe091cab394fd24e616742d98f1b1006132448788bf0376097676483f71e064a240bc8e32848f01b4035816d0c5e18b43158035005a059c724812101be0ca4719853302f23c0c1fb83fb1d920a2c4608911098e3c6c27f83b1165d06ee317862b0519067e1a49328833b067410081fd1fcd))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc028817b007a061447a88871e3e218cb4d97330bbe01ac25b83b30fc6573a049c03f25ce5a648f580510c2a47c40bd803d0c321674129848d069a0fcc89a80152f5643148f9403f8c3218548f8823d2d0a425c0bd803d2ace04b443c91091e6647bc27a80e107be411404d820101de14f4066887b10c6075401f8fbd07e61e7c1fb91e30126467a070c23d1f6e12ba05dc7ff0f3d00fe8ec82ab056a0ae4158806b233e46dc8f99183007e47a205ad6992f1d01be037968481270ce40ff82291a6229b4177887b117a096c8c195691f8a193412191f3055a541a035d1d9056201aa040c73705ed01ae035918280df1adc944406d868e25e463880330dce5b1200ec1d500da51f407e80a1003a03840378709251901be30882f6803b51f403786d30e16020463b91e9003a07548a9401d80de020403680150142497c8c182af28fa1c2417780fd003a07ac0e49108803b0dd48f58329002a00748ec801501ee15c406e816d02e22b4c86b83f30fad0206a3e870906ea47ac03680150142497c8c182af01fa52445d0821903c6024c8f4406fa8fa0b74194806d002a03f4799831f0a9615140f1806f23d202048f9958d056e0dd410c91eb012747c411e915301ee05fc06e408183c601b400a947d05de142c16382391f46454c0b680f7003a08bc8ec88a5032a06340c39327212e5e3c0d190d680df140c5d0958d0ece193cb2e406da8fa0bbc05080fd1e663c1c184831723061514adc8e3d06520e041a491f317420dd48cf91e923d60914a4e88ad29e501ae8ec8f3305560ad415c919f236e1e8c8f94069837e4422033c3f7233d01963248642807f044c4ee84a305863ccc085859f23e213c403290972f1e00fc8ec819107e20ec48f191eb07f21bbc372910921ae169c0fd80e5285101962cf91f1021627741618f3303160484091812719560a2486b91092a5247ac8f78349068e169c8228dff0eb900fe2cf8415005a00d425182c30c665e3cabc830f007e017630c91ee807f3ef4128827f0c7255e417784b48053019c792805d005239440358e33022a019478b803f066a2264b4c806d09d63c6a01fc03f00de1864745405d80521694728403f9e4200fc74580f900ca3c5c0148e5100ba18b4034822f1146241c18a808080d300a4728803f03e23a2a01fc0651e2e00fc79285051e4200a4728804d00ba18bc3168193037e39ac08e81d51bd600ec07a8095109e01a470880ff00b20a9442f84e9010101a60148e51023a07e4049403f80d200fc745409381de019478b80291ca2013402e862f0c5a213c04988910a6614e40a88f1b0b3a4e8a049c62f0c5a297a034cf2109ea03e40348e33007a01b402e88ab012608ba036c0651e2e00a4728891100d901a60148e51016a079403440b59e4203e427a80651e2e00a4728805d045e228c483806d80da0206b4c8f1a80db18b431585a7099101960368f2500ca0514719806b805239440e28e6b03a23a2c0ed806b2c5101b6036825c80df00a40f88e5080db0194316862909de12c42938deb00da0724735406d80ca18b431484ef0962149c6f581d51d1603e401496291ca1019e3098f2e80cb01942778f2109e21844792406580ca3a2c47d888f120a01040148e51012602ec719806700da02d2033c0bb1c66010448280671e4a00a4728804d00ba01c4152806f1dc20ad415b82af1e063ca4756880707ae4a4a037c0291ca2013402e8905008201c415280671e4a02ec719818f11f6241c2d78f2100de384408087fd010102d60a18e6a80df019c79280bb1c66063c47f886f11f6241c02080b51e3601bc08389e71bd502d6316862b016902ee020890500ca3a2c04988fb111e00a4af68e50816b14e4263409380523944026805d03ca07b40f78e6b1c223c541988ee101ee01c415a82a91e060fc4764406780ca3a2c482888d005239440338e33022a164cb01406d81e207046f5406791f60194745806700d307147354067911e00a4728805d03ca51ba032c8fb008201a40328f250b26019c7194065920622fc03688ff10de241447d804100523944026805d0c5e18b430f8f21016a039c08580ff020a01c47708e111bd6019415a82af0176024c7648f031d5a0bbc42682f5022a38ca05ac61f1e42064c48188bf00da23ec483804100523944037808186163c6a037c905120600a4728804d00ba18ac27f87fd054a01c407d8ee11f360b0c76488331d5901b631584f109de13cc2738f251e423ca478d8193021a02d46558ec91af63ab2034c905111a00a4728806902ae38ca034c8fb0082019e0148e51009a18bc31681cd037237ac7358095023a2132030c0eb21b500fe30d8f2e8053017401f8ec90052061c1f98f1500ce3c5c03082a5055a0aa47948ee10496042c08081071d1638446f581f3067225ba030c0691c6600f40338f170052061c01f8ec9009e0184792805d0c5e18b4315828d118222e445f891100da0b140378ee101023c8427a94ed10c237ac07380f901de13ec7458e111e360844a488533098d0206281810f010101be014806d058a18bc315803f1d920a3445c88a300d238cc01e80671e2e0fcc78a804f00c23c9402e94bb1e42140c57b80811d1604240818deb1c2207cc96e406d8c5e18ac01f8ec9051a22ec92680671e2e00a40c380611e4a18a4756826705de01b427a84f91e42) (ReplayFast.packedGroup 6 0x21242ba876d0e4e0454807825506920d34096413b88b204ce2f0947e825f2e7c0a68b84825b1f54404878d082504ae42486250afa15ec04741278e120c92091c5eb0d62280208bc8110d5e1ac42f541158eda1d9438492b480931944a8e400b8c2a087c11d8111022a012408a8615043e18442f685ef0b9621240888aeb164a176c08b8da91b6232ec6c28bef0b0a23f4005867904c6377463541179032172c2fd8d8b0f96337c69a8dbb17e630b447e800b072e19e412c82630eda403c6378579076e0bfa08ac615043e08ec6914113805a00cc3f08636821f259c60b85ea821b180c3048bec821313641e685c0820b08f417b40ff8f9e14d207dc46d28fe001207bc3430719038e07187270d45027e0fe809e81cb1f8425c40e1903a371206ec7e10efd0336335836080c307ac03040cb890a032a05bc111016d02ee3da8264816b20bc366409b8dd61a52049c22915e902461d5907880d720741894069840a04ca033cdcd00be370a031c3bd2131017622785e1220901463c28e16809b4444100904c80930f2c271404383ba441c10490a2806b1f0c239865d2f3900c6b4086d0803b16c42a840098a1a3832002c005001200140ea8fbd01ea0172002c04323e2001486b801d212e018c8f580311126530a018c04323e2018c8f584eb003a425c024800521ae05bc01e88a7123e00c48a99635045e442425581ef23c60cc400a8035145100c602e8069008647c403191eb09d6007402480512f1e001486b9097022a05bc01e804d006214dc0fe809f208a15b419a8011112a1a0496f91f30e9201aa031c043003a012405a8051800a435c00e9097022a05bc9334049808600148324043808618548a98049000a435c00e8235212d010e30a9153000a07c486b403585520ad48cf83f123b100c68f8800521ae07e408e90650a7a48cc19a401d83a2001486b9153038a4424024962880371784b8f40098092454a003c39d19b5001600291f101360624018801d0086454c02884ff2afa1f8c3ea80072d6648dc3fd80dd23b247a48f7817d003613bc43b91b70a4e188c7de4007800a47c4021915300920144abe84ff013606248f98ddd00ce4a2484b803d02ee08bc45188a5114e3ac45389327006a018c24a91e909e64b8411b8611000e00241ef919f23de5a4c09d83f71f7a492415d8fa280c753f404d8031003a59d4c33829f012203640669044806b010c8a9909702ee37743ea84ff00623ccc01a8113025604b4931813b18e602ec93f924880a300148f880e123de47ac27480510086454c024809b031200c400e80630be2580428691e923e60104248806725c205f40bb91d9212e0fdc09088eb233e5c6c0ed94eb0cc23ef432c90f90a4e09e2033c2b9055a019a031c04322a6012404d818900621f8c2f687d501265acc3fd91d902fa006c11791b7114645343118eb100c63ef2049c04322a63774944909702ee08bc04988a681c3001430891f081bb062401894b90fc6026c02191532d660a248ec801b0029026e018804322a6078c0f5963f2211024e8f98ddd2512425c01e8e5f046e019e03391d8809303e404d91ee800b00c400e804322a6172c0bf862505ee026c2be857b0aea01240f180dd02ba08bc2708059115247ac15284eb0b420012031c01d00864114bc8967e8063167400e804322a600c48f7862501f216dc8f5805109d2018c84b803d02ee0384038891101250386021915300c6425c0bb80310c4a16dc8f585e3031247bc2ce82a501c25e440fb8e1b23c600541f982b523b1038600e804322a65b64451890701270fd4b4691e9091e19a2031c031008618947998169045900c62ce801d0086454c04d861123e20bdc0bf81690fc205842bd857508c654ec15291e9008213c4031978f00620f7cbc892e080c72aac942401d8126184402191530126026c031801d0b3a47c417b87e10af654ec8f4978f09e2337c3008bd081270074021809323dd00762998043003a0124b5d8611006a47bcb3a853723d5012617b804906c500760218533003a085c822853d0a7e47bc8f584fd09c2184406ec2f702ba305c231401d83c6010c8a98063212e14cc884811701ba026c93d86112f1e07849d1801d23d614fc82240dd808647bc31285370a7a47ac822957d043a153c05c409b81e203ac7de801d2089018e03181830a664a2404d804302d25f34a06862505ee25842be857b08c63cf461082c72f55026e94485331e66026c8f585370c2247ba04dc5b72afa59d424e883e80c73cccb428533013647bc01890450a7e47ac2dd806e80635a140c1804322a6040ca4888c925fe037c7de9109130600c407881eb2c2e47a4308806323e2118c14b817f054a222c06e91ea81375a14021855d012714dc8f585b70c49010e0e890970c2a47c430c91ef09ea00fc2ce81bf2212045ca7f978f047a07547de809501ea026c437948b05de010c8848201208a080c8f1861923de00fc30a91f109ea045cb4c91eb0a6e026c48f856d0e6e227c07081a90c0603949738093285e0e52072d44526c6336a070c201208a080c8f1861923de5a648f585370862066c0498cce808718648f780f5007e167430a91f109ea045cb4c91eb0a6e026c48f856d10de522c4a5889f025e1484294809500520684307871116f25544021409b8c3247bc01f859d0c2a47c427a969923d6)) (q (ReplayFast.packedGroup 6 0x16146d6977d131232541cb93f50e422f942a48203025d039e301803e8003186c30983a70aea04446828d030226000489f803f03ee07ac0fa8bb9237243f481783f3038a072c0e490190152196c22691b12c423d3a000c4dd0a82337c08985330e6e039c8a08f0d0002112c41189a7134a267c4b18929129e486c0db86730fde13dc15c81f90b3626ac43641f98a322be20dbcbb30ad636f2000cf0d1dee044c39385330b3a1cdc000939309a644d41d594670e4215b40db891b21fe23dc0f5860c81cf1c9c299859d0e6e07e407380f901da3ddc05081db28fa134c83693930c8e5b920fcc4f50ada246c47b860d197a33f438092c112ee11d49fa8c8883e3062c0f88d05007e07ce3058cce83e3055c01f41ef83de11446b388b51af107be5da82e31781007e816801e83db1a1400a41e990420ea422a86db0dc61bb4351855683cf1cfc42541e594e600e20eec3a71a25011639993f70089074e39f8cc8839f396c8a441bb83763fdc0fa90e8837708040f59008837357d41c0947c835316cc35b419d83e23e220c9c251057631c4363827c82830b04567412f982a283495f8c0d074e037660185ff181102f63a387510d1501b6045806d0c49026e02c857f223d01b603685090746022c752845524ea1db47a18229104207141f296b30b625f9c2f08123017a4e6a036c12f013601b41d1808b01ba115437185d9150205041f196b30c4903760e2812e80db1f4c13d822907462084a0685b1155201b421380dc813704bc1d181870452026c0e28455209611dc8a7412f930a0e8c1f4812f08aa0b9c3e881e0825f0e8c1f48187011608a409793b724ea5a1c1c586e30282021c540954118e211dcb5a8624825f022c31283a307ca0fc40c99221084e208411483ed0b1a163c3c9808b0662274c2d883f3089a11bc20a85e3011620840d9851f096e13043c18675079227140978b93171e514c5c6419387460f94198844d0116026c0ca800b146a4a542a9836281371894045c7f90c3200fc30b808b074620842f08a610d76233c04d410390424cfc081879501c5022e1d1819308aa022c41086b70346118c135819c8347208435b83a308aa49d43738257033b06cc1024193845211da045c0830116048c0a48a5a83230b3488f418f8246438a0c6c2bf05760f8a0c3c2c90c89026e22a8fb305ce026a091c423084a016208cc5590ed9032e06586ad24320b9417483ad15fd04563358c0480fb1944b4a403f830e2dc401f8b7700fa19e433e8b73022a2dec7278b6d28320e6a08ac18716e200fc5bb807d0cfa2dcc5bc8b6b16ce5c645c08b7480fb2de40c38b7116d61b245b3403f96ce2dac0c38b71007e04444248b6d0b0601f45b48575022a19e435786b111fa172c2f58624822b2de401f812d02f501f601f811116da048c11d803f96ce2dac0c38b7116f22dd401f89e116d100fe01f8b3f16ea1c545b38b6b030e2dc42568b790f6227044de807d16f64e5c36486c1134e26944cf86790d0e1a248a2891512ae24a490d94190a622db42c187cb0866234c52692a90b9e092408c83b908e60e7a01fcb6716d6061c5b884ad16f21ec401f8b4915222ccc0c782dd0e52212438483eb1f0e1444345403f807e2da408a811110922db49b381238c0a2dea08acb6716d6061c5b88b7913c22dd201fc18716e22dac5bc8b67031a00fc5ba86c913fe451201fc8490aea00fc1c1838500f20454312403f96d604445b685831092061c5b88b670eda19e435788fd0b9600fc0918624831b1cd40c3818d031e0e0442485752d29063e5b88b7916ce2dac5ba86c90cf253148a2418d830e2dc45b58b7916ce275472386791bba5314424911283171cfc00a418796de2d9c5bc8b6b272e062c59f818716ce14545b58b790e02267c49e8dc103320634398872b16d22dcc31589b52e562d4a0c6c187134e255c4b1818d108e21145ba8b7706762d9c5bc8701102e27044de866d00ae2da20c6c7db1071062eaa3818796ce14545bc8701102e2dac5bd8187167e1c7c0c58b530d9a0b5c0c68b3313aa50d43b98944831b2dac5bc818b16a6061c59f8b670e021b34b1b8b4916f617ec5b682d70a2a1ec418c818d16ea192c1cd855b16e506369ee8b7b16ce2de4380869729d22dca0c5cb6b0b0a2de43d88b670316427c33f418b830e062c7e0822916d62de45b38e4f1b5a2db40cc84772701062e59f8b7b16ce2de43808b6b0bf6011c41685ff16da06644d38b690cfe255c59982d10e362dccbd0941916ea19e47628a94830f2dec5b58b790f62062c0c6818713aa2cc4a9395a327ba2dd41b386792f3106365b3851516f21c0404b8b6a83172d9c28a8b6b16f21c0422c8097030f2dac5bc8b7b16ce1c042ff8b69105a26944d387b10bf62db402385150b0a205c5a9818525962dca0c2c62b0e2e1f247aa896c82fb1cfc0e7417b909200fc408411b89ea046c303886c82e324dca2495df069a05be384879c82db0eacbdf41578c02180c66d4151833a082410582031fb9053639792ea828b00fc4248d530ed9050e1ad94af06b904ee13b8cde825b185410f412badc607d40f88fca822f0f2c2718bc0822b212408b803f847604ac01f823d02220d8a01fc12b032209042ac88490aea1c9c08a85d90bb608f4088812d2ace0fcc1d6842708ae11b409d803e825b04ac0c882410ab2) (q (ReplayFast.packedGroup 6 0x86a056d3530d41014e1038052814314340ca805880eb070c111803e80df106c0f5819c8063078c0e18305158603e407b807503c204840c1968524e60284342806f25121e849ec80fd141e00c40b6840b184208140c6827d0e0e1d4a018c72907ee0f5c01880ad05d20ddc1ae40fd83c65a14037858d0b764a2430b8685024203f408586d30db2154408e410b83c6048434292892d0a01bc2c680fd0b761e844248617030649cc0718087010a040408583f707ae195422d86b91cba04760ab854303dd042e08080850816308412882a30c8209f207ec27302de16a2050c3e703ee080c879407581ee03e456183050386078cafa8453023a0494a3f95b305ba050c050807502c21102050c30503c657d408e845301f2070c561812501ee042cad94075abea0a5407e805905365244a5780a102d6076403a84a109a50496a5780a12bea298435d81670d6e163410281d930c9047618281e32bea114c05080f701f22b0c0e181b9297e0474018ca6100621aea08ec30503c657d456181b9297e5a04a4894af038651fcad9883b00ea042e0b3844081ef537407c830503c61f6c4f792152a8e5ac4b1e872501ee51fc18181e681f303e40fb820321d503e68a881eb220d03dea488351130d01162b982548027004c39f883c802708f439f936303a24b9c10a8c632a7e075c00281d5008a261c0c5803f00263d9c07d9353192e36b47d3820103fa0fcc7f740458dc21b4c40f80f702160112076c3dd1a4502e61c68152815f12142e3829b040a06b406b923a801f003c2c7847c813f1c142a440958bea0c8a024c72300b21a7c02440618c561c5c5df40278cf64a44a92802680b70a1c64440078cf219f40034041acb2419c35c401f815e00fa00bc05f1a1d004e1c68f09002900462fd85ff17b219ac5ea4007a98a33f2001c2d5073254b4222846f2e9100060008617002900060db8011000208f40f181ed0e6e062c0b48003038a072410b8f77002e004cb4c8553003e001a00bd13f21063eb481780b91f39004e0098f99200e524c89d4013a8ce005c49288ab045e05fc0bb908480070004008823d02d207b4312884903c61cdc0c5800300265a6402d817f008243f422496d909ea22a404a89211f2615ba020c001002208f40b48163002650b4001818b03da1cdcb4c805b02fe057404f8ef1237e010427880611006052c8418593105259448179327043a22946c191b880c33bc40ae816903c6101420383fb0fbe08948c891a50a9a013c15582312aa6229c7bb88df03b60184a3e96310e4e0c6c893409f800200440b480130006062c0f687372d32016c0bf81e301f213d411788a9124215b40b480b8812b03e439b81e3045e22a4490856d0a665a640ae816903be076c030822507e610141fe84011f4e0254776809f0a7a40aa04fc0f9045e22a402092e1024a013c80e40958a02136ca6a849d2f02305c3e080590d063dcca408ee680c30874a3e80fd2b721c24c04872902821da202dc1e3239a3c348e090ff28ce005c48e892514e222ac216822f1f5e05dc0ed90848027000c000823d0022078c0f6873700b6004c8e690ff239214dc274856d1236249475888ab20be40c410e8d832375004e000823d0022000c02d81e302fe08bc454892103da1cdc00990fd21f613d429b856c802700040f1817f045e22a449088a3002205a40f687370316004c27a8017817215b2009ceb1000200440b481e30316471c27580610b4240bc67c821d2372004c23983ae8027226c48381a50bfe131400980170341016e0b480f901da3ddc7868449238e08740ef85a123724b348d88435190d000e0008011047a05a40f687370316450489f90e709ea000c89d9699227a14dc2d08cf900b615b40768f77043a077c89c92cd226e10d40fd8c9a80b75a6489e913f123e23d41aa848f096e141c72e839c8007439c89f805b012a076c0018f98812b13d483683e1195a164c66f813d29fe22242fc854680b705a40768f77043a077c0ed9139259a44dc83684350b26337c65185fb19490046000823d03c607b439b81b702b20884111848500b6450489f90b10b4a05d427a8155112a248400885c12d3207fc04a81db1eee15ba008c001047a07b40f181b702b20884111848500b642c48a081750b4a055444c88f3112a24344908891113a439c89f84f5013e3d1c08e846f0e6e062c65d8cf9012a5a6489e8537062a00442b6860d00265aac7bb81a103be10e489b409583fe076c7bb809480b71cdc0f881f9041a3ddc0ed805a841b58a499685a521fd016e07c8f0d237e016c84141f9ad3207e47bb95b903f71c9c89a8e5c83f358a499685ad21f507c686690cf01f213d40bf822f115224842b7856d0a6614dcadc90cb2d3236ba0acc1e30e6e07140e581c9035e34fc7bb81f103f60ecca3f82ef02b23e542eb81ff045e228c452888f14e207e48668f8d2bfe43220fcd32d2bda07e20ffd141216241b402d913a83f73ddc69f81fb21625cd483641fb845e22a449081fb219a433c27a856f0ada36bc29b9699219507eeb9a932d03f3169484241f1a26e46cc86385a5265902566d78f932c5244fc7cc85272275000e04a80028003062c00084ae836f184c00a4001802a07b40f8811103164c941d3800101ce33246918d210c622dec3809315134e26944cf893d2436345c675862b0f8a) (ReplayFast.packedGroup 6 0x1cac040820302b20dac5fc8c31142a284c22e805486d71bd421e420383c60f249bc836a823b174c68f81b9007e0e1c3ec81ff0406047468086011a9a30943d8842f1a51047608e8cae870f34040dc803f0bfa33d2137c47f104d09ae137826b00b1035622e80d483f71cfc0fd438583ae0012183c30708d90e0e66e8cbb19de391c67b43798f4e1eba1bac4410bfa084215ac24706e2038a13cc23f05a605ea0fdc7db04f105660c482290352101440040b183ce0daa029c37900a63f9c0fa90b6812b099c019c3752cbe072441083752cbe06cc0ac803308d22984b30942104e6178414082e1070607ec123815301160ad4197806d00b2098c04a80b1092e184c28741fb807e079c040914f03f50e0e1ba81bf2cbd0dd6170846922de0dd21bfd6a101ed0dd61ba8d1f07524e140cc8cc519ce36b4680437587060dfc17096a906e90e0e1bf87c3028e11a41708383262a267c90d85e12d52550c01f846f0882182cbea8603257e307c1d38c3087070dfc17096a9070300fc3018cbc86ff348c23f8cc91a0a4c544cf893d0752610c9c241c18d02345203ec6e1062601f4b78407b807e52440e089928093091c03d804886f7123420081e486f3014c0fb820b1fbd0336ae780cc8013179c004437586ea00fa1bbcd2306eb180c68142df99b217fc681426d834633da019c46b074200dc01983a504da0b7c1f483f90b220f3a0f2d3c503c9085e10b81e4833b06740f240d981b20792092c12503c9019e03381e481f303e40f24025804a079207ec73701f905560aa81e480cb01940f2406d80da07920a9c15303c904f639b813c815b1cdc05643738e6e1df21b8c5d103c9012602481e4812b02540f24145828a0792045c08b03c902f605e81e48327064c0f2420d841a079208cc11903c905ee0bd81e4824f049c0f2410382060792087c10f03c9002e00581e480fb01f40f240e381c60792082c73702090dbe2ec81e480f701ec0f243658e6e1a1206dc0db03c90d8628d81e486b71cdc1ca4045808a0792088c11103c90a3e14781e484e309c40f243558cce07921a7c34f03c90d4e39081e486a35f9c0f2425584aa0792109c21303c90d2e48c81e4868f1cdc48443438a4a07921a0d0e503c90ce679b81e4866b3a940f2432fac420792192c4a703c90c8e80781e4863719dc0f243199082079218bcf9503c90c567c881e486273d0c0f24311a6020792187c65303c90c2e32881e486133c640f243038a12079217ed69503c90be672e81e485ef15e40f242f596560792177cc1703c90bb61e181e485cf27c40f242e5a5ee0792171c5b903c90b4e2ac81e4859b5f040f242c7a30e0792162d58d03c90b0650781e4857f549c0f242bdaf02079215ac4c303c90acec0481e48563280c0f242af88e20792156c6c703c90aa6bb481e4854f456c0f242a58ece0792151c46303c90a86b2d81e4853b4e4c0f24299a9c6079214bd54103c90a4639b9430851b51c40f2428b960a0792144d28d03c909fe56881e484f70fac0f24279a5aa079213bc69703c9079e39b81e684df1a7c0f2426b8d3a0792134c38503c9099e42481e484cb1d840f242638ebe0792130c75b03c9097e3ac81e484bb1d5c0f2425b8eaa0792129c75103c909463a781e4849b1d340f2424b8e520792124c72703c9091e38481e4848b1c1c0f242438d62079211dc6af03c908e61c481e4846f0e040f242358ec60792118c57503c908be2be81e4845b0e1c0f242218af6079210ec76903c9086e3b281e484331db40f242178aea06bc2ec969e81bb037460a40f7a44203dc6ba418f8742063a10ac73f1a1d084e393837284231cfc67c42098e7e336a029c20900a505662328158841b2124312404586f60112050c2cd0141081e39f8c6284071cfc93441ff8e7e4d8a0fec4d11a05024e7fe809283f7078c12641f9903a0e4a048c485012107960f28ce483e308f410f41ed847a02da0f2c1ed19fe07940be897e83df066c4d1845d07321b14361844525fa37020f6cd1d03ca180c67f41e59a361ec401f81d91a3a079467f84811a36488433583a70df6344496087011985079668e8cd50bfe33fa0ecc1b9007d071e3dd869929365b243699754838708f4054c485015106e639f97cc829f053c8a8820b201506de3e187cb19e9053e0fb903e825704ac6eb402b9b0e36ac0158db282573f8c1de812a82535aac4d88439127d02be144880e811b51dc68f40679a0a017c6c9808d00cd02a61d0814f02d21f842e380af057e109411385c90b8603443fe401b815204a410b844f09a65084041801a834b005c68240d98e4e036426941a38bf6340a0d0ccbb19ba31245ec8a9119dd004e009810a833b573c946857500ee3bbc312418b88be1de207fc69901fd060e37a8b9912e905fe13781e482ef12942ca417597be313c2308d1482df3b2c7bf90ee82db5a643f085c10a0a2d1a092c8490faa04920b5c4670009056617088210d6e068c136820481f3022c07c41558ae661720a9c3891571050e6578cb50bfe327a032c76d00ca1daa06ac0d5189505067838a46827b042c2f2801305ed04963dd83eb0be6071c35293350a0a202c14c93b307b104864b189572e7e5b7c1428367065d02e639b80b8823b180464f410b8e7e27ba07ed44505ed03e675283910bb102e60f380b880db119c03640f78e7e)))) (q (q (ReplayFast.packedGroup 6 0x2f6202bc03f047a015404886f52a22267c49e80272db6066428a89a7122a0054b9d921b0f62015cb888081151a325460a80e106ca0332040c23d2e22255c04886f50bf6606433c808108de20c4b8e8c872f76301a040c0910dea04bc32583b5191a50646434057847a015404886f52a22267c49e80272db6066428a80152436269c4ab84d503025c743a0846f090a04bc02b85ff076a320a02bc0910dea336c0fc80ad2981009e00a80910dea54444cf921b134e255c68287110e820d9c0138ced0c121f2c01f84d5255208f423780572f3e5f14be7829502ba15da02bc46f050e49bc9128c88804f024437a80552a22269c4ab80151a0a606433c899f2436015c67e802716ae33ec68087bb06ca20aa02bc95701221bd468298190e221d0415b8679122a0154a0c8ccf0a26182c296803f00ae4aa4237871101221bd4079922100b5015e6828ccf0c1600fc388805501221ddc51f8099059e5aa4644401580ae341438890a114ca29a402a85650aba024437a9511134a253c49489a712ae1ec404e83a70e5a33b430487cb0b0600fc11e80810b962ca421993bd0b2e33ec29380b903ce3404044914f0fde3d740bc81730cf21cec18680151f3e3fac6c040b98e5a071cb688973057648ac0698078813b015c8508d0501221bd4a8889a712c61ec467e92c1013a12bc676823d087602040968d00813b024404e803f047a020405b85cb1d42340204ec46f01221bd423a89771912178439a942f024206f405b8d0080af01542af80910dea54444cf893d134a269c40b96db0a2a2c8c0cc813319b6015c09c8d170fea027405b823d007e5df464a8097182a19fc05c409d813a2a342c28929012201543d88327095e33e411e975b0102047c21f824f0b9605dcc25413981220e9c0f884ae80af01542af813319b6024459185150dea54444d3895712c6267c0f38d2100ae345c1d3872d0fbe12bc0ac823d0cc61cec040801505224e7a02bca8d01221bd440b973f0fea015cb6f832b0e6a3052099c05501221bd4a88899f127a5b6c0cc855f243626944a787b10bf6180c01f823d0102172c10f81e70266178c2f3813919ae1f0c75095830ce6334c237873b0fba089411180152afa55dc70d4139874e04dc04895830c96344a09bc23d08de5c72099c1e7047a02042e58091199a33d404487c32b0619cc237873b044a5a941b980148133144c38986f5102e554451f8099027102b604889e1026e5c2468740919a06024469180ad085504361d38d14815b043401f81ed0159043668181058122180c69140ad812233a468f8d2303ce0434ac181a308de33dc68185ff0c06336401f814b020a26641e689631a2a12fc0568033263104366748d231366253c0868cf70266052e6818d1f0f561f0c08285cb079a07043f54105820a039a099cd03184e348a086c1a31a4503460fe8cde819b18bc31682331cf902a66918091837200fc0be895e80ab331c048803f00aa06e466440918152310c0488c81197207bc65e40a9819a015466480a9012232040be80c8819b02a402a8cc903a61dbca0640a980aa07ec664409180aa174c66440558702015491080a880ab0e04663823d043e024465d816902da078c02a8c81198e3004662871f08e63064510982117a6007c9e18cbe80ab0154054ccbb012317ec65e4055870208f42428c81198e02a419e80d500aa002430980cd217501a63f082b305360a54573806925261e3c1524009847a12140b4822701a25c7405487e12ff6001407d8091058a0acc0048ae680ab0e0411e8c81198e02a406a833d0cd6032c02a85ff196d01566408cc7153e2a6c6998d2f0b8a32ec02a866b1a4902ae0928b5880df4b34a3f401ba8fe4b3400d405da8fa078200dc13328fe520403781b303624de4994938d06fa021400d80ab03ce0174237810d053e0af412982832cde08aa02ec01b00b90436099803f01630cec1a1817506ee02c423f8f4f081a4c544d392c10173027c5f240b19886155466340ab803604cc037938d010a021c1be932926f251fc19d80ab0c4a172c02e846f021a05d405880b906b602b4340847f082104361d3914e816309241a0405daa8651fa00dc13300de4e34ae8947f010a0df49bc844d0dc6006c02e406f826657d401f947f067602aca40964503c21b6c37186ed068a1a8c944806f01620004041829905f6052c5f28113021902ae107823d30e602acb22434397ea304c2308bc28677174ca3f42558462095213cc04f218505beb42816e84bb488401f4203868605ea0ffc23f048200cc13c807905a6187c116821883f3325460a963718ad076665290ad1b3505666918cf919921dc46904147a94a0d52098c25d245503f612997610d4501ae256852a80271cfc9d88013019203f439f81b9007e0474300803f033600642e98d4f1ae6356c2c2862b0d021f342e6806b2236317c09886dc81fb340c064c013023a051c0ac81b9007e006439f898301fa33b466f85cd20b603246044159999e051e08e87a70dea051c08581b908de00fc0cd84431996066c37a9511164624fc4d2897d0c6a0cea0a3c60103b1004e08e881f06d607640f1819b0e7e042c0ff820700260204237872b0406172c0ac814703f21bd422186011d4231720fcc6011a9e35cc62f858503f10dae0ec8d03199e04740f1881f0e7e042c0ff82070026) (q (ReplayFast.packedGroup 6 0x2d43d380db0bc203fc5ed854326e2267c90d860b0436333a07fc013016a036c1238237057e0b7402a831f04b2337c3608cfa81b7004c0f28007007e25dc3e183a101b60abc6048cfb2fde5e7206dc007007e2f6c0f289770f861e9c604979d136221649f140078026036c13384dd19be1fe41d081e51a0203fc5ed82af00aa33ec98a86c9133e001c90d8c0900b6158a07fc01301b607943fc8c89183230241b0819481b70424009826701b606e40b7822902760e843fc80ed055e015410a9315088e03fc19481c08213184c009826701b605bca1b80b50212004c133816f286e267c49e82090bf2084428b89a7005208f41d08a61131a070c0b481c10b021e6435f85f7029606641238273055e04cc73482a3042a0bb412686fe8213004c06d82290ff20d8407fc01300aa1c044d28929134e099c0b7815d02160b5c03540db802603fc3fc801100aa14542ff823d016a099c0be83a1055e0de42fd9315134e26940848c850366338406d8b5e821324a448a85150e0216146d68199027e322c6688cef030a0e9c68340118026099c5e58be117ae1f0c2fd85ff17b22f5400883a717862f7cbdd803508e604a207fc7f901fe10a460c823281ff03fc3d387030212208c2ff89a719060e9c646866b17fa027c02a410981fe1e9c381845f18320b549b889a70bfe070c0b48c030212303409cc06100a903fe0098267192230642fd8c11038633d205ac45908d6119c10780b50346052c0ae813901fe070610881c3021503fe00982d504ce05bc3d39371133e48fc01f80ff00a904e6107859d0272070401f41398026099c0d1816f0f8e11ac0a5845908ce083c05a87030f4e4dc44d389a5129e267c0ae82d5027219cc33c810b002653141b081791b3a082209cc01304ce05bc3e387030f4e173409c83a106c25e6c104851703b1068e05a820f08d6068c5e18603002200fa0d1c459041e180c01f823d03461e9c9b8899f243602d411981c3025e11bc115423380260e741b085fb180d068e00980b5041e099c6088603007e0d840e181a2816b004c233846b04ce02d40b78c9118322f8205dc179074e047205ac459041e1e9c23580b502964dc44d28929134e0b44381822900d7004c09d817702ea245402a871b0a2a05e43ef82b1042a02ec55d86c9095a01ac346970b0a5d02d6233846b08b202d401a8bca816b1e9c3e1871f0652119c22c870318324ea42fd846f016a321c11e822b83965c72107c01304ce340422c846b17b61e9c9b8899f2436119c107821b802607946448c1918120d8401f8475257e06f4109c3a719f9083e2358bdb08ce06560f28c89199e0e7460c860b032a3022106c0132d1a13a487842078a2a180c4d7803f0386079a101c5fb1a0107fe0ef86f883fb1c7438b8d608357004c17782a9055a551414b4195838600fa0b1cb0b053e06ac0b1835681ff066c07f8ca0813b065464381591f86148c603405b80b6079202bc09d00ad076604e81d883f7027426a41f9813a07e206ec09d01b907b604e837a83cf027498c402b813a00aa033c09d00cd069604e81a4828702740a141e5813a3412076c09d01d9074e04e86cc802f027400b4157813a055a08bc09d022d04be04e812e80bf027402f41c7813a56ca0e0c09d064d06f604e84ae8373027431841b3813a16d20d8c09d10e5068e04e8960832b02745fb4183813a0c720c0c09d06c505f604e932482f3027468b4177813a2a320bac09d151105ce04e848c82df0274690415d813a32520acc09d19f1054e04e8c56829702745f2413d813a32ca09dc09d19d504e604e8c2a82673e5c03a412d9f4e0e847a48b4b081d04861f881e4823f0ecc07d411d813a336a08ac1d7039627aa085c09d182903fe3c09402811f1c042b340339a06023c3558033191103de01f80532c7e0c12079c00b01c3184c19b80890c3e18842f580130425033e00981fb04da348a066c6130101032636b86df043502060ca80810be2004ca5c80b983f6084c26a40b78a86340a056c24701f5027600981fa8133078c236947f02de078204ac1d729e1024601f808100260834118821f12bd023e7a78d028103004c005407f8406083203cc013004f0ea404a846900660b840a981ff0032023c0138811041a09941a9402780660b8423481530032023c08883a90faa1aa414080792d760a9c2074019847617b40bd401581ee2ff2009c01502fa005400981b9027600540488013003206e401f808101921f3c013873f00aa1ec403f8ccf214233f428980ff19f612b406781830cf2535c355407f812200542e98013003206e401f808101921cfc02a86f50a2a066c03f940d01a9020600a85d312163222013c015002606e401f80550122009c67692ef19b9009e387862b002a06e401f810b08de015404886f50f9a020401385f9199502063038cce804f1ec428a819b2cce01fc21b89468027005439f85d300aa024409e92e7040e0474009872b068e41ba00ac015004e33aa02bcc47190a16d466e84870229009e048801500aa337c52c85b50c0617ec01f8cdd047a0e9c6718403016e339a00ac09100aa1bd440b9511134e267c48a8957127a005401396db0a2a5d1c0cc80570642180cbbe8157074e325468b83a90e1e1fd49c2874105e22f9202bc027002a024401f805724421aa496696a108b203dc1b48be50bf6) (ReplayFast.packedGroup 6 0x184c068937927ea617c089818081c7004c11888c880eb004c00780950092006e04b81e3076601d4048801b08da11e405780db01a3092400bc21d048a0344301801681b7055c0f981e4815f004c11892fe8037078c00d83588123004c03c817306e2185c162401b8122006a024c01303c6003c1d980af0196186430a861b03ae07540e8804902f60dbc83d8f7d024e006c4ae81a711aa3cd4bd5909520c609e407a811a8197004c08081e3019601d449b80bd069a463418c80e308da03fc12f80f30c49032e009810103c60d640188937017a0d348c6831903d251fa057c331033e102204ac0950c32186c05740bd802601e411b8172815f004c12080af03c6003c1b783230092045412a861503aa06fc0938151305603940c040498026003c0648323048208fc1d980bd048e01e4162804903623f2205ec013047e09041618059028e4aea057c00f012a025e00986190c36086204ac11513d60714095407d801605ea020c563195d00763028128801f003c00e804102b204740f2807d2442180401f407d8026003c00e802b0f5a01040f280a900aa4c544cf89a5134e1c0440b817502ee047433c83b302ba0e6403e817904ee069203ec94f12c618ac38c87c52f0e50443328aa50fda0b6416d85890b160aac42a4041801e0074020800f05be004c007801d00561f0c3d687e3076601f466780330e3a025464483990a46189c1ea8c09007e11bc065823d02d25fecb8e80690332062c5ed40958c16097203ec00f003a00ac3e187ad0fc617fc06d801180260ecc641839901aa148c30183d5180600fc23780cb047a05a4bfd971d001201a40cc818b002100ae015807d19ae17fc680407d80260444020cccd0bfe33b2015c01302b204440b740238026021c041822f0c4a002c2f8401d8b3a07ec007c055003a19e40078023005617ec0b78771027500ae00e800f004619e466f87711a01009e1d985fb038e0012007c00f0039008e009824300810076009823104920ecc00e82630596009c0888055226a008c312850d0bce02bc70d851d00fa154cabe8f6d1b1e0f2499684828047004c131825b022206741658231049208f411f82410bd6167c1aa8acf11020554089984503ae0d44936879d06921acc15080230c7d009e67b80130cf2007413182cb0082056400980550f66337404a802b0d92009c0d58cee812b004c11883b30262172c7e183850c49010600980190bd6087a015c013004e010200ec013026e08c4099801d00560af404a922100aa4fd400980d90766099c23f9315133e486c4d38165007e025c60897d50c06150204bc7c32faa180c604409580260ecc06c826708fe084402a804188621c0498a89a719ba33b46788bd90c06145404b809f020900ae06c802b24420102015c01304ce1f041d9953301b20ea441082490056147402083a70d6a163c102863f2d024b6c07e82c680830ecc0d0402b802600fc13387c1104202f423b84410055007600983a904620924144833506260914b54801d022e04441d387c10082154200ec0132d520ea4118801d012a189200ec013048a0ea41188249003a08fc120810f05a615443e0804101c1007641080130462092419b821f0f820072099c137076604cc07d4041802614043f08111048a1b5c2de8040826704cc01f817f074e04fa0bfc441042104ce09b867900260d841d9826701b211fc02a81330e024c541d389a7133e486c0b2805702fe086c5ed417f80260d841d380d90766099c23f9315134e05944cf923f127a05a411e947f2db600440cc800304463244646846f0e2e1a6a0b2c14b03ca05e404f810a826f004c11882490cf2009c17e8133074e04fc89a8136827f004c06c8267007e04fc0f2813b03de057209fc60319fa32242a087170c4d04de00983a7004e03641d9826708fe015498a899f127a1c0409f81c70066117402b96db191a066409b92c0827f004c1d3802701b20ecc133847f00aa4c544d2894f02fa04fc0b7813b03ca05740bc85852f9504fe009866b00aa1c041d9847f004e04fc6088487192104fe5398b0b091205a433c87c3067e413c20a85cb21c6044caa5906902fe4b6a099c01301b20ecc1338055046233d410881b719ba33b47e18c870c061a4c1c197d3007e18ac15e8361181904c667a83b302b23f0c0db904e825335942b18c1e81af004c17480d70621042606a8c88820b005401f40ffb0565bac1d490e281cf06ac68a406f88b201ba06cc00f19ee02a4681800718aa03641cc80db192503660078cf71a0602a406c80dba442039a06cc00f19ee340c674801304ce347c05485ff020a336401f83a70cd634540f396aa801f340c2fd80a8800f001c0078d02816b08f4734400f816a00fc003800f01b6036407f8cd881b3004c118823d02ca184c4c681972a9605a426780d9044d003e00980b5007e08f4003846f01b6184c30b8055131a065c08983a10fc205a428a85810f3216342e080ff19b20e9c26780d91cd204c40cc81cb035a071400783e904b217dc054894310b625644db92bf1a810366009816901a6036402c8123052503fe2ff80a881b7001c21580a8816b0414003c007007e02d43018007007e02d406d815d033604ec6d6805481b7004c133816f016a08a403c979502961c0c08582d1027654444d389a5125201aa05ac01304ce34040f28007007e))) (q (ReplayFast.packedGroup 6 0x11bc02d8025190d000e0098017007e006c014826701b20ecc010806f04de267c91f823d06fe00546048bc3000617ec01b40298026006c1338017007e03641d9802100de09bc4cf923f134a1ecc0be816f03ca00c41bf801508da00a2018c0130042052c1688017007e036438181e504ce05bc00d846f076601bc137899f247e269449489a7001e00cc91080312d5100ce00981e504ce05bc1d9806f01b21ecc0be846d02ba00a601e80290732542200dc0d90766008400d814b0e0607e400983b304ce005c01f802100de03641378039002a006c0b7814b05a21c0c0f289a51252269c00792212d5211ec018c1af0dda05642fc811d04620d5c17b83152eca5e24028806a8037004c00b803f0072005413380d907660084037826f133e486cbce81b72442004c00b803f01b2099c1d9802100de09bc4cf921b007200542b192bf247e003c01985fb0bfe2f343818031003500e60098267002e00fc06c83b3004201bc137899f24362884097403397b654b401c40218026099c1d98079004207946048c891a0200ccbe940398026099c02080148043004c03c8017007e03643d9826702fa003c1d9802108de00e40e3826f134a267c91f803d0bf2161c08e815d02c60e64b878178807b11bc01dc3b3038e08f4085815d02b25d24bdb4039804211bc03c8017007e0ecc2fd8025006f004c13381b70139009606c80550e0208f41d9971d2d1e015a010c079002e00fc06c87b3004a0154380931500424b044cf85fb243600c43e18563254e005436587bc8063004c06c826719ea0e9c64696371875009603c8021002603642fd82670bfe004601587c30f660044666402181b2042c510815c8037004c13380150ac6050a00bc0db0026003c010801b0766005a00dc0130766003c30b801b27ea01d200dc0130042003c30b8231012e000400d81e3015e272c2008025039643d406e8333200607ac80b40258026003c00d8021012e185c308817b03c602bc4e5840105ce11bc1d9809100a5008600d8021004a004c0f1800f0c32186c0eb81bf03a20dbcb228031046e02f40c1800500c6476a018c01303ae06fc30c800f0c360dbcb22811e804b078c00d8021001e0ecc0218039251200940188401007624dc01b403b801e00ec0dd803d202a404c3f4816f0c06340201ec03b0092077c0dd800f00ee07ac2ce8fcd20023ffc7b58ff5007a013c1b6404983760ecc0f08f851f1607ac7f983bb1ff100ee0e581c900ee1674024803b20120ef47e7403b8392072c4b4803b009501267e990350092402a025c1c912d2003c7c090b51ee240ec80f903901e213e424d403b801e01247ec8fd71fa23da43f484f90572013c01d80f1250d0126007803d077a0cb4820904320420db2018c3b3251200840188049060a072c0a781f71faa0ef481b404983c600dc4108d77158500de009810107664a2400783190c4a0ad412f824d0f124fd46bb846d00b900c601887e100ed00c600983b32512078c010800f0062072c1828ac302020c6415a895d102a11b2018c01300420ecc01889d70586139403c82371aee060c8064025803600841d99289018e009418281cb029e07d41059073077a451a012c1e3076602f40128821290211b40fa8e8e804b003c00d840103c602f41d992890072010c010807303ea004c0f180bd0096031c4b4800f07663b74012862522d2097c12680891f0a0b0ca5e92bb1cca0f1401b802f0d1601c428f89250a66154c2b69699039e458c8b2804905990226009804b1fc2436483a40258026078c05e846f076608d401289d704024fcc2364025802608c416194bd1cca00dc017802480e7004c06383b32512008407780eb01d201dc0b080731f0a0b0c1518f6c80e7004c83a80731ef501de0f1807680e7098412880a68093004c27c945b0c721f0201cc01b0092004c0c485e306160c3c1d981670b6e003c3f083250b6616740f180430c22184c1b7828f24aa03ec1d493e90d6a11bc20080390396014e05880048073004c1d4800f06460dbc02a964503be02cc7b68039097a014c6c740398026003c1b782570072123c24580531cc608348b0405383ea07ac80140498036062400781e300860ecca1096bb005a0224070914f25d203dc05e94b52de20262021c01300f90086009800f07665d9408880cd02f5006e024801b0042010c009800f0766014c0bd8625047e4b92029c01300163bba021c0130086006c02481e30766099c97295d1047e014c1f880bd2dd609fc236947f1bad010e00980210036078c00783b30202010c11b82b5271a032430d80ca8087006c02482c903c605c41d9895d00e611b4a3f8043037e617c1d684130fc201de19b837508820792039c10127ea5baa010c0130092006c16481e3076608bc1108261004202bc0718103046e11b403940218026006c024822100ee08d41e4401b81a2006c00780970041034600d800f01a2025c4f540d18026012400d800f062a02541d98145012e072c0e480531bae0c5c237828d0161025600981210621006e009804903c60ecc04a81452ba2573c00d9369271a004c00794c504324fd430982f91df2617c08984de8037004c007801a802f092414e8016812b078c05780e30c2e004ca17800f076601d616280fa80e701cc2f5805c8093004c04a81e3001e0ecc0248075039607240718219062e) (q (ReplayFast.packedGroup 6 0x9c4409401f800603b404687c3011e015200ec0b70005006e0c88059014205241f240118026001c10c800f000611640c8800d066a0cbc1898625047a08fc1208acf063606fc0e8835107d209f401780df002600fc0018459001a001c19a832f043219e400796451f4e03b40468f67082a02540e9815b12bd003600980070006116400783a114c20034123827301860164151801900220bcc19c81d50c490046009800f00061164530800d018609cc02c82a301820e8400381411e0e189461085e301010036009800f0006116453083a1000e0034b788107030e00bc52582a3294a0d5413e81fe801b004c007800308b229841d08007001a02fc008823d0036046410c8625063609ac0c883088037004c007800308b2003405f822103b60012008c013001e003405280a3270202fc016802f28fa000c22c8a610742004400d823104420a8c0028123031a073403d92730815006e009800d017e00bc007800308b229841d080070232086418d826b032209f4ad38a470c490046009800f00061164530800702e6092c1af82950dce0a8c032400d802651f4003800308b2003c8d580c5066a021c042824100da0034008817303da092c0a680ab06810046009800d000e46ac06282410c4a003c036833528fa0c440e981db0026001c19a8311001e0e8400184591f4e0fa40c980cd0fc2104c79f81a8801b004c00391ab018a090419a947d001e0e840018459001a0c440ed83e90326171c011400d8026001c8d580c5043219e40ed801308de000c0078007048201b4076845926da3e9c0468415001a005c0ad8f66801b09040118007800e003a004c01308ce5e5407c9380800b048c7d34003801e001c0b58005000632242fd815c8007004c002859d00aa000c380800903ca289c6048605199e0d840de40098026000c00487a7000a167402a8701001e001c00885870bf64f7c0de81fb134e269411e823106c20d2c494810b0b9603341a782d70e3604ec2cb8179026a1f7c14b812c80130014008820302dd001602a80030e0205f4008800502de33d46808c910a2a339c3d8882d0bfe011c2c289a7134a335c0c281dc800b004c001800f000e01540068c871912057490f80050bfe269c2358c830c062f2c1d3803f191a002404f8bfc801b000c0078007003600740f28035000a302423581c317b600fc006860b0e2e084c88a401d80061e9c02a8701001e20944cf893d134e007409d80472efa066401f823d03865c74085846f05ae1c6c3b98a050175007600187a700aa1c040078825134e001c01a85ff0c06001401f846b03862f0c60183a7181a0b54030401b80260154001870102b233b42ff8603144e333401f8361180d005e00987e1001e0e8468180a9000e08f40e181690bfe33641248231074e0d2c04985e301a6048c0c78c7105fd000e001800f019e340c054800700aa00142ff8467300a3364649820702190056314862b01ce3432008c013002202a408881f1037900460098111002200fc0f8826c8023004c08881e30379003e0018153003e180c625400380260ecc00b803f047a000c1b084852d42003c11b826908da51fc02a97fb018a17540cc801101b24f4c0d9899f1b5a48fc64493bf17b500460098017007e000c00782372d42047a007c013001e005c01f800304960154b508485298a0d840be801500361ecc9f089a7133e258c0088c8919fa333c0fe83990c561f2451f97e110d20b3c5ed858106ba0b141b882850c3a12a4bbd4011803617ec2ff8013002e00fc00196a106c2333408880108037004c00b803f00060d8416f4015802e00fc001848501ae004c05487b3002e00fc01081e500065a84242800f298a0d841d9815d023a05e42fc8d2d02b2052c0b480688007005c01f83b30006006c05487b3002a071c00e859d00aa4f7c4cf923f004a0e6408587750075009600981e50766017c0b4816d001e04f407d82450cae0b3417a82752756057c3fe9068803b006c00e81588043004c1d9812500cd0076009801b076600540f28003001e07ec1248231043203241918307004d006e0098003002e00fc007801b2d5206d423d81af042e0dbc8d695628037006c0128ced0026000c00d801d004a008401487b300b60ecc088826f133e015490d870102521c74522802a8043004c61a8cb11b52044401040258026000c00d801d001e00940f38c1319ee324c61382d711860e9c14588ed1a2a1bc409c4025800600a42ff80248053004c00783b3015a0a2a012cc831bee300a00ec013002e00fc00783b308b24b34a3f801d048e0a2c01280d50bfe320a012c017007e0ecc22c92cd184e007200dc01b002e00fc1d98459259a17ec00ec1091a05006e0098003001e0ecc00a85fb00b6006c07d82470516007461a8cb100435f4c6df401d84de267c90d801c8037004c007807c802b004c0018017007e003cb54847b035e085c17295bb2ac5000e0098017007e08f400783b304ce03643d9802100de006c2378029000600542fd860517b6016c66782d12d520bac0d7823106ae089418a976512ba0d9ca5e805106020b8c8d74015802600a400b803f003611bc13380d907660084037826f134e2314007801524425aa417581af17b233b416786ed0bfe3334118835705ee0c54bb2978906ce52f4028933305c633ba00ac0290036000c2398017007e) (ReplayFast.packedGroup 4 0x1e000c22c800114c20012000c00f0006116400083a1030d0016009800f000611640008011000e002400a8013000a003c00380090c2a01b400e800301da002c0068603007e07140008e1b016a17c2006c013000a000c0078007001218540368f67001602343d580ed0f8600742e5800d00aa11640f08fa7033210549c196da8013003c00184590002004400280070c4a08f412081bf007e002407686030039004600983a114c2061c1514005802600041168239001e00140a480590546001c00a9844800b004c000823900061164007801104420012008c0130002000c22c8239001e00140098011000e189400ac5e3017100460098001045a000c22c800d058208e403c8247000e08f40df803f017a074c00892550099004600985eb047e08f4124828b008a1e2456786e88003004c0018459001e00440458221045e08c40068007000218441d08a61000a50340918059013609cc076801d011a1fdc17d85ff17a9004600783a10026000c22c8007066a0864189800f0322004400c827b0bd6002c03f40118026001c10c800f000611640c8800d066a0cbc33c80110606006c00980830006003c00385eb00da03b42e580551ece453c00e858511fa007c649801517c6005c686870505aa00fc12281ab2cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39878 : (runProg 6 (evenMask 217) (s39878,get4 s39878 0) p39878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h91 h96 h110 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3095,Z6930,(R u1 Z4 1)⟩,⟨(R u47 Z720 47),Z4174,Z7806,(R u47 Z720 47)⟩,⟨(R u91 Z1384 91),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2416 47),Z6030,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u68 Z167 68),Z3390,Z7108,(R u68 Z167 68)⟩,⟨Z915,(R (R (R Z4461 u32 32) u96 96) u126 126),Z915,Z915⟩,⟨Z1594,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1594,Z1594⟩,⟨Z2671,Z6294,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z366 68),Z3637,(R Z7342 u64 64),(R u68 Z366 68)⟩,⟨Z1098,(R Z4640 u109 109),Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6492 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3829,Z7526,(R u4 Z566 4)⟩,⟨Z1212,(R Z4996 u102 102),Z1212,Z1212⟩,⟨Z2083,(R Z5757 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z6737,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3149 117) 121),Z6961,(R u65 Z22 65)⟩,⟨(R Z753 u111 111),(R (R Z4262 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1420 u32 32),Z5263,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2499 112),Z6094,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3446,Z7176,(R u65 Z202 65)⟩,⟨(R u91 Z961 91),(R Z4490 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1706,(R Z5540 u126 126),Z1706,Z1706⟩,⟨Z2700,(R Z6345 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z415 65),Z3692,Z7400,(R u65 Z415 65)⟩,⟨Z1125,Z4719,Z1125,Z1125⟩,⟨Z1928,(R (R Z5651 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z6545,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3874,(R Z7632 u64 64),(R Z620 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5021 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2194 47),(R Z5787 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2944 121),Z6796,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3263 u111 111),Z6996,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 (R u78 Z799 78) 112),(R (R Z4371 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1469,Z5331,Z1469,Z1469⟩,⟨Z2581,Z6150,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z262 78),Z3506,Z7216,(R u78 Z262 78)⟩,⟨(R u68 Z1006 68),Z4544,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1771,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1771,Z1771⟩,⟨(R u53 Z2722 53),(R Z6398 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3737,Z7429,(R Z466 u14 14)⟩,⟨Z1156,Z4926,Z1156,Z1156⟩,⟨Z2000,(R (R Z5700 u102 102) u126 126),Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z6602,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4071 u32 32) u96 96),Z7662,(R u78 Z683 78)⟩,⟨Z1305,(R Z5056 u126 126),Z1305,Z1305⟩,⟨(R Z2237 u111 111),(R Z5836 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z6862 u64 64),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3352,Z7042,(R u4 Z149 4)⟩,⟨Z879,(R (R Z4434 u32 32) u96 96),Z879,Z879⟩,⟨Z1518,(R Z5376 u106 106),Z1518,Z1518⟩,⟨Z2623,Z6234,Z2623,Z2623⟩⟩,⟨⟨Z330,Z3585,(R Z7277 u64 64),Z330⟩,⟨(R u117 Z1058 117),Z4600,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨(R u117 Z2744 117),Z6453,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3787,(R Z7473 u64 64),(R u91 Z529 91)⟩,⟨Z1179,Z4974,Z1179,Z1179⟩,⟨Z2034,(R Z5727 u109 109),Z2034,Z2034⟩,⟨Z2904,(R Z6686 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z699 78),Z4109,Z7736,(R u78 Z699 78)⟩,⟨Z1335,(R (R Z5124 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2268 u48 48),Z5970,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6905,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3099,Z6935,(R u1 Z9 1)⟩,⟨(R u47 Z724 47),(R (R Z4204 u32 32) u96 96),(R Z7822 u64 64),(R u47 Z724 47)⟩,⟨(R u91 Z1388 91),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2420 47),Z6046,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3417,Z7122,(R u68 Z171 68)⟩,⟨(R Z938 u27 27),(R (R Z4465 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1598 91),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2679,Z6306,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z373 68),Z3644,(R Z7361 u64 64),(R u68 Z373 68)⟩,⟨Z1105,(R Z4648 u109 109),Z1105,Z1105⟩,⟨(R u68 Z1862 68),(R (R Z5639 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z6509,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3837,Z7544,(R u68 Z581 68)⟩,⟨Z1224,Z5003,Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R (R Z5765 u106 106) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z6748,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3182 u46 46) u64 64),Z6972,(R u65 Z26 65)⟩,⟨(R Z757 u111 111),Z4270,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u91 Z1429 91),(R Z5271 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6110,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3472,Z7182,(R u65 Z212 65)⟩,⟨(R u4 Z976 4),(R Z4514 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,Z5555,Z1724,Z1724⟩,⟨Z2705,Z6354,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z424 65),Z3710,Z7409,(R u65 Z424 65)⟩,⟨Z1129,Z4728,Z1129,Z1129⟩,⟨Z1940,(R Z5660 u102 102),Z1940,Z1940⟩,⟨(R u117 Z2836 117),Z6561,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3878,(R Z7642 u64 64),(R Z624 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5026,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2200 47),(R (R Z5794 u109 109) u126 126),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z2948 57),Z6819,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u112 Z3307 112),Z7003,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z819 1),Z4406,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1474,(R (R Z5343 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2599,Z6170,Z2599,Z2599⟩⟩,⟨⟨Z301,Z3536,Z7230,Z301⟩,⟨(R u68 Z1013 68),Z4551,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6409,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3750,Z7438,(R u78 Z478 78)⟩,⟨Z1161,(R (R Z4939 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2010,(R (R Z5707 u102 102) u126 126),Z2010,Z2010⟩,⟨Z2891,(R Z6626 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4080,Z7668,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1313,(R Z5076 u102 102),Z1313,Z1313⟩,⟨(R Z2241 u111 111),Z5856,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3359,Z7068,(R u4 Z154 4)⟩,⟨Z888,(R (R (R Z4439 u32 32) u96 96) u109 109),Z888,Z888⟩,⟨(R u78 Z1534 78),Z5384,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2646,Z6246,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3591,Z7296,(R u4 Z335 4)⟩,⟨(R u117 Z1065 117),(R Z4614 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z6462,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3795,Z7481,(R u91 Z538 91)⟩,⟨Z1186,(R (R Z4980 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2052 u48 48),(R Z5731 u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2908,Z6713,Z2908,Z2908⟩⟩,⟨⟨Z708,(R Z4116 u126 126),(R Z7747 u64 64),Z708⟩,⟨Z1339,(R Z5134 u102 102),Z1339,Z1339⟩,⟨Z2276,Z5986,Z2276,Z2276⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3103,Z6940,(R u1 Z13 1)⟩,⟨Z736,Z4220,(R Z7842 u64 64),Z736⟩,⟨(R u91 Z1392 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6061,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩⟩,⟨⟨Z175,Z3424,Z7128,Z175⟩,⟨(R Z943 u27 27),(R Z4470 u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5518 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z6314,Z2690,Z2690⟩⟩,⟨⟨Z384,Z3651,(R Z7369 u64 64),Z384⟩,⟨Z1115,Z4690,Z1115,Z1115⟩,⟨Z1871,(R (R Z5643 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R Z6530 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3858,Z7572,(R u68 Z589 68)⟩,⟨(R Z1232 u96 96),Z5008,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5776 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2936 121),Z6764,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u47 Z3230 47),Z6977,(R u65 Z30 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4291,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1447,(R Z5287 u109 109),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3491,Z7190,(R u65 Z219 65)⟩,⟨(R u4 Z984 4),Z4520,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z5564 u109 109) u126 126),Z1735,Z1735⟩,⟨Z2710,Z6364,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z431 65),Z3719,Z7417,(R u65 Z431 65)⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨(R Z1950 u46 46),(R (R Z5683 u102 102) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6566 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3882,Z7646,(R u78 Z631 78)⟩,⟨(R u121 Z1280 121),(R Z5032 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z5805 u126 126),Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z6828 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,Z7010,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z840 65),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1496,(R (R Z5348 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2606,Z6193,Z2606,Z2606⟩⟩,⟨⟨Z315,Z3548,(R Z7237 u64 64),Z315⟩,⟨(R u53 Z1027 53),(R Z4570 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1797,(R (R Z5602 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u53 Z2736 53),Z6422,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z515,Z3763,Z7444,Z515⟩,⟨Z1165,Z4951,Z1165,Z1165⟩,⟨(R Z2024 u111 111),(R Z5717 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2896,Z6646,Z2896,Z2896⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4090 u109 109),(R Z7677 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨Z2252,(R Z5871 u126 126),Z2252,Z2252⟩,⟨(R u121 Z3027 121),Z6888,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3376,Z7072,(R u4 Z158 4)⟩,⟨Z899,(R (R Z4448 u32 32) u96 96),Z899,Z899⟩,⟨Z1567,Z5403,Z1567,Z1567⟩,⟨Z2660,Z6260,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3599,Z7302,(R u4 Z345 4)⟩,⟨Z1079,Z4620,Z1079,Z1079⟩,⟨(R u4 Z1833 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6472,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),Z3801,Z7504,(R u4 Z551 4)⟩,⟨Z1198,(R (R Z4985 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u112 Z2061 112),Z5743,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2914 57),Z6720,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u47 Z712 47),Z4126,(R Z7762 u64 64),(R u47 Z712 47)⟩,⟨(R u91 Z1372 91),(R Z5168 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2292 u106 106),Z5998,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3078 u64 64),Z6917,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3116 53) 57),Z6953,(R u1 Z17 1)⟩,⟨Z743,Z4240,Z743,Z743⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5253 u102 102),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6074,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3430,(R Z7144 u64 64),(R u1 Z182 1)⟩,⟨(R u91 Z952 91),(R Z4480 u102 102),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1694 65),(R (R Z5530 u102 102) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,Z6326,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),Z3684,(R Z7387 u64 64),(R u1 Z395 1)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨(R u53 Z1888 53),(R (R Z5647 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2818 53),Z6538,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,Z3862,(R Z7587 u64 64),Z599⟩,⟨(R u57 Z1242 57),(R Z5012 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z5781 u106 106) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),Z6781,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3258 u111 111),Z6987,(R u65 Z34 65)⟩,⟨(R u78 Z785 78),Z4310,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1453,Z5303,Z1453,Z1453⟩,⟨Z2560,Z6138,Z2560,Z2560⟩⟩,⟨⟨(R Z250 u14 14),Z3498,Z7196,(R Z250 u14 14)⟩,⟨(R u4 Z990 4),Z4532,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,Z6377,Z2716,Z2716⟩⟩,⟨⟨Z456,Z3729,Z7425,Z456⟩,⟨Z1146,(R Z4913 u109 109),Z1146,Z1146⟩,⟨Z1984,(R Z5694 u102 102),Z1984,Z1984⟩,⟨Z2865,Z6578,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z679 78),Z3886,Z7654,(R u78 Z679 78)⟩,⟨Z1296,Z5042,Z1296,Z1296⟩,⟨Z2225,(R Z5816 u126 126),Z2225,Z2225⟩,⟨(R u57 Z2956 57),Z6839,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,(R Z7026 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z864,(R (R (R Z4429 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨Z1500,(R (R Z5353 u102 102) u106 106),Z1500,Z1500⟩,⟨Z2610,Z6210,Z2610,Z2610⟩⟩,⟨⟨Z322,Z3570,(R Z7264 u64 64),Z322⟩,⟨(R u53 Z1041 53),(R Z4588 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1808,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z6442,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3780,Z7461,(R u91 Z522 91)⟩,⟨Z1175,(R Z4969 u106 106),Z1175,Z1175⟩,⟨(R Z2028 u111 111),Z5722,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2900,Z6666,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z695 78),Z4102,(R Z7696 u64 64),(R u78 Z695 78)⟩,⟨Z1329,(R (R Z5118 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2264 u48 48),Z5954,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3037 121),Z6899,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3384,(R Z7081 u64 64),(R u68 Z163 68)⟩,⟨Z908,(R (R Z4454 u32 32) u96 96),Z908,Z908⟩,⟨(R u91 Z1590 91),Z5408,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2666,Z6274,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3629,Z7335,(R u4 Z352 4)⟩,⟨Z1088,(R Z4631 u109 109),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z6486,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3823,Z7514,(R u4 Z560 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4989 u32 32) u96 96) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2066,(R Z5752 u126 126),Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R Z6730 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z716,(R Z4142 u102 102),Z7797,Z716⟩,⟨(R u91 Z1376 91),(R Z5200 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2412 47),Z6010,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3090,Z6922,Z3090,Z3090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3096,(R Z6931 u64 64),(R u1 Z6 1)⟩,⟨(R u47 Z721 47),(R Z4182 u126 126),Z7810,(R u47 Z721 47)⟩,⟨(R u91 Z1385 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2417 47),Z6034,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3412,Z7112,(R u68 Z168 68)⟩,⟨Z916,(R (R (R Z4462 u32 32) u96 96) u126 126),Z916,Z916⟩,⟨Z1595,(R (R Z5510 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2675,Z6298,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z367 68),Z3639,Z7343,(R u68 Z367 68)⟩,⟨Z1101,(R (R Z4642 u109 109) u126 126),Z1101,Z1101⟩,⟨(R u68 Z1857 68),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6493,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3830,(R Z7530 u64 64),(R u68 Z574 68)⟩,⟨Z1215,(R Z4999 u102 102),Z1215,Z1215⟩,⟨(R u57 Z2086 57),(R Z5758 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z6738,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3179 u46 46) u64 64),Z6964,(R u65 Z23 65)⟩,⟨(R Z754 u111 111),(R (R Z4263 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u91 Z1422 91),Z5264,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2500 112),(R Z6098 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3469,Z7178,(R u65 Z206 65)⟩,⟨Z966,(R Z4491 u102 102),Z966,Z966⟩,⟨Z1712,(R Z5542 u106 106),Z1712,Z1712⟩,⟨Z2701,(R Z6346 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z418 65),Z3694,Z7401,(R u65 Z418 65)⟩,⟨Z1126,Z4720,Z1126,Z1126⟩,⟨Z1931,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1931,Z1931⟩,⟨(R u117 Z2833 117),Z6546,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3875,Z7633,(R Z621 u14 14)⟩,⟨(R u121 Z1268 121),Z5023,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2195 47),(R Z5791 u109 109),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3295,Z6999,(R u68 (R u65 Z62 65) 68)⟩,⟨Z811,(R (R Z4372 u32 32) u96 96),Z811,Z811⟩,⟨Z1470,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1470,Z1470⟩,⟨Z2582,Z6162,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z268 78),Z3530,Z7217,(R u78 Z268 78)⟩,⟨(R u68 Z1008 68),(R Z4546 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z6400 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3738,(R Z7433 u64 64),(R u78 Z467 78)⟩,⟨Z1157,(R Z4929 u109 109),Z1157,Z1157⟩,⟨Z2004,(R Z5701 u102 102),Z2004,Z2004⟩,⟨(R Z2884 u64 64),Z6606,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4072 u32 32) u96 96),Z7665,(R u78 Z684 78)⟩,⟨Z1308,(R (R Z5060 u32 32) u96 96),Z1308,Z1308⟩,⟨(R Z2238 u111 111),(R (R Z5837 u109 109) u126 126),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3000 57),(R Z6868 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3353,Z7043,(R u4 Z150 4)⟩,⟨Z882,(R (R Z4436 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5379 u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2634,Z6236,Z2634,Z2634⟩⟩,⟨⟨Z332,Z3586,(R Z7282 u64 64),Z332⟩,⟨(R u117 Z1059 117),Z4602,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z6454,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3789,Z7474,(R u91 Z531 91)⟩,⟨Z1180,Z4976,Z1180,Z1180⟩,⟨Z2040,(R Z5728 u109 109),Z2040,Z2040⟩,⟨Z2905,(R Z6688 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z705,Z4110,(R Z7740 u64 64),Z705⟩,⟨Z1336,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1336,Z1336⟩,⟨(R u112 Z2273 112),Z5974,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,Z6906,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3100,Z6936,(R u1 Z10 1)⟩,⟨(R u47 Z725 47),Z4212,(R Z7832 u64 64),(R u47 Z725 47)⟩,⟨(R u91 Z1389 91),(R (R Z5241 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2421 47),Z6050,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3418,Z7123,(R u68 Z172 68)⟩,⟨Z940,(R (R Z4466 u32 32) u96 96),Z940,Z940⟩,⟨Z1599,(R (R Z5515 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2680,Z6309,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z377 68),Z3645,Z7362,(R u68 Z377 68)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z6510,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3839,(R Z7545 u64 64),(R u68 Z583 68)⟩,⟨(R Z1229 u96 96),(R Z5004 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2102 57),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z6749,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3183 u46 46),Z6974,(R u65 Z27 65)⟩,⟨Z758,Z4272,Z758,Z758⟩,⟨(R u91 Z1430 91),(R Z5276 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3475,Z7186,(R u65 Z213 65)⟩,⟨(R u4 Z978 4),(R Z4515 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R Z5557 u126 126),Z1726,Z1726⟩,⟨Z2706,Z6358,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),Z3712,Z7412,(R u65 Z427 65)⟩,⟨Z1130,(R Z4730 u126 126),Z1130,Z1130⟩,⟨(R Z1945 u46 46),(R Z5674 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),Z6562,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3879,Z7643,(R u78 Z626 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5027 u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2206 47),(R Z5795 u109 109),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 Z2949 57),Z6822,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3312 u96 96) u126 126),Z7004,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z823 1),Z4418,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1476,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1476,Z1476⟩,⟨Z2600,Z6174,Z2600,Z2600⟩⟩,⟨⟨Z302,Z3540,Z7231,Z302⟩,⟨(R u68 Z1015 68),Z4552,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z6412,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3753,Z7439,(R Z490 u106 106)⟩,⟨Z1162,Z4941,Z1162,Z1162⟩,⟨Z2013,(R Z5708 u106 106),Z2013,Z2013⟩,⟨Z2892,(R Z6628 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4082 u106 106),(R Z7672 u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1314,(R (R Z5102 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2242,Z5859,Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6884,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3372,Z7069,(R u4 Z155 4)⟩,⟨Z892,(R (R (R Z4440 u32 32) u96 96) u109 109),Z892,Z892⟩,⟨(R u78 Z1543 78),(R Z5388 u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2647,Z6253,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z339 4),Z3593,Z7297,(R u4 Z339 4)⟩,⟨(R u117 Z1067 117),(R Z4616 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z6469,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z541,Z3797,(R Z7488 u64 64),Z541⟩,⟨Z1189,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1189,Z1189⟩,⟨Z2053,Z5738,Z2053,Z2053⟩,⟨Z2909,Z6715,Z2909,Z2909⟩⟩,⟨⟨(R u47 Z709 47),Z4118,(R Z7753 u64 64),(R u47 Z709 47)⟩,⟨Z1340,(R Z5156 u106 106),Z1340,Z1340⟩,⟨Z2278,Z5989,Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z6911,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3104,Z6941,(R u1 Z14 1)⟩,⟨Z737,(R Z4221 u109 109),Z737,Z737⟩,⟨(R u91 Z1393 91),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6062,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3425,Z7131,(R u1 Z176 1)⟩,⟨(R u91 Z945 91),(R Z4472 u102 102),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1680,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1680,Z1680⟩,⟨Z2691,Z6316,Z2691,Z2691⟩⟩,⟨⟨Z387,Z3671,Z7370,Z387⟩,⟨Z1116,Z4692,Z1116,Z1116⟩,⟨(R u53 Z1874 53),(R (R Z5644 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z6532 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3859,Z7576,(R u68 Z590 68)⟩,⟨(R Z1233 u96 96),Z5009,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,(R Z5778 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6767,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u47 Z3231 47),(R Z6981 u64 64),(R u65 Z31 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4296,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1448,(R Z5288 u109 109),Z1448,Z1448⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6129,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3493,Z7191,Z225⟩,⟨(R u4 Z986 4),(R Z4522 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨Z2713,Z6370,Z2713,Z2713⟩⟩,⟨⟨Z436,Z3725,Z7421,Z436⟩,⟨Z1135,(R (R Z4908 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1977,(R (R Z5684 u102 102) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z6568 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3883,Z7647,(R u78 Z633 78)⟩,⟨Z1288,(R Z5033 u109 109),Z1288,Z1288⟩,⟨Z2219,Z5806,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6829,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,(R Z7015 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z843 65),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1497,(R (R Z5349 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2607,Z6194,Z2607,Z2607⟩⟩,⟨⟨Z316,Z3550,Z7238,Z316⟩,⟨(R u53 Z1030 53),(R Z4578 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1802,(R (R Z5603 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2737 117),Z6425,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3775,(R Z7452 u64 64),(R Z517 u27 27)⟩,⟨Z1167,(R (R Z4966 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2025 u111 111),Z5719,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2897,(R Z6650 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z692 78),(R Z4092 u109 109),(R Z7681 u64 64),(R u78 Z692 78)⟩,⟨Z1325,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1325,Z1325⟩,⟨Z2256,(R Z5872 u126 126),Z2256,Z2256⟩,⟨(R u121 Z3028 121),Z6891,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3378,Z7073,(R u68 Z160 68)⟩,⟨Z901,(R (R Z4450 u32 32) u96 96),Z901,Z901⟩,⟨Z1568,Z5404,Z1568,Z1568⟩,⟨Z2661,Z6262,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3613,(R Z7306 u64 64),(R u4 Z346 4)⟩,⟨Z1082,(R Z4626 u109 109),Z1082,Z1082⟩,⟨(R u4 Z1834 4),(R (R Z5621 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6473,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3803,Z7506,(R u4 Z554 4)⟩,⟨(R Z1203 u32 32),(R (R Z4986 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2062,(R Z5745 u126 126),Z2062,Z2062⟩,⟨(R u57 Z2916 57),Z6721,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z713,Z4127,(R Z7768 u64 64),Z713⟩,⟨(R u91 Z1373 91),(R (R Z5170 u109 109) u126 126),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2306 47),Z6000,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3084,Z6918,Z3084,Z3084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3122 53) 57),(R Z6958 u64 64),(R u1 Z18 1)⟩,⟨Z745,Z4244,Z745,Z745⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5256 u102 102) u126 126),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6077,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3441,(R Z7162 u64 64),(R u1 Z186 1)⟩,⟨(R u91 Z954 91),(R (R Z4481 u102 102) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1698 65),Z5533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2697,Z6329,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z396 1),Z3689,(R Z7391 u64 64),(R u1 Z396 1)⟩,⟨Z1121,Z4707,Z1121,Z1121⟩,⟨(R u117 Z1909 117),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),Z6541,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z615,Z3866,Z7592,Z615⟩,⟨(R u57 Z1253 57),(R (R Z5013 u106 106) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2162 u46 46),(R Z5782 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2941 121),Z6782,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3259,Z6990,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z786 78),Z4311,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1459,Z5304,Z1459,Z1459⟩,⟨Z2573,Z6140,Z2573,Z2573⟩⟩,⟨⟨Z251,Z3500,Z7197,Z251⟩,⟨(R u68 Z999 68),Z4534,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5589 u32 32) u96 96) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2717,Z6378,Z2717,Z2717⟩⟩,⟨⟨(R Z461 u14 14),Z3732,Z7426,(R Z461 u14 14)⟩,⟨Z1151,Z4915,Z1151,Z1151⟩,⟨(R u47 Z1985 47),(R Z5695 u102 102),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2878,Z6582,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z680 78),Z4056,Z7655,(R u78 Z680 78)⟩,⟨Z1299,Z5044,Z1299,Z1299⟩,⟨Z2230,(R (R Z5826 u109 109) u126 126),Z2230,Z2230⟩,⟨(R u121 Z2974 121),Z6846,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3337,(R Z7030 u64 64),(R u4 Z144 4)⟩,⟨Z869,(R (R (R Z4430 u32 32) u96 96) u106 106),Z869,Z869⟩,⟨Z1505,(R Z5362 u102 102),Z1505,Z1505⟩,⟨Z2611,Z6214,Z2611,Z2611⟩⟩,⟨⟨Z327,Z3581,Z7265,Z327⟩,⟨(R u53 Z1043 53),(R Z4590 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1813,(R (R Z5607 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2741 117),(R Z6446 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z523,Z3782,Z7462,Z523⟩,⟨Z1176,Z4970,Z1176,Z1176⟩,⟨(R Z2029 u111 111),(R Z5723 u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2901,(R Z6670 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4104,(R Z7704 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1330,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1330,Z1330⟩,⟨(R Z2265 u48 48),Z5958,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6900 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3385,Z7089,(R u68 Z164 68)⟩,⟨Z911,(R (R Z4456 u32 32) u96 96),Z911,Z911⟩,⟨(R u91 Z1591 91),Z5409,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2667,Z6286,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3632,Z7336,(R u4 Z353 4)⟩,⟨Z1090,(R Z4634 u109 109),Z1090,Z1090⟩,⟨(R u68 Z1848 68),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6489 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3826,Z7516,(R u4 Z561 4)⟩,⟨(R Z1208 u32 32),(R (R Z4990 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2073 112),(R (R Z5753 u106 106) u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2922 57),Z6733,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z717,Z4146,Z7801,Z717⟩,⟨(R u91 Z1377 91),Z5202,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2413 47),Z6022,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3092,Z6923,Z3092,Z3092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3097,Z6933,(R u1 Z7 1)⟩,⟨Z722,(R (R Z4202 u32 32) u96 96),(R Z7811 u64 64),Z722⟩,⟨(R u91 Z1386 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2418 47),Z6038,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3413,Z7113,(R u68 Z169 68)⟩,⟨Z917,(R (R (R Z4463 u32 32) u96 96) u126 126),Z917,Z917⟩,⟨(R u91 Z1596 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2677,Z6301,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z371 68),Z3641,(R Z7352 u64 64),(R u68 Z371 68)⟩,⟨Z1103,(R (R Z4644 u109 109) u126 126),Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6494,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3833,Z7533,(R u68 Z577 68)⟩,⟨Z1218,(R Z5001 u102 102),Z1218,Z1218⟩,⟨(R u57 Z2089 57),(R (R Z5759 u106 106) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z6740,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),Z6965,(R u65 Z24 65)⟩,⟨(R Z755 u111 111),(R (R Z4264 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1423 91),Z5265,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6100 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3470,Z7179,(R u65 Z207 65)⟩,⟨Z970,(R Z4510 u102 102),Z970,Z970⟩,⟨Z1717,(R Z5550 u106 106),Z1717,Z1717⟩,⟨Z2703,(R Z6348 u64 64),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z421 65),Z3696,Z7403,(R u65 Z421 65)⟩,⟨Z1127,Z4726,Z1127,Z1127⟩,⟨Z1936,(R (R Z5655 u102 102) u109 109),Z1936,Z1936⟩,⟨(R u117 Z2834 117),Z6549,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3876,Z7637,(R Z622 u14 14)⟩,⟨(R u121 Z1270 121),Z5024,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2196 47),(R Z5792 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u112 Z3296 112),(R Z7000 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),(R Z4374 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1472,(R (R Z5341 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2585,(R Z6166 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R Z277 u102 102),Z3531,Z7220,(R Z277 u102 102)⟩,⟨(R u68 Z1010 68),(R Z4548 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6402,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,Z3739,Z7434,Z469⟩,⟨Z1158,Z4931,Z1158,Z1158⟩,⟨Z2007,(R Z5702 u102 102),Z2007,Z2007⟩,⟨(R Z2885 u64 64),Z6610,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4076 u102 102),(R Z7666 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1310,Z5068,Z1310,Z1310⟩,⟨Z2239,Z5854,Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R Z6873 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3355,Z7048,(R u4 Z152 4)⟩,⟨Z885,(R (R (R Z4437 u32 32) u96 96) u109 109),Z885,Z885⟩,⟨Z1531,(R (R Z5380 u106 106) u126 126),Z1531,Z1531⟩,⟨Z2635,Z6238,Z2635,Z2635⟩⟩,⟨⟨Z333,Z3587,(R Z7292 u64 64),Z333⟩,⟨(R u117 Z1062 117),Z4606,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6455,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z532,Z3793,Z7477,Z532⟩,⟨Z1181,(R Z4977 u126 126),Z1181,Z1181⟩,⟨Z2042,(R Z5729 u109 109),Z2042,Z2042⟩,⟨Z2906,(R Z6710 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z706,Z4111,Z7742,Z706⟩,⟨Z1337,(R (R Z5126 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u112 Z2274 112),Z5978,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3060,Z6907,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3101,Z6937,(R u1 Z11 1)⟩,⟨Z732,Z4217,Z7835,Z732⟩,⟨(R u91 Z1390 91),(R (R Z5242 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u47 Z2423 47) u48 48),Z6054,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3420,Z7126,(R u68 Z173 68)⟩,⟨(R Z941 u27 27),(R (R Z4467 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1603 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,Z6310,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z378 68),Z3647,Z7364,(R u68 Z378 68)⟩,⟨Z1113,Z4676,Z1113,Z1113⟩,⟨(R u68 Z1864 68),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z6514,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),Z3840,Z7567,(R u68 Z586 68)⟩,⟨(R Z1230 u96 96),Z5006,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5774 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z6752,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3184 u46 46) u64 64),Z6975,(R u65 Z28 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4275 u106 106),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1436,(R Z5283 u126 126),Z1436,Z1436⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6118,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3488,(R Z7187 u64 64),(R u65 Z214 65)⟩,⟨(R u4 Z980 4),(R Z4516 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R Z5562 u109 109),Z1729,Z1729⟩,⟨Z2707,Z6361,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z428 65),Z3713,Z7415,(R u65 Z428 65)⟩,⟨Z1131,(R Z4731 u126 126),Z1131,Z1131⟩,⟨(R Z1948 u46 46),(R Z5675 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2844 117),Z6564,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3880,Z7644,(R u78 Z627 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5028,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 Z2207 47),Z5802,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2950 57),Z6823,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,(R Z7008 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u1 Z825 1),Z4420,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1487,(R (R Z5346 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2601,Z6182,Z2601,Z2601⟩⟩,⟨⟨Z303,Z3546,Z7232,Z303⟩,⟨(R u68 Z1016 68),(R Z4556 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1791,(R (R Z5599 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u53 Z2732 53),Z6414,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,Z3756,Z7442,Z493⟩,⟨Z1163,Z4946,Z1163,Z1163⟩,⟨Z2016,(R Z5714 u106 106),Z2016,Z2016⟩,⟨Z2894,Z6630,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z689 78),(R Z4084 u106 106),Z7673,(R u78 Z689 78)⟩,⟨Z1316,Z5104,Z1316,Z1316⟩,⟨Z2245,(R Z5862 u126 126),Z2245,Z2245⟩,⟨(R u57 Z3013 57),Z6885,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3373,Z7070,(R u4 Z156 4)⟩,⟨Z895,(R (R Z4446 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1548 u96 96) u126 126),Z5389,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2648,Z6254,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3594,Z7298,(R u4 Z340 4)⟩,⟨(R u117 Z1069 117),Z4618,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1828 4),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,Z3799,Z7495,Z546⟩,⟨Z1192,(R (R Z4982 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z2055 u48 48),Z5740,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2910,Z6716,Z2910,Z2910⟩⟩,⟨⟨Z710,Z4119,Z7757,Z710⟩,⟨(R u91 Z1368 91),(R Z5157 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2285 112),Z5990,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3074 u64 64),Z6915,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3105,Z6944,(R u1 Z15 1)⟩,⟨Z739,(R Z4223 u109 109),Z739,Z739⟩,⟨Z1394,(R (R Z5246 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6066,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3427,Z7132,(R u1 Z180 1)⟩,⟨(R u91 Z948 91),(R (R Z4474 u102 102) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1689 65),(R (R Z5520 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2692,Z6318,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z389 1),Z3675,(R Z7376 u64 64),(R u1 Z389 1)⟩,⟨Z1117,(R Z4704 u126 126),Z1117,Z1117⟩,⟨(R u53 Z1879 53),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),Z6533,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3860,(R Z7577 u64 64),(R u68 Z592 68)⟩,⟨(R Z1234 u96 96),(R Z5010 u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2157 u46 46),(R Z5779 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z6770,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3233 u64 64),Z6982,(R u65 Z32 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z4303,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1450,(R (R Z5290 u109 109) u126 126),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6130,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3495,Z7192,Z228⟩,⟨(R u4 Z987 4),(R Z4524 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1738,Z5585,Z1738,Z1738⟩,⟨Z2714,Z6372,Z2714,Z2714⟩⟩,⟨⟨Z440,Z3726,(R Z7422 u64 64),Z440⟩,⟨Z1137,(R Z4909 u102 102),Z1137,Z1137⟩,⟨Z1978,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1978,Z1978⟩,⟨(R u117 Z2848 117),Z6570,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z639,Z3884,Z7650,Z639⟩,⟨Z1291,(R (R Z5034 u109 109) u126 126),Z1291,Z1291⟩,⟨Z2223,Z5813,Z2223,Z2223⟩,⟨(R u57 Z2954 57),Z6833,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3325,Z7020,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z845 65),(R (R Z4426 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1498,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1498,Z1498⟩,⟨Z2608,Z6202,Z2608,Z2608⟩⟩,⟨⟨Z317,Z3555,Z7248,Z317⟩,⟨(R u53 Z1032 53),(R Z4579 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1803,(R (R Z5604 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3776,Z7456,(R Z518 u27 27)⟩,⟨Z1172,(R Z4967 u102 102),Z1172,Z1172⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨Z2898,(R Z6652 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4098,(R Z7687 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1327,(R (R Z5116 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2258,Z5914,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6892,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3380,Z7076,(R u68 Z161 68)⟩,⟨Z903,(R (R Z4451 u32 32) u96 96),Z903,Z903⟩,⟨Z1569,Z5405,Z1569,Z1569⟩,⟨Z2663,Z6266,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3620,(R Z7331 u64 64),(R u4 Z347 4)⟩,⟨Z1084,(R Z4628 u109 109),Z1084,Z1084⟩,⟨(R u4 Z1836 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3806,Z7510,(R u4 Z555 4)⟩,⟨Z1205,(R (R Z4987 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u112 Z2064 112),Z5746,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2918 57),Z6724,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4138 u32 32) u96 96),(R Z7781 u64 64),(R u47 Z714 47)⟩,⟨(R u91 Z1374 91),(R (R Z5195 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u47 Z2310 47),Z6002,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3086,Z6919,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3123 53) 57),Z6959,(R u65 Z20 65)⟩,⟨Z748,Z4250,Z748,Z748⟩,⟨(R Z1418 u27 27),Z5259,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2497 112),Z6078,(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3443,(R Z7172 u64 64),(R u1 Z192 1)⟩,⟨Z956,(R (R Z4482 u102 102) u109 109),Z956,Z956⟩,⟨(R u65 Z1700 65),Z5538,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,Z6330,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z398 1),Z3690,(R Z7397 u64 64),(R u1 Z398 1)⟩,⟨Z1123,(R Z4714 u126 126),Z1123,Z1123⟩,⟨(R u117 Z1913 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z6542,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z618,Z3868,Z7595,Z618⟩,⟨(R u57 Z1254 57),(R (R Z5019 u106 106) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5783 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z6787,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3260 u111 111),(R Z6991 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4312,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1461,(R Z5305 u126 126),Z1461,Z1461⟩,⟨Z2576,Z6145,Z2576,Z2576⟩⟩,⟨⟨(R Z254 u14 14),Z3501,Z7200,(R Z254 u14 14)⟩,⟨(R u68 Z1002 68),Z4538,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2718,Z6382,Z2718,Z2718⟩⟩,⟨⟨(R Z462 u14 14),Z3733,Z7427,(R Z462 u14 14)⟩,⟨Z1153,(R Z4919 u126 126),Z1153,Z1153⟩,⟨(R u47 Z1986 47),(R Z5698 u102 102),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2880 u64 64),Z6594,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4069 u32 32) u96 96),(R Z7659 u64 64),(R u78 Z681 78)⟩,⟨Z1300,Z5046,Z1300,Z1300⟩,⟨Z2235,(R Z5829 u109 109),Z2235,Z2235⟩,⟨(R u121 Z2976 121),(R Z6847 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3341,(R Z7036 u64 64),(R u4 Z145 4)⟩,⟨Z873,(R (R (R Z4431 u32 32) u96 96) u106 106),Z873,Z873⟩,⟨Z1507,Z5368,Z1507,Z1507⟩,⟨Z2613,Z6226,Z2613,Z2613⟩⟩,⟨⟨Z328,Z3582,(R Z7271 u64 64),Z328⟩,⟨(R u117 Z1053 117),(R Z4592 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1814,Z1814⟩,⟨(R u117 Z2742 117),(R Z6448 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3784,(R Z7467 u64 64),(R u91 Z525 91)⟩,⟨Z1177,(R Z4971 u109 109),Z1177,Z1177⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨Z2902,(R Z6672 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4106,Z7733,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1333,(R (R Z5121 u32 32) u96 96),Z1333,Z1333⟩,⟨Z2266,Z5962,Z2266,Z2266⟩,⟨(R u121 Z3039 121),Z6901,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3386,Z7097,(R u68 Z165 68)⟩,⟨Z913,(R (R Z4458 u32 32) u96 96),Z913,Z913⟩,⟨(R u91 Z1592 91),Z5412,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2668,(R Z6289 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3633,Z7337,(R u68 Z361 68)⟩,⟨Z1093,(R Z4636 u109 109),Z1093,Z1093⟩,⟨(R u68 Z1851 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3827,Z7523,(R u4 Z563 4)⟩,⟨Z1209,(R Z4991 u102 102),Z1209,Z1209⟩,⟨(R u112 Z2076 112),(R Z5755 u106 106),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2926 57),Z6734,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4150 u106 106),(R Z7802 u64 64),(R u47 Z718 47)⟩,⟨(R u91 Z1379 91),(R (R Z5222 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2414 47),(R Z6026 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3093,Z6926,Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3098,Z6934,(R u1 Z8 1)⟩,⟨(R u47 Z723 47),(R (R Z4203 u32 32) u96 96),Z7821,(R u47 Z723 47)⟩,⟨(R u91 Z1387 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2419 47),Z6042,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3415,(R Z7117 u64 64),(R u68 Z170 68)⟩,⟨Z924,(R (R (R Z4464 u32 32) u96 96) u126 126),Z924,Z924⟩,⟨(R u91 Z1597 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z372 68),Z3642,Z7353,(R u68 Z372 68)⟩,⟨Z1104,(R Z4646 u109 109),Z1104,Z1104⟩,⟨(R u68 Z1860 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),Z6502,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3835,(R Z7538 u64 64),(R u68 Z580 68)⟩,⟨Z1221,(R Z5002 u106 106),Z1221,Z1221⟩,⟨(R u57 Z2095 57),(R Z5760 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6742,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3181 u46 46) u64 64),(R Z6970 u64 64),(R u65 Z25 65)⟩,⟨(R Z756 u111 111),(R Z4266 u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u91 Z1424 91),(R Z5266 u126 126),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2507,Z6106,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3471,Z7180,(R u65 Z208 65)⟩,⟨(R u4 Z973 4),(R Z4512 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1723,(R Z5551 u109 109),Z1723,Z1723⟩,⟨Z2704,Z6350,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z422 65),Z3707,Z7405,(R u65 Z422 65)⟩,⟨Z1128,Z4727,Z1128,Z1128⟩,⟨Z1937,(R Z5657 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2835 117),Z6550,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3877,Z7641,(R Z623 u14 14)⟩,⟨(R u121 Z1271 121),Z5025,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5793 u109 109),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u112 Z3298 112),Z7001,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u1 Z817 1),(R Z4382 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1473,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1473,Z1473⟩,⟨Z2598,(R Z6168 u64 64),Z2598,Z2598⟩⟩,⟨⟨Z281,Z3534,Z7228,Z281⟩,⟨(R u68 Z1012 68),Z4550,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6406,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3741,Z7435,(R u78 Z472 78)⟩,⟨Z1160,Z4938,Z1160,Z1160⟩,⟨Z2009,(R Z5704 u102 102),Z2009,Z2009⟩,⟨Z2890,Z6622,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z686 78),Z4078,Z7667,(R u78 Z686 78)⟩,⟨Z1311,(R (R Z5075 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2240 u111 111),(R Z5855 u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R Z6877 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3357,(R Z7052 u64 64),(R u4 Z153 4)⟩,⟨Z887,(R (R (R Z4438 u32 32) u96 96) u109 109),Z887,Z887⟩,⟨(R u78 Z1532 78),(R Z5381 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2639,Z6242,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3589,Z7295,Z334⟩,⟨(R u117 Z1064 117),Z4610,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6456,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3794,(R Z7478 u64 64),(R u91 Z535 91)⟩,⟨Z1182,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1182,Z1182⟩,⟨Z2046,(R (R Z5730 u109 109) u126 126),Z2046,Z2046⟩,⟨Z2907,(R Z6712 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z707,Z4112,Z7746,Z707⟩,⟨Z1338,(R (R Z5130 u102 102) u109 109),Z1338,Z1338⟩,⟨(R u112 Z2275 112),Z5982,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3062,Z6908,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3102,Z6939,(R u1 Z12 1)⟩,⟨Z733,Z4219,(R Z7836 u64 64),Z733⟩,⟨(R u91 Z1391 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u47 Z2426 47) u48 48),Z6058,(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3422,(R Z7127 u64 64),(R u68 Z174 68)⟩,⟨(R Z942 u27 27),(R (R Z4468 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,(R (R Z5517 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2689,Z6312,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z379 68),Z3649,Z7365,(R u68 Z379 68)⟩,⟨Z1114,Z4683,Z1114,Z1114⟩,⟨Z1865,(R (R Z5642 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3854,Z7568,(R u68 Z587 68)⟩,⟨Z1231,Z5007,Z1231,Z1231⟩,⟨(R u121 Z2125 121),(R Z5775 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R Z6763 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3211,Z6976,(R u65 Z29 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4280,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1446 u96 96),(R Z5286 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6122,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3489,Z7189,(R u65 Z218 65)⟩,⟨(R u4 Z982 4),Z4518,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R Z5563 u109 109),Z1734,Z1734⟩,⟨Z2709,Z6362,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z430 65),Z3715,Z7416,(R u65 Z430 65)⟩,⟨Z1132,Z4905,Z1132,Z1132⟩,⟨(R Z1949 u46 46),(R (R Z5682 u102 102) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6565 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3881,Z7645,(R u78 Z628 78)⟩,⟨(R u121 Z1279 121),(R Z5030 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z5804,Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z6824,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z7009,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z828 1),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1495,(R (R Z5347 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2602,Z6186,Z2602,Z2602⟩⟩,⟨⟨Z306,Z3547,Z7233,Z306⟩,⟨Z1023,(R (R Z4558 u106 106) u109 109),Z1023,Z1023⟩,⟨Z1796,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2735 53),Z6418,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3757,(R Z7443 u64 64),(R Z514 u27 27)⟩,⟨Z1164,(R Z4950 u126 126),Z1164,Z1164⟩,⟨Z2022,(R (R Z5715 u106 106) u126 126),Z2022,Z2022⟩,⟨Z2895,Z6634,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z690 78),Z4088,Z7676,(R u78 Z690 78)⟩,⟨Z1317,Z5106,Z1317,Z1317⟩,⟨Z2246,(R Z5868 u126 126),Z2246,Z2246⟩,⟨(R u121 Z3026 121),Z6886,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3375,Z7071,(R u4 Z157 4)⟩,⟨Z897,(R (R Z4447 u32 32) u96 96),Z897,Z897⟩,⟨Z1553,(R (R Z5395 u109 109) u126 126),Z1553,Z1553⟩,⟨Z2649,Z6258,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3596,Z7301,(R u4 Z341 4)⟩,⟨Z1076,Z4619,Z1076,Z1076⟩,⟨(R u4 Z1831 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6471,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3800,Z7502,(R u4 Z548 4)⟩,⟨Z1195,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1195,Z1195⟩,⟨(R Z2056 u48 48),Z5742,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2911,Z6719,Z2911,Z2911⟩⟩,⟨⟨Z711,Z4120,(R Z7758 u64 64),Z711⟩,⟨(R u91 Z1370 91),(R Z5163 u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2287 112),Z5994,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3075 u64 64),(R Z6916 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3110 53) 57),(R Z6945 u64 64),(R u1 Z16 1)⟩,⟨Z742,Z4236,Z742,Z742⟩,⟨Z1409,(R Z5249 u102 102),Z1409,Z1409⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6070,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3428,(R Z7136 u64 64),(R u1 Z181 1)⟩,⟨Z950,(R Z4478 u102 102),Z950,Z950⟩,⟨(R u65 Z1692 65),(R Z5526 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z6322,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z3677,(R Z7382 u64 64),(R u1 Z392 1)⟩,⟨Z1118,Z4705,Z1118,Z1118⟩,⟨(R u53 Z1885 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),Z6537,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z595,Z3861,Z7586,Z595⟩,⟨Z1235,Z5011,Z1235,Z1235⟩,⟨(R Z2159 u46 46),(R Z5780 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z6779,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3246,Z6983,(R u65 Z33 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4309,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1452,Z5302,Z1452,Z1452⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3496,Z7193,(R Z249 u14 14)⟩,⟨(R u4 Z989 4),Z4530,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5587 u32 32) u96 96) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2715,Z6374,Z2715,Z2715⟩⟩,⟨⟨Z450,Z3727,Z7424,Z450⟩,⟨Z1143,(R Z4911 u106 106),Z1143,Z1143⟩,⟨(R u47 Z1982 47),(R Z5693 u102 102),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2859,Z6577,Z2859,Z2859⟩⟩,⟨⟨(R Z651 u109 109),Z3885,(R Z7651 u64 64),(R Z651 u109 109)⟩,⟨Z1294,(R Z5035 u109 109),Z1294,Z1294⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6838 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3327,(R Z7021 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z859,(R (R Z4428 u32 32) u96 96),Z859,Z859⟩,⟨Z1499,(R (R Z5351 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2609,Z6206,Z2609,Z2609⟩⟩,⟨⟨Z321,Z3566,(R Z7256 u64 64),Z321⟩,⟨(R u53 Z1038 53),(R Z4586 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,(R (R Z5605 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z6430,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z520,Z3778,(R Z7460 u64 64),Z520⟩,⟨Z1174,Z4968,Z1174,Z1174⟩,⟨(R Z2027 u111 111),Z5721,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2899,Z6654,Z2899,Z2899⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4100,Z7691,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1328,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1328,Z1328⟩,⟨(R Z2263 u48 48),Z5947,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u121 Z3036 121),Z6896,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3382,Z7077,(R u68 Z162 68)⟩,⟨Z905,(R (R Z4452 u32 32) u96 96),Z905,Z905⟩,⟨Z1573,Z5407,Z1573,Z1573⟩,⟨Z2665,Z6270,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3621,Z7333,(R u4 Z351 4)⟩,⟨Z1087,(R Z4630 u109 109),Z1087,Z1087⟩,⟨(R u4 Z1837 4),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6476,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3808,(R Z7511 u64 64),(R u4 Z557 4)⟩,⟨(R Z1206 u32 32),(R (R Z4988 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 Z2065 112),Z5751,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2920 57),Z6725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4140 u32 32) u96 96),(R Z7796 u64 64),(R u47 Z715 47)⟩,⟨(R u91 Z1375 91),Z5199,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2320 u46 46),Z6006,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3088,Z6921,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3142 117) 121),Z6960,(R u65 Z21 65)⟩,⟨Z752,(R (R Z4261 u32 32) u96 96),Z752,Z752⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5260 u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2498 112),Z6082,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3445,Z7173,(R u1 Z193 1)⟩,⟨(R u91 Z958 91),(R (R Z4483 u102 102) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1703 65),Z5539,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z6342,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z404 1),Z3691,Z7398,(R u1 Z404 1)⟩,⟨Z1124,Z4718,Z1124,Z1124⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5650 u32 32) u96 96) u126 126),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2821 53),Z6544,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,Z3873,(R Z7596 u64 64),Z619⟩,⟨(R Z1256 u27 27),(R Z5020 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2191,(R Z5785 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R Z6792 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3261 u111 111),Z6992,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z4370 u32 32) u96 96),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1464,(R (R Z5327 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2580,Z6146,Z2580,Z2580⟩⟩,⟨⟨(R u78 Z256 78),Z3505,(R Z7201 u64 64),(R u78 Z256 78)⟩,⟨(R u68 Z1004 68),Z4542,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6394,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,Z3735,Z7428,Z464⟩,⟨Z1155,(R (R Z4924 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u47 Z1995 47),(R Z5699 u102 102),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2881 u64 64),(R Z6600 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4070 u32 32) u96 96),Z7661,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1302,Z5048,Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R (R Z5835 u109 109) u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2981 121),Z6850,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3351,Z7038,(R u4 Z146 4)⟩,⟨Z877,(R (R (R Z4432 u32 32) u96 96) u106 106),Z877,Z877⟩,⟨Z1509,(R Z5371 u126 126),Z1509,Z1509⟩,⟨Z2621,(R Z6232 u64 64),Z2621,Z2621⟩⟩,⟨⟨Z329,Z3583,Z7276,Z329⟩,⟨(R u117 Z1056 117),Z4598,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1815,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z6450,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z526,Z3786,Z7468,Z526⟩,⟨Z1178,Z4973,Z1178,Z1178⟩,⟨Z2033,(R Z5726 u109 109),Z2033,Z2033⟩,⟨Z2903,Z6682,Z2903,Z2903⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4108,Z7735,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1334,(R (R Z5122 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2267 u48 48),Z5966,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6902,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3388,Z7107,(R u68 Z166 68)⟩,⟨Z914,(R (R Z4460 u32 32) u96 96),Z914,Z914⟩,⟨Z1593,(R Z5417 u126 126),Z1593,Z1593⟩,⟨Z2669,(R Z6290 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z365 68),Z3635,Z7338,(R u68 Z365 68)⟩,⟨Z1096,(R Z4638 u109 109),Z1096,Z1096⟩,⟨(R u68 Z1853 68),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z6491 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3828,Z7525,(R u4 Z564 4)⟩,⟨Z1211,(R Z4993 u102 102),Z1211,Z1211⟩,⟨(R Z2079 u102 102),(R Z5756 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2927 57),Z6736,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z719,Z4166,Z7803,Z719⟩,⟨(R u91 Z1381 91),Z5229,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2415 47),(R Z6028 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3094,Z6927,Z3094,Z3094⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39878 ok39878)
