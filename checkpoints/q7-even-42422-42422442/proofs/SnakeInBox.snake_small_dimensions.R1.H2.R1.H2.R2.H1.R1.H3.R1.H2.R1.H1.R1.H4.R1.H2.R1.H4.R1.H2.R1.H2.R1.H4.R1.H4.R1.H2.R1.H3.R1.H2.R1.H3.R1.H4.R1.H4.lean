import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s19086 : Store4 := (node (node (node (node (node (node (lf 9518817189505810874372) (lf 8855446040869469945872) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 26941055115281) (lf 7600923345159537033262) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 10737762342) (lf 53331750412305) (lf 53331750412305)) (lf 3350935)) (node (node (lf 97316511015053) (lf 8855274908481676066840) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 7527172404258653405242) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 101158828261414) (lf 8120901717) (lf 8120901717)) (lf 83572547584016)) (node (node (lf 12684894363) (lf 8264979101420431556638) (lf 12684894363) (lf 12684894363)) (node (lf 35738356244535) (lf 116011093688362) (lf 35738356244535) (lf 35738356244535)) (lf 131957033337000) (lf 112161863598126)) (node (node (lf 57727649128457) (lf 6862972516317008347180) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 666610813532012558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1999036) (lf 6862900443329807499280))) (node (node (node (lf 40134926082057) (lf 9150296712871999160344) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783057) (lf 1008906378532012084) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085573321) (lf 101165807632434) (lf 123709085573321) (lf 123709085573321)) (lf 3375437)) (node (node (lf 114910844690577) (lf 7822347312344609701912) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339638497305) (lf 9150593969139103825978) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 103358119952426) (lf 14564270233) (lf 14564270233)) (lf 95667712540696)) (node (node (lf 10551960982613777367054) (lf 9150503881753393463326) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 74769341120520) (lf 12819325111) (lf 12819325111)) (lf 131957436039342) (lf 102266795671606)) (node (node (lf 33538124898341) (lf 6863008545114027376684) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 846754799298101262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3514795) (lf 774698304234946576))) (node (node (node (lf 81000834017446539126980612) (lf 8855211858086892765208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497287824) (lf 954873077803057204) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8855446076609772716176) (lf 101158828195876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3375457)) (node (node (lf 100066162573463) (lf 7379472335485979164702) (lf 100066162573463) (lf 100066162573463)) (node (lf 864792845495894168) (lf 7600977402648716738632) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 1044931877552930864) (lf 778319) (lf 778319)) (lf 112160789856286)) (node (node (lf 123708011454623) (lf 8855220874082240544808) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 8560136001704948105224) (lf 106115691389105) (lf 106115691389105)) (lf 16175145137) (lf 116561118134336)) (node (node (lf 61026184060967) (lf 7822320301741961707564) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432133) (lf 846764700808478740) (lf 14027432133) (lf 14027432133)) (lf 3424537) (lf 837748699420852240))) (node (node (node (lf 927837191354318991) (lf 954846689523826712) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339638464533) (lf 7527136373262611120182) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 936849882931986468) (lf 974871) (lf 974871)) (lf 3408241)) (node (node (lf 119309428072601) (lf 864777994169122846) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752216218) (lf 116007872315404) (lf 12752216218) (lf 12752216218)) (node (lf 7047274535) (lf 7674701321951836094524) (lf 7047274535) (lf 7047274535)) (lf 11543150636)) (node (node (lf 1384489) (lf 7527136365566029725736) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 792710503452721164) (lf 117111747322053) (lf 117111747322053)) (lf 8121147497) (lf 6346364587667236257808)) (node (node (lf 131404458745999) (lf 9150666019036560490540) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 846758097833050132) (lf 131405532717199) (lf 131405532717199)) (lf 3227943) (lf 8264979093723850162192)))) (node (node (node (node (lf 4630585349) (lf 6346391613663047041048) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672337) (lf 8855337970971087274030) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 103364830920742) (lf 44535388905489) (lf 44535388905489)) (lf 3473729)) (node (node (lf 114908697059465) (lf 7600923333064909127704) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 8855337977568157040698) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 846777889042399270) (lf 6510288921) (lf 6510288921)) (lf 95667175669776)) (node (node (lf 12684894357) (lf 7527136360068471586846) (lf 12684894357) (lf 12684894357)) (node (lf 35738356211743) (lf 130856044576810) (lf 35738356211743) (lf 35738356211743)) (lf 1679533) (lf 131953073193006)) (node (node (lf 128105521160329) (lf 7822203208151649861676) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 828750301896310798) (lf 128106595147913) (lf 128106595147913)) (lf 1949886) (lf 7600770206279531741200))) (node (node (node (lf 110511187435657) (lf 7822176175558769311768) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 927843783054671924) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 1044936279357980728) (lf 123709085573265) (lf 123709085573265)) (lf 3408207)) (node (node (lf 46732801155093) (lf 9150539907251877609496) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023577) (lf 8265042170506912530496) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 134148203626538) (lf 680011) (lf 680011)) (lf 105563317338136)) (node (node (lf 105014166282383) (lf 8855392005370522796062) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292335) (lf 792708304429432840) (lf 12819292335) (lf 12819292335)) (lf 7584210993) (lf 123157516910646)) (node (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 13826097355) (lf 6789194530728616263694) (lf 13826097355) (lf 13826097355)) (lf 3293453) (lf 7600833256674315042832))) (node (node (node (lf 13758734477) (lf 7084333434206809341976) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286643) (lf 927853678659469364) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 96760379080740) (lf 64327135043605) (lf 64327135043605)) (lf 3490145)) (node (node (lf 10330428896601853558792) (lf 8264916051025648255006) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116998273120665752) (lf 8855392028460266979400) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15101264080) (lf 8560136023695180660784) (lf 15101264080) (lf 15101264080)) (lf 131951999451166)) (node (node (lf 12953329809) (lf 918826688061014056) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 87970325757964) (lf 106115288670369) (lf 106115288670369)) (lf 7852679219) (lf 116561923440716)) (node (node (lf 61026049810471) (lf 7822338316140471222316) (lf 61026049810471) (lf 61026049810471)) (node (lf 936861435992506508) (lf 828743699055018004) (lf 936861435992506508) (lf 936861435992506508)) (lf 3359007) (lf 927820693310439440))) (node (node (node (lf 44531361898509) (lf 6863008534118911098904) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299813) (lf 9150449851752004452406) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 936852081955274788) (lf 2023641) (lf 2023641)) (lf 3277173)) (node (node (lf 7969822186296669536392) (lf 954849988058710046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33539064504365) (lf 116008409251860) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642281) (lf 8560226102284798001212) (lf 66528037642281) (lf 66528037642281)) (lf 109962706092076)) (node (node (lf 57727112241189) (lf 9150449844055423057960) (lf 57727112241189) (lf 57727112241189)) (node (lf 14228750533) (lf 855760899175432204) (lf 14228750533) (lf 14228750533)) (lf 136905775554793) (lf 7084234350616960499728)) (node (node (lf 1071961176731410574) (lf 954858784151732270) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071971074416656526) (lf 7674674278363839266836) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3506479) (lf 7527136352371890192400)))) (node (node (node (node (lf 4630814725) (lf 6862900447727854010392) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 8855364992568851546158) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 10737827882) (lf 62128917192777) (lf 62128917192777)) (lf 3195205)) (node (node (lf 97316510998665) (lf 7600959361861928157208) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524279136309) (lf 9150503897146556252218) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272277) (lf 1044938474622779430) (lf 15101272277) (lf 15101272277)) (lf 105562780467216)) (node (node (lf 103364831690900) (lf 9150449838557864919070) (lf 103364831690900) (lf 103364831690900)) (node (lf 34638576082975) (lf 1044951123838697520) (lf 34638576082975) (lf 34638576082975)) (lf 13503521126143666995246) (lf 12885426228)) (node (node (lf 127555698237576) (lf 819749693805723692) (lf 127555698237576) (lf 127555698237576)) (node (lf 128107668971721) (lf 846754799298052110) (lf 128107668971721) (lf 128107668971721)) (lf 8121098305) (lf 6420223621556246741008))) (node (node (node (lf 109961364504713) (lf 6420241640352802766872) (lf 109961364504713) (lf 109961364504713)) (node (lf 106114751733905) (lf 1116994970222805044) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 1071960076145508412) (lf 123709085556881) (lf 123709085556881)) (lf 3375445)) (node (node (lf 14228324501) (lf 6862945487022662680606) (lf 14228324501) (lf 14228324501)) (node (lf 136902151184567) (lf 8855355995265201438784) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 936852081955274794) (lf 1728715) (lf 1728715)) (lf 136349643374616)) (node (node (lf 855771900802187414) (lf 783718697629237288) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1581121) (lf 792708304429465608) (lf 1581121) (lf 1581121)) (lf 7583965233) (lf 113262180548666)) (node (node (lf 103365905588364) (lf 7527109346167288709164) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344237589254090412032012) (lf 7674674275065304383502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3490065) (lf 6715398548333900709904))) (node (node (node (lf 43432789811215) (lf 8855220865286147522584) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834789) (lf 1117005965339246644) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 1044931877552914468) (lf 134704470204565) (lf 134704470204565)) (lf 3228009)) (node (node (lf 10330573028832560988168) (lf 7084333437505344225310) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064487979) (lf 8855365009061525962828) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 936849882931986482) (lf 843877) (lf 843877)) (lf 11274715176)) (node (node (lf 123708011454609) (lf 6863008542915004121128) (lf 123708011454609) (lf 123708011454609)) (node (lf 869298094524989600) (lf 846764700271607820) (lf 869298094524989600) (lf 869298094524989600)) (lf 16712114389) (lf 136353267253326)) (node (node (lf 34637770711055) (lf 8265069181109560524844) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 1098959680723779604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3490079) (lf 7084369458605781860368))) (node (node (node (lf 26939175837705) (lf 8855256894083166552088) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 96760244813862) (lf 1728663) (lf 1728663)) (lf 3449251)) (node (node (lf 2080595987) (lf 6863008537417445982238) (lf 2080595987) (lf 2080595987)) (node (lf 12953559227) (lf 116010288283684) (lf 12953559227) (lf 12953559227)) (lf 108807751488355205487591464) (lf 123156845821996)) (node (node (lf 57728185999399) (lf 9150503887250951602216) (lf 57728185999399) (lf 57728185999399)) (node (lf 13826064583) (lf 6936768482219049484300) (lf 13826064583) (lf 13826064583)) (lf 136905641107641) (lf 8264825971336519286800)) (node (node (lf 35737416622125) (lf 8264961095818015064110) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 10737729572) (lf 44535523156041) (lf 44535523156041)) (lf 3424567) (lf 9150449830861283524624)))) (node (node (node (node (lf 1122313) (lf 7600770210677578252312) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 9150593962542034059310) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 96767761072176) (lf 114912858317001) (lf 114912858317001)) (lf 3375433)) (node (node (lf 114910844559501) (lf 7600977376260437671960) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524279136297) (lf 9150512904345811009594) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 828759092217905194) (lf 15101272265) (lf 15101272265)) (lf 131951059927056)) (node (node (lf 1302559) (lf 8855337962174994251806) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 6936615357632695353352) (lf 12953575607) (lf 12953575607)) (lf 16175194319) (lf 14227767348)) (node (node (lf 1417261) (lf 927836086473228332) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 846754799298068494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3162371) (lf 8264898028930557345808))) (node (node (node (lf 1006739467) (lf 7527046284777389129752) (lf 1006739467) (lf 1006739467)) (node (lf 7084346957107568115856) (lf 1080969471201902644) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 132506252353681) (lf 103358119854116) (lf 132506252353681) (lf 132506252353681)) (lf 3539285)) (node (node (lf 3691241495) (lf 6420241643651337650206) (lf 3691241495) (lf 3691241495)) (node (lf 106115288604825) (lf 9150512907644345892928) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 828759092217921584) (lf 6510321749) (lf 6510321749)) (lf 10603626526)) (node (node (lf 12953329823) (lf 7379481348182792060968) (lf 12953329823) (lf 12953329823)) (node (lf 4362543153) (lf 1044909887320375304) (lf 4362543153) (lf 4362543153)) (lf 16175194289) (lf 136351925076026)) (node (node (lf 26941189349391) (lf 8855274919476792344620) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432139) (lf 8781496933888400261134) (lf 14027432139) (lf 14027432139)) (lf 3277077) (lf 8264925050528321617936))) (node (node (node (lf 113811198713999) (lf 864774695634239512) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987412517) (lf 1117024657037197364) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 114354578407460) (lf 729159) (lf 729159)) (lf 3244399)) (node (node (lf 101715094462601) (lf 8855220868584682405918) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665770) (lf 9150539936938691559502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564549) (lf 882809985133166642) (lf 7852564549) (lf 7852564549)) (lf 123156577386536)) (node (node (lf 10773348927599102173188) (lf 7822257249148155150376) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 46734412161093) (lf 828739301008506892) (lf 46734412161093) (lf 46734412161093)) (lf 2040055) (lf 131956428636256)) (node (node (lf 91277957943850287122137102) (lf 8855392013067104190508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 936830091722571796) (lf 114912858300559) (lf 114912858300559)) (lf 3309861) (lf 8855256889685120040976))) (node (node (node (lf 10035389090457605750792) (lf 7527109335172172431384) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638307680295) (lf 7527136375461634375738) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004269683425430) (lf 96760379080742) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3219847)) (node (node (lf 1532059) (lf 8264961087021922041886) (lf 1532059) (lf 1532059)) (node (lf 12953559213) (lf 116011093688358) (lf 12953559213) (lf 12953559213)) (lf 132506789159081) (lf 100067235512366)) (node (node (lf 57727649128485) (lf 9150593959243499175976) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 7010609501709550452748) (lf 57729259970569) (lf 57729259970569)) (lf 1121531563521802424) (lf 6346391609265000529936)) (node (node (lf 62125695688745) (lf 8264979110216524578862) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 101165807632420) (lf 53331750412361) (lf 53331750412361)) (lf 3391803) (lf 7600977371862391160848))))) (node (node (node (node (node (lf 872488965) (lf 9150593946049359642640) (lf 872488965) (lf 872488965)) (node (lf 62125695672361) (lf 8265006131814288850990) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 96767761055782) (lf 62127843434513) (lf 62127843434513)) (lf 3375425)) (node (node (lf 114908697059469) (lf 9150422813661565763608) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015777091735) (lf 7600959380553625829434) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 103358119952422) (lf 5973385241) (lf 5973385241)) (lf 86871082516496)) (node (node (lf 10403094669) (lf 8855274911780210950174) (lf 10403094669) (lf 10403094669)) (node (lf 35738356244527) (lf 116011630624810) (lf 35738356244527) (lf 35738356244527)) (lf 7449960491) (lf 113261375242286)) (node (node (lf 101716705222793) (lf 7379481350381815316524) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485861384) (lf 6936642382528994508814) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577847487) (lf 7084261372214724771856))) (node (node (node (lf 79791760605864921497911300) (lf 6420223625954293252120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132504104607919) (lf 1116992771199516724) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 103364830920754) (lf 132505178595529) (lf 132505178595529)) (lf 3391821)) (node (node (lf 7674566190327676371080) (lf 8855364980474223640600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279119913) (lf 7527172407557188288576) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711884953) (lf 104457765797930) (lf 16711884953) (lf 16711884953)) (lf 10200973336)) (node (node (lf 86441664369572064459407374) (lf 7822347315643144585246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325103) (lf 792708304429416456) (lf 12819325103) (lf 12819325103)) (lf 1974385) (lf 105565330604086)) (node (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 855761998687059982) (lf 1663051) (lf 1663051)) (lf 3211529) (lf 6715389541134645952528))) (node (node (node (lf 11611021453) (lf 9150359763266782461976) (lf 11611021453) (lf 11611021453)) (node (lf 8855301943827363070096) (lf 1008916274136809524) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 696403) (lf 103358119886884) (lf 696403) (lf 696403)) (lf 3408225)) (node (node (lf 1253401) (lf 7527046288075924013086) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780456) (lf 8855355999663247949896) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778271) (lf 6936804530807277813808) (lf 778271) (lf 778271)) (lf 113260301500446)) (node (node (lf 10805780625) (lf 9150368779262130241576) (lf 10805780625) (lf 10805780625)) (node (lf 106115691389089) (lf 720654015100207116) (lf 106115691389089) (lf 106115691389089)) (lf 16174948529) (lf 123158187999296)) (node (node (lf 34637904994319) (lf 8265042159511796252716) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 81366679322644) (lf 114912724033677) (lf 114912724033677)) (lf 3473689) (lf 864770297587728400))) (node (node (node (lf 113261375897743) (lf 1008889885857579032) (lf 113261375897743) (lf 113261375897743)) (node (lf 64325255864357) (lf 7600923349557583544374) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 1044936275599491108) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3457393)) (node (node (lf 6789122479188201341064) (lf 900806791724957726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 116008006533134) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 8560145037491505184828) (lf 7449927719) (lf 7449927719)) (lf 100067101294636)) (node (node (lf 26940786663461) (lf 7600923341861002149928) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924391109) (lf 76969169731596) (lf 116561924391109) (lf 116561924391109)) (lf 8121131113) (lf 6420151563962208682000)) (node (node (lf 104465417232526) (lf 837765192095268910) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405532684431) (lf 936830091722637332) (lf 131405532684431) (lf 131405532684431)) (lf 3326247) (lf 8855274904083629555728)))) (node (node (node (node (lf 2483134469) (lf 6420178589958019465240) (lf 2483134469) (lf 2483134469)) (node (lf 35737416572945) (lf 8265060175009817395246) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 127554087092262) (lf 62128917192781) (lf 62128917192781)) (lf 3506497)) (node (node (lf 97317584773263) (lf 7822284261949826400280) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737953558581) (lf 9150485882748046737466) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 1044936275599491110) (lf 8120901705) (lf 8120901705)) (lf 9664102416)) (node (node (lf 12684894349) (lf 7600923336363444011038) (lf 12684894349) (lf 12684894349)) (node (lf 35738356146207) (lf 134154579509290) (lf 35738356146207) (lf 35738356146207)) (lf 16107798700) (lf 136351119769646)) (node (node (lf 101166882300040) (lf 8264925065921484406828) (lf 101166882300040) (lf 101166882300040)) (node (lf 128107132035269) (lf 846764700405825550) (lf 128107132035269) (lf 128107132035269)) (lf 16510730430) (lf 8264852992934283558928))) (node (node (node (lf 110512261177481) (lf 8264898033328603856920) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030833321) (lf 954865381221548084) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 882808891795603516) (lf 132505178595473) (lf 132505178595473)) (lf 3440975)) (node (node (lf 10182981059645083369476) (lf 8855446045267516456984) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279021593) (lf 8855337980866691924032) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 846777889042399274) (lf 679963) (lf 679963)) (lf 113259898847256)) (node (node (lf 105014032031887) (lf 9150539910550412492830) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 74770146443272) (lf 12819292319) (lf 12819292319)) (lf 7584161873) (lf 131953610063926)) (node (node (lf 33538393350157) (lf 8855256905078282829868) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 6936768483318561112078) (lf 1679437) (lf 1679437)) (lf 3375377) (lf 8264916043329066860560))) (node (node (node (lf 112161729937549) (lf 7600842268271616311320) (lf 112161729937549) (lf 112161729937549)) (node (lf 31339638579237) (lf 1080976068271767604) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 828759092217905188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 8855211861385427648542) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 9150539933640156676168) (lf 1531963) (lf 1531963)) (node (lf 123709555343520) (lf 8781496952580097933360) (lf 123709555343520) (lf 123709555343520)) (lf 136350046027806)) (node (node (lf 15100813457) (lf 1008898681950601256) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305118384) (lf 87970325807116) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007157) (lf 131955086458956)) (node (node (lf 34637770743823) (lf 8265060173910305767468) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 846758097832935444) (lf 1695823) (lf 1695823)) (lf 3408159) (lf 1008885487811067920))) (node (node (node (lf 26939175854089) (lf 7084369463003828371480) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299797) (lf 8855337975369133785142) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 1044938474622779428) (lf 1777815) (lf 1777815)) (lf 3252619)) (node (node (lf 7969822190145161576584) (lf 1008893184392462366) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738221977645) (lf 14161281066) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500509225) (lf 8781587031169715273788) (lf 66527500509225) (lf 66527500509225)) (lf 112161729380396)) (node (node (lf 31339370061863) (lf 8265042157312772997160) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 936825693676060684) (lf 1630279) (lf 1630279)) (lf 136905775456441) (lf 7379382255796850196496)) (node (node (lf 130854635823246) (lf 1008901980485484590) (lf 130854635823246) (lf 130854635823246)) (node (lf 1071971074416623758) (lf 9002839851673342902292) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178801) (lf 7600923328666862616592)))) (node (node (node (node (lf 1006706695) (lf 7084261376612771282968) (lf 1006706695) (lf 1006706695)) (node (lf 91882494649641645491191848) (lf 8265096203806836424750) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750363153) (lf 103364830920746) (lf 53331750363153) (lf 53331750363153)) (lf 3227973)) (node (node (lf 114908697043081) (lf 7822320290746845429784) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558553) (lf 7822347331036307374138) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 1071960072789655590) (lf 14564368585) (lf 14564368585)) (lf 112159850332176)) (node (node (lf 103364831690892) (lf 7527172388865490616350) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638307647519) (lf 1098994319367241776) (lf 34638307647519) (lf 34638307647519)) (lf 110620845065368920025317422) (lf 13422362676)) (node (node (lf 1044936280432255112) (lf 837764092583641132) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 78068144455694) (lf 128107132035209) (lf 128107132035209)) (lf 8120967233) (lf 6862945479326081286160))) (node (node (node (lf 109962438246537) (lf 774702702281457688) (lf 109962438246537) (lf 109962438246537)) (node (lf 132504104607913) (lf 900825483422728244) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 96760244781092) (lf 132506252353737) (lf 132506252353737)) (lf 3391829)) (node (node (lf 1237015) (lf 7822176178857304195102) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 9150503900445091135552) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 1044938474622779434) (lf 1728667) (lf 1728667)) (lf 92369580261406)) (node (node (lf 855771350710796430) (lf 6715398561528040243240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592313) (lf 846751500763217928) (lf 4362592313) (lf 4362592313)) (lf 13577312605488242360368) (lf 116560715481146)) (node (node (lf 1433647) (lf 7600896322462261133356) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 7010609502809062080526) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3522833) (lf 6862972500923845558288))) (node (node (node (lf 43433863553039) (lf 9150368770466037219352) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834773) (lf 1080980466318344244) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098997070630109380) (lf 101158828261412) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309929)) (node (node (lf 10330573028832560971784) (lf 7527055295275178770462) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064422427) (lf 8855446073854818779212) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 1098979471933243442) (lf 876647) (lf 876647)) (lf 100066832859176)) (node (node (lf 8265006124671624741008) (lf 8264961092519480180776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 565315) (lf 76968632811532) (lf 565315) (lf 565315)) (lf 16645005524) (lf 123159530176596)) (node (node (lf 61027123585063) (lf 8855364991469339918380) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 81367216209940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3522847) (lf 7527091316375616405520))) (node (node (node (lf 44531361882121) (lf 9150404799263056248856) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930803) (lf 8855364996966898057270) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 3355787302) (lf 2023623) (lf 2023623)) (lf 3473785)) (node (node (lf 2080595979) (lf 7379517371482252951582) (lf 2080595979) (lf 2080595979)) (node (lf 12685107373) (lf 116011093688356) (lf 12685107373) (lf 12685107373)) (lf 108807751488355205353373736) (lf 131952938975276)) (node (node (lf 57727112241161) (lf 8265069178910537269288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 846753699786539020) (lf 1646665) (lf 1646665)) (lf 136904835801273) (lf 8855121781696298680336)) (node (node (lf 26941189365777) (lf 8855256906177794457646) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 10737762340) (lf 53331750412365) (lf 53331750412365)) (lf 3473719) (lf 7527172381168909221904)))) (node (node (node (node (lf 22541666230281) (lf 7822131139562495524888) (lf 22541666230281) (lf 22541666230281)) (node (lf 106114751783081) (lf 9150666020136072118318) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085573325) (lf 828759099197292592) (lf 123709085573325) (lf 123709085573325)) (lf 3408201)) (node (node (lf 97317584773257) (lf 8265060162915189489688) (lf 97317584773257) (lf 97317584773257)) (node (lf 66524279136281) (lf 8855392020763685584954) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 846773490995822634) (lf 16711950553) (lf 16711950553)) (lf 136349106503696)) (node (node (lf 10551960965571011592206) (lf 9150485867354883948574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691307167) (lf 792721504474628104) (lf 106115691307167) (lf 106115691307167)) (lf 16175194287) (lf 15033172020)) (node (node (lf 26941055131685) (lf 1008900880973856812) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 855761998687027214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3252619) (lf 8855193839290336739344))) (node (node (node (lf 2885804043) (lf 7600833261072361553944) (lf 2885804043) (lf 2885804043)) (node (lf 8855301943827497320616) (lf 1116998268757737524) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8855378520966094717072) (lf 127550328455204) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3359063)) (node (node (lf 10671562903) (lf 774706000816341022) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184553) (lf 8855392024062220468288) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321741) (lf 846773490995839024) (lf 6510321741) (lf 6510321741)) (lf 100066161770526)) (node (node (lf 15100813471) (lf 7527055300772736909352) (lf 15100813471) (lf 15100813471)) (node (lf 11806208975238779568176) (lf 7010609499510527197192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507192074449) (lf 109964048269376)) (node (node (lf 61026184060971) (lf 9150422824656682041388) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980293) (lf 8560145012202737745934) (lf 13758980293) (lf 13758980293)) (lf 3293461) (lf 8855220860888101011472))) (node (node (node (lf 95668115996815) (lf 900803493190074392) (lf 95668115996815) (lf 95668115996815)) (node (lf 64324987412501) (lf 8264979114614571089974) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 127550328553508) (lf 974937) (lf 974937)) (lf 3285391)) (node (node (lf 101715094446217) (lf 9150368773764572102686) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752224443) (lf 8855446074954330406990) (lf 12752224443) (lf 12752224443)) (node (lf 7852564517) (lf 1044939574134423602) (lf 7852564517) (lf 7852564517)) (lf 131952670539816)) (node (node (lf 10773348927599370608644) (lf 8264979106917989695528) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 97926681079912863791333380) (lf 846753699786424332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712130743) (lf 136354475212896)) (node (node (lf 105015240155279) (lf 9150539918246993887276) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 6936768486617095995412) (lf 131405666967751) (lf 131405666967751)) (lf 3326245) (lf 7084387473004291375120))) (node (node (node (lf 10035389090457605734408) (lf 7600896311467144855576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93694038668630720082395158) (lf 7600923351756606799930) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 828759092217905190) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 12550660251) (lf 9150404802561591132190) (lf 12550660251) (lf 12550660251)) (node (lf 1581245) (lf 116010288283690) (lf 1581245) (lf 1581245)) (lf 136904835670185) (lf 102266258800686)) (node (node (lf 57728185999397) (lf 9150666016837537234984) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 7674692288364302270476) (lf 57729796874249) (lf 57729796874249)) (lf 1121531562716496056) (lf 6420178585559972954128)) (node (node (lf 35737416622097) (lf 8855274920576303972398) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434569) (lf 103364830920740) (lf 62127843434569) (lf 62127843434569)) (lf 3440955) (lf 8855355968876922372112))))) (node (node (node (node (node (lf 1409359877) (lf 9150666003643397701648) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 8855301942174068244526) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 10737827878) (lf 53331750395977) (lf 53331750395977)) (lf 3408193)) (node (node (lf 88520417992841) (lf 7379562404179991855128) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505339063) (lf 7822320309438543102010) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 104457765797926) (lf 6510288969) (lf 6510288969)) (lf 92368640737296)) (node (node (lf 12684845205) (lf 9150422816960100646942) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244511) (lf 116012436029482) (lf 35738356244511) (lf 35738356244511)) (lf 1974477) (lf 116559910174766)) (node (node (lf 128105521225897) (lf 7527055302971760164908) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035271) (lf 87970460024846) (lf 128107132035271) (lf 128107132035271)) (lf 2015470) (lf 7379409277394614468624))) (node (node (node (lf 79791760605869319544422404) (lf 7084306412609045069848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132503030849681) (lf 864793387331960884) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912858284177) (lf 127554087092274) (lf 114912858284177) (lf 114912858284177)) (lf 3457357)) (node (node (lf 3422724115) (lf 9150512885654113337368) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 7600959383852160712768) (lf 66524279119897) (lf 66524279119897)) (node (lf 761931) (lf 114354578407466) (lf 761931) (lf 761931)) (lf 100065759117336)) (node (node (lf 88521357615247) (lf 8855364983772758523934) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 846751500763168776) (lf 12819325087) (lf 12819325087)) (lf 7584211049) (lf 113261912113206)) (node (node (lf 33538124898317) (lf 7527091331768779194412) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 936826793187688462) (lf 5302231115) (lf 5302231115)) (lf 3293449) (lf 6862963493724590800912))) (node (node (node (lf 13758505101) (lf 6715398552731947221016) (lf 13758505101) (lf 13758505101)) (node (lf 32439284441139) (lf 1080973869248479284) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745107) (lf 104457765732388) (lf 1745107) (lf 1745107)) (lf 3440993)) (node (node (lf 31337759285257) (lf 7600833264370896437278) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 7822347338732888768584) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 8560118009296671146032) (lf 1843297) (lf 1843297)) (lf 116558836432926)) (node (node (lf 12953329817) (lf 837761893560385576) (lf 12953329817) (lf 12953329817)) (node (lf 106115691323553) (lf 6936615359831718608908) (lf 106115691323553) (lf 106115691323553)) (lf 132506789224625) (lf 131954281152576)) (node (node (lf 34637770743847) (lf 8855337969871575646252) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432077) (lf 792714901499183124) (lf 14027432077) (lf 14027432077)) (lf 3490073) (lf 900799095143563280))) (node (node (node (lf 1187857) (lf 1080947480969248792) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8265006136212335362102) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 1098979471933243428) (lf 1777875) (lf 1777875)) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 918821190502875166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738222026805) (lf 950362884998135822) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 8781505966376422457404) (lf 1908841) (lf 1908841)) (lf 102266124582956)) (node (node (lf 31338833174565) (lf 8265006128515753967656) (lf 31338833174565) (lf 31338833174565)) (node (lf 13691846853) (lf 828739301008556044) (lf 13691846853) (lf 13691846853)) (lf 8121032761) (lf 6715299469142098378768)) (node (node (lf 130854635831471) (lf 864786790262145070) (lf 130854635831471) (lf 130854635831471)) (node (lf 1071971074416656582) (lf 1098959680723894292) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3162411) (lf 9150422809263519252496)))) (node (node (node (node (lf 2483200005) (lf 711652307498156056) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446953) (lf 8855355985369596788782) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 130852622024742) (lf 53331750395921) (lf 53331750395921)) (lf 3522881)) (node (node (lf 114910844559503) (lf 8855301930079440338968) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772813353) (lf 7600977394952135344186) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 855787287454646310) (lf 5973286937) (lf 5973286937)) (lf 100065222246416)) (node (node (lf 12684796045) (lf 7822284265248361283614) (lf 12684796045) (lf 12684796045)) (node (lf 34638576148527) (lf 116010288300080) (lf 34638576148527) (lf 34638576148527)) (lf 1957999) (lf 12214255668)) (node (node (lf 127555698294953) (lf 8855220876281263800364) (lf 127555698294953) (lf 127555698294953)) (node (lf 114912455598217) (lf 78067876003854) (lf 114912455598217) (lf 114912455598217)) (lf 16510730430) (lf 8855148803294062952464))) (node (node (node (lf 110512261243017) (lf 8855193843688383250456) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766673) (lf 1008908577555300404) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 936852087324147772) (lf 123709085556937) (lf 123709085556937)) (lf 3457359)) (node (node (lf 10182981059645284720644) (lf 9150666008041444212760) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106115288719529) (lf 9150485886046581620800) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 936849882931986474) (lf 614427) (lf 614427)) (lf 123155503644696)) (node (node (lf 105014031999119) (lf 8855446048566051340318) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 846751500763185160) (lf 12819226783) (lf 12819226783)) (lf 7584161841) (lf 136351656640566)) (node (node (lf 33538124849165) (lf 9150404810258172526636) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 846754799298166798) (lf 44535388872717) (lf 44535388872717)) (lf 3408145) (lf 8855211853688846254096))) (node (node (node (lf 1171471) (lf 7822203197156533583896) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 1117004865827602484) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 846773490995822628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178857)) (node (node (lf 10330573028832560988180) (lf 9150359766565317345310) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 8855446071655795523656) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101264032) (lf 846777889042399282) (lf 15101264032) (lf 15101264032)) (lf 94569274638376)) (node (node (lf 15101075617) (lf 1080956277062271016) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118368) (lf 792721504743063564) (lf 869299194305118368) (lf 869299194305118368)) (lf 66528305913909) (lf 136353133035596)) (node (node (lf 61027123585067) (lf 8855355984270085161004) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 855765297221894164) (lf 61028331806735) (lf 61028331806735)) (lf 3440927) (lf 1080943082922737680))) (node (node (node (lf 44531361898505) (lf 7600878297068635340824) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8265060179407863906358) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1071960072789655588) (lf 1728711) (lf 1728711)) (lf 3375481)) (node (node (lf 7969822190145161560200) (lf 1080950779504132126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1423172670715232300) (lf 116011094507580) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 108807751488355205487820840) (lf 8781695117560772362300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 113261241024556)) (node (node (lf 26940786663433) (lf 8265060171711282511912) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 792710503586988044) (lf 5302198343) (lf 5302198343)) (lf 136905641238745) (lf 7526956208386795044880)) (node (node (lf 1450033) (lf 1080959575597154350) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 7010609506107596963860) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3424565) (lf 8265006115321614434320)))) (node (node (node (node (lf 2617319431) (lf 7379409281792660979736) (lf 2617319431) (lf 2617319431)) (node (lf 91882494582086001678942224) (lf 8855392014166615818286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843385361) (lf 130852622024746) (lf 62127843385361) (lf 62127843385361)) (lf 3293509)) (node (node (lf 97317584773261) (lf 8855337958876459368472) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524816023607) (lf 8265069188806141919290) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 1044939574134423590) (lf 16711885013) (lf 16711885013)) (lf 116557896908816)) (node (node (lf 103364428988556) (lf 7600959365160463040542) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691405471) (lf 950362887816708152) (lf 106115691405471) (lf 106115691405471)) (lf 13503521126143666798638) (lf 13690830900)) (node (node (lf 32438747504683) (lf 900814488306352172) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906121) (lf 792711602964316174) (lf 128107668906121) (lf 128107668906121)) (lf 7584096321) (lf 7084306408210998558736))) (node (node (node (lf 109962438312073) (lf 6715389545532692463640) (lf 109962438312073) (lf 109962438312073)) (node (lf 132503030800529) (lf 918839882200645684) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085524113) (lf 3355754532) (lf 123709085524113) (lf 123709085524113)) (lf 3473749)) (node (node (lf 2080579607) (lf 8855193846986918133790) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297257) (lf 7822347334334842257472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663131) (lf 1071960072789655594) (lf 1663131) (lf 1663131)) (lf 94568603549726)) (node (node (lf 10805829785) (lf 6862972514117985091624) (lf 10805829785) (lf 10805829785)) (node (lf 4362592305) (lf 6936768480020026228744) (lf 4362592305) (lf 4362592305)) (lf 16175194345) (lf 123157785346106)) (node (node (lf 26941189349415) (lf 7822257251347178405932) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493409292) (lf 7674692289463813898254) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3178773) (lf 7084333429808762830864))) (node (node (node (lf 43433863667727) (lf 819738698689445912) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299827) (lf 1080987063388209204) (lf 64325524299827) (lf 64325524299827)) (node (lf 972894631594852500) (lf 103358119952420) (lf 972894631594852500) (lf 972894631594852500)) (lf 3342697)) (node (node (lf 88520954929289) (lf 7822203200455068467230) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 9150666036628746534988) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258181) (lf 1044938474622779442) (lf 7047258181) (lf 7047258181)) (lf 102265856147496)) (node (node (lf 29140078370853) (lf 7379535391378320605224) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 792710503452672012) (lf 581699) (lf 581699)) (lf 2023543) (lf 131955623329876)) (node (node (lf 61026049777679) (lf 9150512896649229615148) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 936830091722539028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3178789) (lf 7600878292670588829712))) (node (node (node (lf 44533509398537) (lf 7084387477402337886232) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 9150593966940080570422) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 101158828195878) (lf 1630359) (lf 1630359)) (lf 3506553)) (node (node (lf 3959676955) (lf 7527091324072197799966) (lf 3959676955) (lf 3959676955)) (node (lf 1548475) (lf 14160314406) (lf 1548475) (lf 1548475)) (lf 136905372803273) (lf 136350985551916)) (node (node (lf 31339370061861) (lf 8265096200508301541416) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 6936804511016068513804) (lf 57729796874309) (lf 57729796874309)) (lf 1121531563521933528) (lf 9150269686876188377104)) (node (node (lf 35737416622121) (lf 9150404811357684154414) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434573) (lf 96767761055780) (lf 62127843434573) (lf 62127843434573)) (lf 3506487) (lf 7600959357463881646096)))) (node (node (node (node (lf 40133852274697) (lf 8264852997332330070040) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524493969) (lf 837769590141796404) (lf 97318524493969) (lf 97318524493969)) (node (lf 132505178595533) (lf 846773497706807344) (lf 132505178595533) (lf 132505178595533)) (lf 3424585)) (node (node (lf 114909770817673) (lf 8855355973274968883224) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953542169) (lf 9150539925943575281722) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 936845484885409834) (lf 15101272217) (lf 15101272217)) (lf 86871619387416)) (node (node (lf 10551960982613777399830) (lf 7600977379558972555294) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 828750301493657608) (lf 12953575599) (lf 12953575599)) (lf 132507191861423) (lf 16107044916)) (node (node (lf 33538393350187) (lf 1080958476085526572) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 792711602964348942) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3318163) (lf 9150341744470226436112))) (node (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 918844280247222324) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609906966672) (lf 96760244813860) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3424599)) (node (node (lf 12282175639) (lf 6715389548831227346974) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 8855446067257749012544) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241820749) (lf 855780690384797744) (lf 6241820749) (lf 6241820749)) (lf 102265185058846)) (node (node (lf 88521357598865) (lf 7600842277067709333544) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691421881) (lf 7231970428395444469768) (lf 106115691421881) (lf 106115691421881)) (lf 132507191877809) (lf 112163071557696)) (node (node (lf 34637904994343) (lf 7527172396562072010796) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 87970862628884) (lf 112713566560397) (lf 112713566560397)) (lf 3375385) (lf 9150368766067990708240))) (node (node (node (lf 113260302041231) (lf 918817891967991832) (lf 113260302041231) (lf 113260302041231)) (node (lf 33538930286629) (lf 8855274924974350483510) (lf 33538930286629) (lf 33538930286629)) (node (lf 729111) (lf 134148203626532) (lf 729111) (lf 729111)) (lf 3342703)) (node (node (lf 119309428007061) (lf 819741997224329246) (lf 119309428007061) (lf 119309428007061)) (node (lf 104466222637210) (lf 9150666047623862812768) (lf 104466222637210) (lf 104466222637210)) (node (lf 6778560549) (lf 8560136028093227171896) (lf 6778560549) (lf 6778560549)) (lf 136350717116456)) (node (node (lf 30239724216359) (lf 8855274917277769089064) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 936825693676011532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023607) (lf 136355548954736)) (node (node (lf 131404458762415) (lf 8855446056262632734764) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967695) (lf 7674638249566820237332) (lf 131405666967695) (lf 131405666967695)) (lf 3162407) (lf 7379535378184181071888))) (node (node (node (lf 79724190736521) (lf 7822257240352062128152) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 7822284280641524072506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 846773490995822630) (lf 6510288981) (lf 6510288981)) (lf 3383707)) (node (node (lf 10805797013) (lf 7527109338470707314718) (lf 10805797013) (lf 10805797013)) (node (lf 1548461) (lf 14160379946) (lf 1548461) (lf 1548461)) (lf 136355549880520) (lf 105564793733166)) (node (node (lf 57727112224777) (lf 783720896652492844) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 8560136003903971360780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1121530463204868280) (lf 711647909451644944)) (node (node (lf 62125695688721) (lf 9150422825756193669166) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 127554087092260) (lf 44535523123217) (lf 44535523123217)) (lf 3473723) (lf 9150503874056812068880))))) (node (node (node (node (node (lf 2483101701) (lf 6198817661073102192664) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 9150449847353957941294) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 101165807632422) (lf 62127843418185) (lf 62127843418185)) (lf 3440961)) (node (node (lf 97316511015049) (lf 7527136356769936703512) (lf 97316511015049) (lf 97316511015049)) (node (lf 135252279746710) (lf 8265042167208377647162) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120967257) (lf 127550328553510) (lf 8120967257) (lf 8120967257)) (lf 94567664025616)) (node (node (lf 10805747853) (lf 7379562407478526738462) (lf 10805747853) (lf 10805747853)) (node (lf 35738356211759) (lf 127557509644330) (lf 35738356211759) (lf 35738356211759)) (lf 1974445) (lf 123156980039726)) (node (node (lf 128104984289417) (lf 7600842279266732589100) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 792721504877281294) (lf 114912455614601) (lf 114912455614601)) (lf 2015422) (lf 7526983229984559317008))) (node (node (node (lf 92919001391241) (lf 7600815246673852039192) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766697) (lf 900822184887795764) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 846777895753318456) (lf 132506252353743) (lf 132506252353743)) (lf 3359055)) (node (node (lf 1220629) (lf 8855392002071987912728) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 7822320312737077985344) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 127550328553514) (lf 761883) (lf 761883)) (lf 102264782405656)) (node (node (lf 105014166282391) (lf 9150512888952648220702) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015642808479) (lf 1044909887320260616) (lf 105015642808479) (lf 105015642808479)) (lf 7584211025) (lf 116560447045686)) (node (node (lf 33538393350181) (lf 7600878308063751618604) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 1044913185855193102) (lf 13893214411) (lf 13893214411)) (lf 3244301) (lf 7527046280379342618640))) (node (node (node (lf 112711552868493) (lf 6862972505321892069400) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284424723) (lf 1117002666804314164) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 114354578341924) (lf 1744981) (lf 1744981)) (lf 3473761)) (node (node (lf 48932092846089) (lf 7822194193255813709854) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116994424628641944) (lf 8855365006862502707272) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12986944728738600517712) (lf 7674692308155511570480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 123155906297886)) (node (node (lf 15100813465) (lf 864783491727261736) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171377) (lf 7674485122781442850828) (lf 106115557171377) (lf 106115557171377)) (lf 1085498367650955440) (lf 136352327729216)) (node (node (lf 25841409253391) (lf 7600977387255553949740) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758931085) (lf 81367216193556) (lf 13758931085) (lf 13758931085)) (lf 3522841) (lf 918813493921480720))) (node (node (node (lf 9346855575561) (lf 1116976278525083672) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 8855301946572114755638) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 855787287454646308) (lf 1777863) (lf 1777863)) (lf 3506545)) (node (node (lf 7969822190145161576596) (lf 927828389891833886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738222026797) (lf 116008409186324) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642313) (lf 7674728343549600366652) (lf 66528037642313) (lf 66528037642313)) (lf 105564659515436)) (node (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228717765) (lf 846753699786473484) (lf 14228717765) (lf 14228717765)) (lf 113643491687329514818043960) (lf 6862873421732043227152)) (node (node (lf 130853696299150) (lf 927837185984856110) (lf 130853696299150) (lf 130853696299150)) (node (lf 936862535504150670) (lf 6936804515414115024916) (lf 936862535504150670) (lf 936862535504150670)) (lf 3457327) (lf 7379562399781945344016)))) (node (node (node (node (lf 4630683653) (lf 6715326495137909162008) (lf 4630683653) (lf 4630683653)) (node (lf 62125695639569) (lf 9150503890549486485550) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 96767761055786) (lf 62127843418129) (lf 62127843418129)) (lf 3547567)) (node (node (lf 88520417976457) (lf 9150449835259330035736) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813337) (lf 8855355991966666555450) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901657) (lf 936852081955274790) (lf 8120901657) (lf 8120901657)) (lf 102264245534736)) (node (node (lf 87971266199692) (lf 8855301933377975222302) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576148511) (lf 950362887279837232) (lf 34638576148511) (lf 34638576148511)) (lf 62129856700463) (lf 12482723892)) (node (node (lf 127555161366664) (lf 9150368781461153497132) (lf 127555161366664) (lf 127555161366664)) (node (lf 128106595131529) (lf 78068144439310) (lf 128106595131529) (lf 128106595131529)) (lf 8121098337) (lf 9150296708473952649232))) (node (node (node (lf 92369178460297) (lf 9150341748868272947224) (lf 92369178460297) (lf 92369178460297)) (node (lf 132504104607917) (lf 1080966172666970164) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1044938478381236284) (lf 132506252353741) (lf 132506252353741)) (lf 3539279)) (node (node (lf 14295441557) (lf 756691602306826270) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719513) (lf 7600977398250670227520) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007643) (lf 855787287454646314) (lf 1007643) (lf 1007643)) (lf 131951596797976)) (node (node (lf 720663361889681550) (lf 9150666011339979096094) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7084410014100092207262) (lf 1044909887320277000) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 62129454063665) (lf 105565599039546)) (node (node (lf 11879686285) (lf 7379535393577343860780) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493458500) (lf 6936804512115580141582) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3457297) (lf 783705503489703952))) (node (node (node (lf 25840603766799) (lf 8264925054926368129048) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 1080977167783411764) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 936845484885409828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211625)) (node (node (lf 84628054252196339615170568) (lf 783713200071098398) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 9150666034429723279432) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101198496) (lf 855785088431358002) (lf 15101198496) (lf 15101198496)) (lf 95668786282536)) (node (node (lf 123705863905425) (lf 1116985074618105896) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194305052832) (lf 828750301762093068) (lf 869299194305052832) (lf 869299194305052832)) (lf 13724918087124272316468) (lf 123159127523406)) (node (node (lf 61026049810447) (lf 7822347323339725979692) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 936830091722522644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3473695) (lf 1116971880478572560))) (node (node (node (lf 44533509398543) (lf 8264961083723387158552) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 8855355989767643299894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023635) (lf 1098981670956531748) (lf 2023635) (lf 2023635)) (lf 3424633)) (node (node (lf 1269787) (lf 1116979577059967006) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 14160314404) (lf 12953559227) (lf 12953559227)) (lf 108807456308923179341512744) (lf 116559775957036)) (node (node (lf 57727649128487) (lf 8855355982071061905448) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 6789194529629104635916) (lf 13893181639) (lf 13893181639)) (lf 136905641238713) (lf 7600743184681767469072)) (node (node (lf 26941189365801) (lf 1116988373152989230) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 9002857866071852417044) (lf 1712209) (lf 1712209)) (lf 3359031) (lf 8855301925681393827856)))) (node (node (node (node (lf 2617368583) (lf 7526983234382605828120) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526761) (lf 8855446057362144362542) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192721) (lf 134151156957226) (lf 62128917192721) (lf 62128917192721)) (lf 3342661)) (node (node (lf 114909770817677) (lf 9150485864056349065240) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772715033) (lf 8855364999165921312826) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 96760379080746) (lf 14564368537) (lf 14564368537)) (lf 123154966773776)) (node (node (lf 103364831641740) (lf 7822320294045380313118) (lf 103364831641740) (lf 103364831641740)) (node (lf 12953575611) (lf 6936606350433440595976) (lf 12953575611) (lf 12953575611)) (lf 13503521126143398363182) (lf 13825065012)) (node (node (lf 10994736874783114616842) (lf 918828887084269612) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262142083443769540) (lf 78068681326606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 211114286383168) (lf 7527028265980833103888))) (node (node (node (lf 900812294652559497) (lf 6862963498122637312024) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 132504104607889) (lf 927847081589604404) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 101158828163108) (lf 132505178546321) (lf 132505178546321)) (lf 3490133)) (node (node (lf 3691192343) (lf 9150341752166807830558) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 8855365002464456196160) (lf 136901614297241) (lf 136901614297241)) (node (lf 14094516378) (lf 1044939574134423594) (lf 14094516378) (lf 14094516378)) (lf 95668115193886)) (node (node (lf 10805829777) (lf 7084333443002902364200) (lf 10805829777) (lf 10805829777)) (node (lf 4362575921) (lf 8560081958509419560968) (lf 4362575921) (lf 4362575921)) (lf 16175194321) (lf 131953878499386)) (node (node (lf 34637904994347) (lf 8264979109117012951084) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082885) (lf 8560136005003482988558) (lf 114912724082885) (lf 114912724082885)) (lf 3195157) (lf 7527055287578597376016))) (node (node (node (lf 113810124972175) (lf 837753097467363352) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 1117015860944044084) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070630109332) (lf 104457765797924) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162479)) (node (node (lf 101715631349911) (lf 8264925058224903012382) (lf 101715631349911) (lf 101715631349911)) (node (lf 94902964506261946789871642) (lf 8855392031758801862734) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 1098981670956531762) (lf 7047258149) (lf 7047258149)) (lf 105564391079976)) (node (node (lf 10773348923201055662084) (lf 7527109343968265453608) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1613893) (lf 76969169682444) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 136353669906516)) (node (node (lf 91277957943850287122169870) (lf 8265096202707324796972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 81367216242708) (lf 131405666967755) (lf 131405666967755)) (lf 3260709) (lf 8264961079325340647440))) (node (node (node (lf 10035389090457605750796) (lf 7379535382582227583000) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638441930791) (lf 7379562422871689527354) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 103358119886886) (lf 2023575) (lf 2023575)) (lf 3187075)) (node (node (lf 1302683) (lf 7822239229252087496734) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 116010288283686) (lf 12953559213) (lf 12953559213)) (lf 136905372803241) (lf 11677368366)) (node (node (lf 26940786647049) (lf 8855446054063609479208) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 7674674273965792755724) (lf 44535120437257) (lf 44535120437257)) (lf 1121531563521933496) (lf 6198817656675055681552)) (node (node (lf 26941189333009) (lf 7822257252446690033710) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523155985) (lf 10737827876) (lf 44535523155985) (lf 44535523155985)) (lf 3359035) (lf 8855337954478412857360)))) (node (node (node (node (lf 40134926016521) (lf 8855148807692109463576) (lf 40134926016521) (lf 40134926016521)) (node (lf 132503030849705) (lf 864791188308672564) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 1098975076840013872) (lf 114912858316945) (lf 114912858316945)) (lf 3457353)) (node (node (lf 114910844559497) (lf 9150503878454858579992) (lf 114910844559497) (lf 114910844559497)) (node (lf 66524816023605) (lf 8855446063959214129210) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 101158828261418) (lf 16711885001) (lf 16711885001)) (lf 94568200896536)) (node (node (lf 10551960982613777399822) (lf 8855355976573503766558) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 846764700003172360) (lf 12953575583) (lf 12953575583)) (lf 16040714415) (lf 16643981364)) (node (node (lf 26941055131661) (lf 1116987273641361452) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 828740400520183822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3482023) (lf 6420241635954756255760))) (node (node (node (lf 42334217707533) (lf 8264916047727113371672) (lf 42334217707533) (lf 42334217707533)) (node (lf 8855301943827497320592) (lf 927851479636181044) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906933904) (lf 3355787300) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3318163)) (node (node (lf 12282224791) (lf 6862963501421172195358) (lf 12282224791) (lf 12282224791)) (node (lf 136901614182553) (lf 9150666030031676768320) (lf 136901614182553) (lf 136901614182553)) (node (lf 794719) (lf 936845484885426224) (lf 794719) (lf 794719)) (lf 105563719991326)) (node (node (lf 106113677910169) (lf 8264925063722461151272) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 7674692286165279014920) (lf 106115691421873) (lf 106115691421873)) (lf 16175145169) (lf 113262583201856)) (node (node (lf 26941189316623) (lf 7600959372857044434988) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980237) (lf 87970862743572) (lf 13758980237) (lf 13758980237)) (lf 3408153) (lf 819734300642934800))) (node (node (node (lf 113261375783055) (lf 927825091356950552) (lf 113261375783055) (lf 113261375783055)) (node (lf 33538930286613) (lf 9150422830154240180278) (lf 33538930286613) (lf 33538930286613)) (node (lf 581655) (lf 846777889042399268) (lf 581655) (lf 581655)) (lf 3375473)) (node (node (lf 101715631349897) (lf 837756396002246686) (lf 101715631349897) (lf 101715631349897)) (node (lf 12617998490) (lf 116007603879944) (lf 12617998490) (lf 12617998490)) (node (lf 7449944167) (lf 8781496956978144444472) (lf 7449944167) (lf 7449944167)) (lf 95669054717996)) (node (node (lf 10847144907794660253702) (lf 9150422822457658785832) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681115943859833552900) (lf 846753699786440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2039929) (lf 6198790635077291409424)) (node (node (lf 131403519221903) (lf 9150593961442522431532) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717255) (lf 828743699055132692) (lf 131405532717255) (lf 131405532717255)) (lf 3211559) (lf 7527109330774125920272))) (node (node (node (lf 88520417992845) (lf 8264979098121896673304) (lf 88520417992845) (lf 88520417992845)) (node (lf 93696104730989123407855638) (lf 8855301948771138011194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1044931877552914470) (lf 5973385289) (lf 5973385289)) (lf 3342721)) (node (node (lf 10805797005) (lf 7822257243650597011486) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 116010825220138) (lf 1564735) (lf 1564735)) (lf 136355549880488) (lf 109962840309806)) (node (node (lf 57728186064937) (lf 6715398563727063498796) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 8781496932788888633356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2007229) (lf 6715326490739862650896)) (node (node (lf 35737416605737) (lf 7379562416274619760686) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 134151156957220) (lf 62128917192783) (lf 62128917192783)) (lf 3326269) (lf 8855364976076177129488))))))
set_option maxRecDepth 524288 in
private def p19086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1f34dbf8ab215ea6dec0b7053603426ddc36d07a136e624d84c89b5f189431a4dab865a34e26bbc4910999351624d8d449a8f0e941e84d31895a0f422dac4910991000600085b49a5b14642c24d0d874a0f3a593cd1b089919fe23283b9096d19f627d839a8cf715446a346798212160233bc36f072d19ce14b8daa8c430ebc1e786270c4119c62608dae885712e4698405780ae10aa2cfc48d0b3d19be2448d2c8c67130c3194665828a1272137c28b04dd034e0ff80d28cbb07fc6bb465b89ba3432325c16d164d0d6e0b98672823f130c08f435386a60d6a1e8c4c107a1113e221844e8897110c22541238986048a08dc4c302350486261812087ab13041ea43cf89820f3a1e9c4c107a516c632585b08c2319e430845b78cf216da312c6650c4916be33285ae88c719c423146578ce219ba2f6c6710bd9188e33d86228bef19f42fb46018c0219fa32ac6010cb918fe30086548c2f180430b45a58c7e16922dcc65b0b71000633b80008c7b19dc32b44638c7a118a6dbc0b9023b130c08e4db58912131e25f84c688a7124c2294d9781ee04d405d8130894312846cb435f801e0d7a22ac44508a9132e24c84ca99fb126467e4d5d829635726d9c045022536c6022810e9b5f046c25683d09b5b0e941d74dab816e343e24484bf01a2355c6874d4f816a353a27ac49f09ea15d26d4c09d006d36260548d889b4f0dbc23c4da5871211e26d1c297016e3472265c42d0995186e1b683b106fe186c3114cf7817633da6d0c5751b3f13942994d9d898602d408e4d2b8b2a210230ec6710c3915de29a85768ba31744695833a9b3707d46a4c4c11a9136666c6837c9b2f02ec09e802901c9352602a8d489b2b0fc44e54d93865a35ea215c5190b0a1624239855d065e01642154c0383ee05746014d918656065a02bc51900ae363e2c28473085536363138618889b110c2264d8b88a6142a6c4c54d1a39007e00f807a9a93352419d4d8786da0e022f3c6650bce07626c2c6270b55360e0538457892a115a6c0c5590af135fe2e685f10501342e05a80cc99df0c8c6bd463789860c4c67745c39a16170a307c64b0c6d16ce30785b28c4f19f431340d3841a082c3d640c981a6117406445c78b8e13041e9860f0c5d35f62e0860688af111422b4453888a114a335c4450cd535ee28d85888cc719943314d79896e14141d444578aa2115a6bbc20d03ea26326bac5ef0c8135ce0ae82809ae3108c6804d6f8cca179a6b6c3a7096d35ae05a8d1c9ad302fc1958a6889e700a42794d67846e0d426b2c55d0632161a2fcc67b0bf1358e2218359089517be33e85ee893b1274266463b8cfa18ec2314d2f827234bc18f84770b0d10ce2198499099135861288bf88c1b183c306462d8cca18b26afc01d01a133ce2ab829119e5357621c84ce99ef0c9467b4d5b8152032a215c42b07d5356621784c885e30bc42c045d38c1e174a2f8c6710be1355e32285c18ce217026aac2f50b01354e05b830f1a9d354609c8d2e9a5b12fc07a84c70c8219f405a83111a5934be18f8a688b9334bc2e44d4f891212fc07a8d4102393536222845688a70d842294d4b808a107c1d383c89a93182c68a811e9a8f111422946498c9619226a2c14b0999350e29a850a9a8303b40664d3f816a34822c6c51f0b1934f627282890af534ee17f8d398ab2161a69bc5591a6b0c7c2c34d338946039a698c47d088602d4054811d1a2e113a697c67d0c8134b62e4811c8c670a743194d1d8906110c68e4d2b8c96182a319c443090602d405480cd0b7a16fc33e867b0b9218cc08e84a7089d34a624f84f50af5349e24d8d25829a1332691c321032d3486261830501ea04721c1c3831a3f18cc30dc67b0c35347622780cd1a3718cc33d85be9a33156418b85869a2f18cc33d85ca9a2b192c2e84d138b9219f43014d11892a15e2687c489098d343600881568cd70d8422a46698552123c06841978aba161a01dc03b038e065a30ac63f0c2919461df84b6877b0ef425b435d86a611241ae4613892611e22bec5350a0115de2bb84690af91666335865080031664000412d825a016a2f5c3c706d10d7e1a984d908920d7a1ddc3bb096d178632d86688bbb19dc2ee459b8b361782109c2130b77177433b85ea8b3b16742dd45e58cee17922d4c63f0b51169e2d3866b0c251fe600b81c702bd1fde23485848feb16ac3f9c67d0b9119d623185cd0ce218f2203c32905890fd61fa87f30cea101c1f887fe87eb1fe433a87f707ea1fd23fcc7f915860fdc56347f9881e100c56047f3882a10241fe8ad08ceb1fe43fd83fb0fe519ce00a84e102bd187e5568897053a291a2e2c14b0852133a2d0c83112fa02a44c4459f8ce619d42cf85a10c3e17141c0845f019d342e332861e9a13126421a84ca9a0f11142488478964f05bc0b18b2688cf126c26643a181ee04ba1cdc3a108ce0e6a682c45106d113ce25080ea89e319ec31944d189e6134427843b1874a0ec2210c49908421322681c36f074e10641f34d0186de0faa67fc36f08420f9a67ec42d099133ee17e811699f30344076c5c90cfa16f2071c0ed08d6038a67bc0fb026133d6145830119e7091413f4cf188e611a4016839c84df0914172826e94d303dc0984a3b99e633c4534828f147533ce44788730516219a678c29d0526288a677c0b90239) (ReplayFast.packedGroup 6 0x123c2e34e5b85f6141408b814d0e6a163c39b4e5385f634e45de858708de11a41e3865102061152724c1990a1614e402581aa9c5f0b545bc81a318cd340669c8d650e5a0b7469c8d01048a1ce26e1c58d058d340669c871e99a700041634c3d8e56163c39441ef832a07ba516ca2d0b1e38c2516c9eb032a28b25dfc173186507be0f78c3c96db23bc72488fa9543295c550824514e929760aa8bf691d723b42c788ea93e327c40db81c518f127c665e81b51909279e4f9858f13e116de52e858f14b5168e4d4858f1355098e2d1826318ba09945e3426384c609845f245a399a62f7c1368c5288c7118c5ab819b16d912fe6e184b68957163c38e44638346067c62442f18de20bc437a435596c6325c0d48c3e85e3163c37942818502103420b889c85031dcc205876c81e30e5c0c483988003000435c8e5b0e360aec38f858f0e3a0c7c078424787a603ce25284c681e308cc002c1391c5d000672d871b1ca6398c2c78e650b1a39847298e5b0e360584123871d00020bc438740019cb61c6c73284bb1cc202e47298557090e12fc2c6844705120a046da8d0f0c8219143f985c11cba000417f83131af61bda000c0051b3a048425580f301e2004c23180ab06aa0002140c54b1cb61c6c7328e6101720fbc1f984050b4617341408121009a1c5c38985191a010a0617f83131af60a042c445a39ca639842ab8e5b0e36121c14486570ace13945df42818a32279a123c4bb0172155c24384470512354c1878ddd0b9a1fcc2e085f10c820344140827f098e001400a8247081a101401185b70b452efe72d871b1ca63984243828904662efa732c2b90d45398e7298e5b0e36163c38e85050e293986156870c87670ecc3214e5b829a396a72fc2db0e1d12a62e7862d0b9a130c028836d08c612a41e84e5d891e033272dcd770b19396607c81128b6f16dc0554e57887e10f4335c4930cd5395607b81129ca70aec38f4e2188463882728c4ef1c9f18fc2ed4e4d8b1e2192725c2d1181d2efe05b85c101a200640c74b5380562d4a5b8cbbf16e2095c1298bfa977f2efc611826717ed392612289048c2f185c1a94b61861e02e45b080f50bea34540914e4782720bec722c0f70221390e0a4834e9c8313bc01186538b4a194a71fc3dd087938f61d283d29c772d846798ddc9127120424588929c7313342348d349c6f18742b1837c9c6b160419e8586886310c42674e33891e00746de4b6181722d82679cd150be92f0602a842b8856048a1dac4bd06b20ed25dec5530b012dc65e0825117792d861878cf281970db40654b55861a06546514b5389f210dc1cd41ab83562d545a98c9b035a2d825aac19b0352069c5b34b538342068c5b841ab835631345aa81a5187906ae7198b530356310a719c19f033a2d6a718c9ed145e06544ce458d85761632717c2fb069d35ae25c8d6a9a8302d46a08d9c9c5b3894089466d8cda159a065c01d019538ae05c80b710410e4625e844e870b0e441c284789c4f389c1f34e298972113a713c1e107c90ece31183b29c4b1414711c507009532fe0fe8cbe9c4314642a34e1f816e33ca70ec0b7019911361ac844c9c3710bc2674e19829a133a2e4c5c90ce1385e0fe80789c2b0f7421f42a18dce0534150442b9b920f52150c2a10dce35942154e138032064a708c0a9051e0332707c5ef0b79383628e841d883a0fa2705c0b10229381e25d8da3881a19ba215c42b0b1b154c70242dd85f603e418b82dc885738142a58dfb0ab2346469c858505fe0d0c70386ef0de21a7c0a48139097210ac6d1858c9c0f34a43794da3882610044dfc9c50a3226fa338c4b9098d0a86373814d0de20a843738d651bf61a7c3388da29bfb37b46ee46718abe381c0a481391c0a156469c854b05fe1bbc25c842b082e163626386410c861fcc31384f11c16163422780a9117510ae25f8dfd0f4a1e8407a842a8b1b02d43388e0d1342269c07a866f1b3a25fc17f858c9c1b38046ee898113660c742c64e0b9182268c6ee89ae9c1311dc0994e018626013c09042a185421bc424f8da38b1e1bd268ec311023d0a8637382a10de120ce147824519710a862c78d650d3e052470286f50a9634e42ac83430af613ec36686ef097220cc05482a11b46380468e48338f42264420b88329c0f346437a4e0585f616026edc0511bb60f4a701c4fb0af5380605a8139117937fe028811a9bfb052409c87789bf737ec41e848913ad37ee241847d107d20ce419899b0ce7006c33946178c2e176a6fcc5850b0e143417f8df907a936be0288dba876b112c6d783b4876312f41d88daf089537e631785d3023d37866f0811a9bef1fcc08f4df586de0f92014c1430052038a6f9c46908ee03926f8c36d1a1937be25184f7057e15ea6a5c3671a9519c61b686709bdb17242634deb8ab216126f4c40d098d379e31686469bc7378c2274de5889a378e2788643098d378622f83d09bbf0fcc6864ddd861e03d46db4ddb895a046a6ecc36f0879171e05a80510b8e03321c1c359097a0e0c2264dd78a96113a065c0b500a2032c6e2c5c11b8937561b680511b8a18741c04dd3893213326e8c357014e11526e7c55d0b09373605a867180a219c26e5c5870b0a0bfc286812107a6372631685ce9b8f02a468e4d1b9a36032268fcd1f089537162e6862b0ce1370e1f083a89b83)) (q (ReplayFast.packedGroup 6 0x1934076866899b30ca40cb41e98a360ca40f44cd188ca11c40724ccf86d20e62660c51b0b090df668f837c8a3b14746fa4cbd86ca025a65dc0af1a9932de2668469065a161a5f5c4251b81113625e844c842b05bc10a438388fe0e0a186c48f17d5086618682188b9312e42e44ca38172380264ac48f1b7904fe05d813e9127123c4494c8789363602642c0a9091212e422786310fe63672641c47d0972379262dc49108a931660a3849c8283050471c4c5781ee04d40884613888a184a622c14b1a1118861d2862097d7155c14d856696d7007470b4b378292311213ec2bd0ab209f2597c26317d6092c5e84b218a86133a325cb21166e192c61d8177165d2d765ae8b6a988b0be41168350812f125c04b4c3d81ee12da1d9c4bb07e60e941d98670966f2c8459b8c5102ce31fa612c1fd197109e613c811c97d303e425b4be3817611e233bc14b099d12be211867685b315446aa42d785b212bc16b47a997c6261c02787a897c70154028879e97bf393c276464d81ea367231ec63d0c992f3e0118bbf8b4a17625ddc39300652e0e4868359120d153e50080510f69152626d85490a9d2dce00a8b2296c7005c0ea8b2389c6057a338c47d0ce12b0e25d8dec958325944b183f312c127c60af84ef0cf718fc2f1427d894615ea13dc27d08c209ea2ddc4df09ae3944228c00b02ad085600b84e1037e08542dd815e876b0ed45ef826718a50ed6129825117910e8e0a28116871f0e3c5f48c6104ae334210cc21915860fe4568438f871e2f8c1308c58871f092c1268bce861b102c1ff8411158108661f98405158d02261f283ed011211020e1c4950cf506de1c7836682a311fc1da4097815e1152002c1b705f6161c2348589000a05441d181bd16ae025c285830d0782132204bc51b0a72025c36f41bd878e012a0a8c1b705f6161c23785891a7205441a781b1012e06f4284870b01fe12fc0f1415182a2066469c8227045e13fc10c41bd85f60b6c0db858708de162469c8d65069e0d2c0d880970a1234bc07f8145058e12fc00081e30df61be471d86b682a30bec0e1409793e2328c63981bd192d00160db82fb0b0e11cc2348d39000a11441d1822d03620d3c0a8808f012e0e6427e818f16462c8436e86d90b1e1b6a594c0450a15114617d82cf846e390a002c5891a720b3c5e282cf05f606dc2c48d3902c22dcc2288b57000a315c66c801109ba196c2ec86151a860eac282835306e613f2228ce5300950c3669c82f0800b0bec16d86e51aca1b8c186830f0dbe1ad410d8004859f0bec16d81b7165211445b98b6318b6335466d8ca703420b3c3724b7385f6161c234822703620d3c1a5858d020e1152228c2fb0b0e11bc23485890a0a14642288233075211545c1834e96c7142c0db82fb1a72394c5ab86f50de6139c3748cfd0b1e1bc2594c1b705f6161c239846f08d234e4591821903322d5c02585050ca20f1407f84c9072e2d8c36e8bbb0db5086617d81b7164608640f68b290d9a06c4712852d0db52ca60bc816f1869086617d81b716460b6c5b98b29189230fc62a8c57186a071461e86fb04321b925b9c2fb05b606dc6b286d30daa1b345df830d16e61b3c10c8cba977f34e436e81b70b0e11a465e822f0aca1b6c667858f0692133436c4b73861a0b3c3678219192d2ca65918169167205ec6398c85190600bc64082cf01b62dcc72f4b2385b6316c6438cd519b6329c0d082cf038a1b9436a86fb02c608646604b21964605e40b7818116412c8e591817d02d22ca2591cbbf16452dce1338bd296732ce40be816916552ce6643816716712d8e5fb8c0502d230925abcb5716e632840d68b6296e706840d18b7296af30fc62a81a516ad2d765ae8c6903462dea5aec1a503422d725b5ccb116d606b46234c3d98ae0b3c61f4bed810202641f34bcd82d205bc6264bc58a6a13fa092c12500b52f0e2db8a5e9777139c2c7896a970703f425b45c988fa378a2e3c5c70dc1114617d82330b1a0d2a16ac56516e90b3622882d5059a32ca228cce305a232da09fc13f026109e623e85c8836f0bec69c82791aca34bc0db870d0dc2397c35c8507061e11441a7834b028a334a228c71d0e3e086411386f709fe1b440ae8b82836f359469c82fb04f20b6c69784510b8e141c0db872d0e421a3439586bb17860864113805b0df213fc369804f062213a45dd4bc3869e053461e41b785f6359413c82db1a72161c23785c70a12141c6978589048a1cdc35e8bc3069e06c407f8107097e078c0db86fa97871ce410c82270df613fc36a815d06262e0e2748c9496d330f439645c78dc60914372445185f60e8c0e1c22d1c8506de0e1825304a22f145e181b71799070e0e1825718ce30e40de8c4c83872e0c5f681c317b50e8e2c3858905f634e45de858108e60e8a13cc2fb0b0e11cc2c48d3903322ef42c082790747390c29c82210a16148420f83a707ce022c04083c908a2045a13cc58905f6392472983a30b8e38bc62185870b120bec1d184691c92394c2e38e2f195e06ac2828d011aca31dc13c870d187a092c26683491955171e16682d1188a06b45b443a38b12161c17d82dd08d2392472985051a021cdc2c78e5b0746133439a43a385f634e45de80af014e34bc2c4850d0b0e11bc6b2814d01fa12dc1d183a70e62397c35387210d7a1a3c39a84010522) (ReplayFast.packedGroup 6 0xbec284811900c201441e9846f01e612dc32883b9174a2ed45a381a50de503ce17d80050a120bfc6b284c501de03f407f811f0e5603cc05c836d04f21d543358e5716ba27121c7c11900c2131421e838f152e228c5688a11075f12ec337438f890e01445d8838f079203d439b438f94de0a6c44e40f38b9e1fcc316864101e60f421abce630b261a4c397869306ae0ebc2c9848701ea0e3c25d840d098e19043f98ddd0f6e33042c285870a320bfc6de8a008f6f1574391476d823e075c6b785ce8d270ebc0a18487028a0bec6b280050a0a0bfc18e83450eda1a4c25d840d098e19043f986fb009e328c09080b510d11db6002831d05fe359424387b30fe61904323876c8f6703d46ee864d023e013c422476d8a0a1a4e283804b0d250d5e1d78143090e0f2c200805107a611bc1ab82fb000a1414283834500961db407783a9096d1db628383c90d2706ac37543578b260d5c39743d38b0a161c28682ff048e047c25384ad098e379c1e94357875e0144200848701ea0f241ab855d0b0a161c28682ff048e047a1e4c4010976131c32087f30c4e0f221d7ce630286164c1d7876d028a359470280050a960bfc1a2868f0d021a4c25d84870c9a17343f986570c82131c1f787b30a32151c272830d0d191ece3ea8e3b0f911a4e28286928edb1f6c3f587c30a3238ec2c2855d0fa10ebe0a1848710fe05146b280050a0a141c17f831d06860ebc25d83f3098e19043f9876d0ece37743b2476d816a19343d98120875f04641e580610fbe1f4c3b687a70f6e0a6c1d7487f8286164c24387db01ea1f0c71d87d117ce15743da858506220154286811f048e0fcc28287e88c8f12ec6f44645894e131a1e4c3a500a237821b0c3610cd6041c1e4464383e606540eb46258c4e19046da42478b9e1fcc3168641048d184e02781f317510ebe02a8195173d0a8e0278d1c828705242c9858f0e8a398c0a482a302860d5e2c983570a0a298471d8a78871f141439e41438292164c2c787451cc60a8c0a481430b26121c02b86131cc2121c2c9814905460e3c02b81191cca11a472183ae8c2712ec51b8a25143e0fcc6fe43af89761cfc1d283f3098e190c32286230b820ebc6e88d0a871f0a8c0a481430b26163c1c78abb111a299c05a829b0c250e3e2af838f05ea2ef21c7c1490546157c08c8e6500ae11bc5de81011af10a8e0a485930b1e1d1415185930a0a052439e43578a0a28d2155c0a91ad50a8e691855d0292050c2c9858f0b0e0ca41ab838f05462aec4468967016a0aac309ccdb14710a8e0a181490abe0b240a181490b0e0bfc309843700ae164c2c7862502160bf44a382a30dce191c1f98b77195a068c6304647956a27fc44446258b0a05240a185930b1e141c29c894702921b9c0a182a3076a041c0d546138b26163c4a386471cd90e3e1ab855d0b0e0ca42c28d230292050c2c9858f090e184c0598283054618943a281430292251c21b887f02120e3c1f98e3c8c4b12ec0a481430c4a2aac4468967080a00846874625888a05240a1887f0202189425b487f828605244a3887f0a0e14dc1f986e7076a041c5ae43578aba161c19485851a460d5a4ffc0b519b5184e2c2850d0292184c43fce3d0e89184e25d83f3098e190431389ff1bbe0dac309435782920d5a323c4bb090e101473784c70a9a1904445887f14f9189625d83ab0c4a2aac4468a7f140a1014337462580ae0ea21abc50d0976164c2c784870e8a38f41d283f3098e191c316862513fe0d5c1d74e3d80ae1cfa4ffce3d0ede01544ff4e6f8976121c20284c70c82190c3f984f11cd2222c3268a7c9cdb22146fbcaa7016a27961528cda928f12ec42c8a39144a279402b8df70cdd209602b80f981f20b7a151c947104a0a8c42c4947854a0aac4a34e6b814e37ca32ac54d0c65064e27281928bc719542f14d7f81720c240904d7382da2dca1bfc36d07e20dfa31bc0b9062635ca2e1c0b9062618dc0ae8d7e819f033c2e18d8687ff0ffc20883f9152d0ffe54183ff151137de1f98a36823702d467c811a9be30d9c1e44d7b87860d8a68fcd7b023d338e0fd807890ab034c68f8ce30f35112e1ac844b0edf0fc46f8476b9bee180a31ac6350806105444846358ed60fec3b74295852a0a7c1548854889718d42254e6986b2112a2f4c60f0bd1112e24084bd0895394602883a51ca1399e10589769ccb330419785869a9b0dbc2128cce8cf3124433c8d4c9cc703e417a82de9cc321d471d886a9cb701546fc4e51824237247284e5383f601da728c3f707a136be20483a51b5d3926237858480f7102403d4e43854a0a6c50f4e398b5601e23d9c0550f6535ee3fa8076884f146421387f7099107a610f81e8999b24fc0f886cc97cf0ca46bd46358c5a18d21dac3b518be333412b8be69c5f14dc2c2487f8fe61932437c87f1c7621ba70bc46908d60a1a6e0cdc10999384e1c583648f971f2c107894a9bff02d46ff42ef89ca384a167c2ef062e0b3a700c0ed0c9937961b7861296a70c5c2c4435786ae2d4a6f1c14905f6359a28ec0a90a9a0e42211c4230a3937661ce8dd90735370623485869977125c65d4dbd809e047a6c5c31d000936262498d8a90e321944408e3b10e1216e14f82a910b5347e06982050d9934061d28051023637241e84ce3841a081c3664cdb897a3622334c305016a))) (q (q (ReplayFast.packedGroup 6 0x180c412833b13060844219898c88530e0c693898e870705040a683831cc626021c1c3830dce10cc4c181411aba04ec3cf88b9003a19a21c1c6e70b2226320a0c49d10620e0c2658983091a10a44c68431099a133c3cf849b07de106c00e898f130e139c1b68d870c321fcc3138dcd117205042c886e68853386c1c1c383099a133c2348e2e8707261424e8831131a119c4c784290f3e103c6bb8dd31312260c273801d0b420e0a00dc01b090633e4326442b86da0ff4028842a81af038406b847894d703dc09d8a6a94e70db45e04a6f8be233d22c5c58b1b7129ae266846508d211ac4a383a094cf126c4f9c13b0999162e2ac8e2e817f02fc4f9426b827632da134c0550ed9099e14585d11b6d096e2ac858a84ab30740b18c0884a7094c1338a6704d209445f2425384aa094c637825b18a9094e129826b18b909565e38bcb04aa2f42533c26717c209645f7426784da099c12b8cd68ccf0024333802294c30a4c70e414f829e1272412c48d1abd015e41282f500ad28e625d840d1b6928d668d844c943f0cf41624947897e16123dac74b1bb211023a5c49f09361102393c7270416083c50247278f7608343da46b3845a010c17b81b08ccf2efc32d46618b1e247a308cccd03ea07fc4c5460f82ba252a2efcc8918ea068461b430f81ea02e4187812289e7052c6bb40038026000c033802289ab13541ad83a386a618442ef40ef8306037c01740e3897e3822059c98b131e251c45c4029828a0bec15e83510052150413e40299c0a152c3a582fb028a0af41a682ff06a207b425187b718b203e46b2831f0ab209f46f5831d0a1a1484014870f0e361ae437b83a301ea142c37083a7032a02cc6a58beb009a1db2059c6f70d721a2c02d804f170900a627280f9028a0d3417f835103da316451a83a30a160e9c0148231030e016c07180eb014e11c423a84b707ce040c1f786610a6621a4307866680530e9c11e85011b6601140148beb09e603bc053804d0166198443486310fe6048c35e86b3143e1ad2330c6ef0e4e1ccc1228b56874713940f68145035e08b411381130746016c28080ef096612d4053836f1b4e0f9c05983ef0a66197c33087f309e221a408e86c4946b1cd439486c70e0e091451286f1045a089c34b805b0db2013c0ae8b96944b0ba40ca8ca08fab10043ea474b85f6051415e834d06a21edc62c8d65063e0b7418e87590eaa1cac3648709144a12e423e86f3045a142434c87b30e9528b6146815d048a3202512c72b0e6e1c2438e819505d209146504a1f82aa0ba45fd43e980b60fa250ac4a30af1284600b81bf02bd28266258c6302de30da500cbc904b6319214ac331052a28ea4ffc41516d51ece2068ded19450a662ab82990c6d116666982c4848f10043d982470c8211624f9c13b14d1224e1288c78882301942088aa9082a2af2214c98d130a12742668d771a12224c23484cf1312260c2c283ef0852139c1ac850d130e1dbc1b68d9893cf15646f74947928e27cc4c0494792fa279c6b2894693e70b744f3c5930dcd251e71d897e8c8b03d4182811e8ab702f42ad864490ff0a2c19d4645856e0a1a22ec3291a711166090811f08ba1912177c6270fe60bba123c5cf048e18b422c83d4854701443f986270c260bfc2c5850d054521c66e182c490d311f4714444d88fe1132422c07d00651f6e0cc8a2c89530ff4254461b87e2186a3ecc5591a591f5620b8413158d1f4e1e0839c8fa31fc42ca88048f6f02bc22b47b38802184a1e9c05507a51a4e20b866b8152172232bc51b1bd5193e2ac8d810aea13dc160464380360a5c06846138c4e1fcc0288121023e117c69845b7816a0482148ce4310b20a444354423809e394a20ec20500ed104620887e7082e2aaa208c41308221fba20cc417080229ca1f2c3a708390f261d3842286c30e9c7064357878a0efc1f2430d8c22193a177c0510547376c22f83d4832703d41514143874e10646fa40f38b1e164c1ab8745028a0d5c0a1858f05ba359470280050a960bfc18e8343068a03cc3b987bb0fc61f6432680f50aae0a6c2e685c30cae17043cd830d05de3252079c005068a0d0c18e8d6505ba03cc0a283570286163c0c9840d08260d841e48a8e86c3142408c8361071e2a221b0c119071e0d8444a438f80b6340a0c9cd6505ba05141ab858f090e13141c7804f0326184c2db8a8f1586328a309c005063a0bfc6b284870f661fcc32084c709760f265378e3b14950e3e002831d1aca0b744f989fb1c7627b20c9c005063a0bfc6b282dd028a0d5c2c781930f66048405a88808327001418e82dd0a120d141a182ff1aca03cc0a283570b26163c26285cd0b9e1fcc2e085af1ade1904338819307920e3c2db8e3315110f266b282dd10e10e3e1b0801d192a01e44d581f313cd0d865358a09138a0a6c0f981951931064e1d3841906c237d454d8a150542143432140f3828a0d5c0a1858f090e0b746b28e05000a152c17f831d06860d1407987730f761ffc3f187d90c9a0a6c02a80f50aae173408d85c30cae00643cd8193061903ce08c8143000a0c7403083450686359416e814506ae163c24380f308022a5c4518a73142203d414d804f023601d45d440f38232050c002831d00c20d141a18d6505ba05141ab858f090e0e3c28480f3114629cc50889d30536184a079c005063a) (ReplayFast.packedGroup 6 0x34bc17784071b1602cc142830f09ca1b3471086e30dda018c0ae8055172a05e45c645a3885e13d669786b4885f0bbc14282c2861f0bbc14282c305de1b8c6c584071a5e02cc14286cd05121ad437886f5090e155c14c8e050bde152c33642cf885e0c3c4db8b53059e0c5c28c8061173510be026804f00aa1eac4e885191b1d04fe07b831f027e0b1a215c5a31359101e177828518b20b1a1d9c34300090dc6206867285df3594177436b85f62dc2177c28505920bbc37385910b260a141448c59133627742ae8d2317ce364469689b70b0e050430888c913a20b9417f80f51a910c863b5833a85df0a1436682891aca1b9c177884318b2267c4ef855d1a4616542c289bb1b22161c4f0851905ca233417f832913aa03d46cd898e85df0a146b280c305910ab602882ef1c71046e07a811a850b0ab41428196855b0ab462c82851a720c82191c48310610c8615682c50ff221c2156c6f1050a34e415689cb0dcd0ab6002828589ea0a1400082ad062e0c7c37a86b50dc638ec372428594de13d41428c5905890a1653786e709ea0c8c1598283050a276c2c8869f0642341c17f832b0b0a1ad42da83db06d602d41b8842d086610d44e689d31ca21eb2190c2ff07662764190832b0b0a10cc69689b5118e14344e089cf01ea02d4539842b07de19dc34a43b38dce0bfc20383ef132602a432a832b0b0a232c2868519086610bc46288c10766230a4c9c2ff133a0c841958585086634b44c988bb0a1a26544cc80f5016a29ca203c6e705fe133c264849914f226744ca8321065616146968993117614344cc80f5016a10ac2034a7985fe02a432a832b0b0a2304465850d0a3223141d985051185276e373899f108629e44ed848306420cac4dd8831119929e62da8d0706d60fbc190832b0b0a26ec46683db01ea396c4ea4a6f89ea294e37386f11397164c37a44f5857e1a7c144832305760ad415f84f50366119c731813b065d13d637086e7036613d44d3c5950de119c6172833a89eb13d46f585190de513d633889d1134e274c6f58559016e13dc4e5850509ea15d44e389bf092a10144e780a906b2320a338cdeb0a1a1b8c6f58521016e272c28286709397152c37889bd0972371a4dec5510ddd19c62ac86e70c9e13d4338898d931a0fe46ca498d93860fcc4de4671892a11ec4c689c30ce227024c6c49508f602dc4c689cb139219c605486711aae29824c6c76f0c56189c2e08641019a26ac263c4bb098d1896312876e880f052c3d043238512101c15d82b5057e263426281410dc61b8434f86e705fe294c1968deb0646146c35a86e505ca03d441882671a82029c22b89d91a8a084434a4a53816e116c19683230dca33d42fa8d151bba1ad24c6c40705761b9c15f82b505fe0a2436f898d133626a441f80b713560cb419188c9136e03d43268d410b9a116c53749ab814e02a422b89d6931b1b9c2ca8deb0646146c42089b9135626744c684891aa620c4053845713b1101e2038141131e13142c986e71a5e02ca203c40714a60c7437385930de1294e4cf8a53063a1b9a529c9df0b2a0ca4196832313c226b446689bb198202e42aa8d2119e633d2203c9f1080e1b9a4f8c58d068635da203c33118b2101a4c6c32d1195194e00983790046194c268498b8a72142a3cfc38b0f3d262609583e987d201821dec63f09a10d761de804a801f003c1ae40d981b200ba4c2c16909c2005c4f845e9871a17a4018498393062fcc0d68c12930706940d18bfa930326045a5819b169126060d4819f17e5009e01380ea8193032445ccd7d067520c618280f5106117a665e8362876722e422640e9815e125c07440eb894603aa0ecc36d07fa0f52024cc590e3602ec6a88983015e1c640248d9708fa12e438885950b260ecc28685830176127409a8d691306029c1d0804d1b2e0bfc38f87130dee1c7438689e709ea1b442a581f502ba113c2f481d88767164c6f5871e80932604024871681d70afc075404986e6260c057813501ee26142ca859313120bf4283811314a600f402483b31495262609a8cf71ad212744c080bb0e3e1bdc386870f0e3a1b84251855913ce0dc40ca86d108f2057457a49859b2e0c7c38849839c8e1c4424e813501ee043c4c0813501760e844c1806500bd260e4c289831312164c3e74989826a03dc05d83a11b6201f46f98cd1128d261662c871a9307127405d813513020e8402f84a112f9260662c8d970e360c7c38885930e3e15642ca8d2d0e3925f609a80bb074203dc2518d3301ca0afc422810e877711140e183bb06c922e631886270edd007e100801e884722e43fa84228327064c2068dec91730c2c6de48558676344c69f4831853a0a9e0548d40803702d4153801a8b6316c4305457b893e15ea3fcc14d1aed17960b28b92807717742f287f909a600ea3cfc1850a0119ee6598c91038e2eda334c135074118660af867b09d91686471835911d1039e072818301cd080e42a86e70406259c10487948407080410187ee893b0cb46cb442981ee1afa1c1c0f700b90b665fa8c0f03462d320a3c0bd01760cba0a0c98b05b220c40a3814085b3262c24e8141027610a41c1898f12fa1b9c45c897f0612168416c8d551312152c31945a1865e34e224ec141027622e405a814b0f3e10a4373897d053a348c4c083051a420b942e687f30b82)) (q (ReplayFast.packedGroup 6 0x29ac13580f70276119423583a11ada017a010c14100410f2e219850a8043008437a41418b221bcc0a080b3084e1bb20a0c591016605041e589c519fa142a1e5c0b308661ba20a0c3cb0b2202cc62c84c507aa0fe402980510282232c4048cd9198233bc00e88bd0aaa22fc45d8c95016e383c67a43f98ef2398c3d487a10f4a336471d87a287ab0db42458591016631641ea87ad0ec21de473187a10f4a20c469f86950b9e1244316840687ab122c2c883d508561cac465855707f235fa215c3d509161ad41fe836d0166316421585cf0c5a36bc1e884ad1bf211a42aa8d59095202d441c442b9afe1b8a1eac3fd06da02cc62c84c51a4633646e781410a1a0f5431785d30b66338c00e88090c8a20da203c0b3099235641f78d470f4d0fe605c84a880430fe40598c591a720bfc0108c870aa2152c37384070d3e1bbc31986e0880f02cc24d89f30d690df623f835907e20db41be43f99a4e02ca1e9c39308810ebe605817b17e10bc60a48350854330846b08c2683eb1fd44ff40b383ea1b9c17d81f505e2111c05982a1075e1b9c16e8d2f1b16359437884b908fa008428283511ace08cc36683d3080e0fe440488c306e21de2203c1f50dce362c36f43f982ba0fe43b08297180d0fe60ae87b3180e0a5c41c43d3934225fc45e8835134a368c3d140b383ea1b9c6b286e303ea1b9c6c58d2f0de20bc41d78029016600a425c847d09ea008437a83d30a0a265c6f187b30f410f4e16e80210a0a38ec4d88de30f661e921d7c1f50dce359437883af0b1e0f4c1fc802913590fe637882f103ea1b9c1d783d3080e05141fc44078b1e34bc01488cc87a707d437382dd1a5e3594178844700420a841e988bb117a22fc4048245051e30821e9c6f103ea1b9c1788407000a0bfc16e8d65134220d407a8e0507a62642203c1f505e2111c15083af0dce1bc41fcc2dd0dca381417d854b0172001417f80f51bba09e42e5841709e221a405381170a1601141b587a0875f1bc417881f507f2278437382dd137234bc4658d65075e1caa1fcc6e7005234bc46582dd137203d400282ff108238144ce83d38a9632120fac1f50de2272c20380210aee1bc417884070a32146c2ac80211a52152c36f86e10dda1ba41fc855908fa172433583d3014e1a7c4be86b4880f1bc42c98deb0de90cf61478c2485e30cf41788a531a5e362c05986f51a5e35943788021090e14146f186b50dc61bac343840589761eca1d7ce3b13390cf637880210ab237ac28689bd1a2228546c0883d093e270419e89d90a0a34b44e4842f086a273a19ec9bd0b2a0cf21c3ce370c550cf670286e6862700741b6805307fa01e46c283d485a30a4c15bc8b910490ac6645817918f50a1663e8bab038e326a09fc15d01a731c463e82d118f1008609f8021057a1b9c14280d318b207d64d386f281a737ac2ac8d2d056e0af436685351cc6156466086e71a720cbc0a386690dbe1b8c2e3805f03ea057463c8c35010e2ce2010c13f1bd6008429a8285027e37ac06980210ade156469c8e350dce0ac46aa833d08560b046c88283050a1b3432e813f0ade15cc2ac85010a16114c6fd85211b4e13a45898af1161a2bec2ca82591c610ac629a843880430a1409f80d31bd634e42ac86cd05120c4c19e84371a460ac46c886e70dbe0e1c20285231a5a101c2ba847b092a008441f883b101210bc1e9402189d210bc1d783d31182231c45d88c300420bba202c387027e10dc15886e71b22348c189828501a634e417f8289087210144cd89ab138626dc464848d01ea3502202c2850d9a0a242ca89c51196273401080b5097610146874387850a04fc21b82b10dce034c6c88d230ab214141c3857508f6125421c84e90b2a1bca274c99b136e232441889d6887334ac41f43878a0a0e1a21bc285027e0b0469b80d3080e381221ac4bb0c490ebe4628987138e0ebc4d9442f931a26fc20289c6885737ac69c834103ba14e411d44078512152c37889bd0d3e1b8415586b486270a1409f80d31a72156424f85750aa237ec19e831306821b9c16089bd1a46364437286b50d3e20c4370433d86520c741604313850a04fc2ac849f0aea0c4c069833d070f04fc2a8854b050a034c14486f30de21a7c37086ef0b2a0aac3738d370d690cf62ac849f0aea15443788d2d137a141436f869f0dc21bac37680b101520fcc5ea8bdd036a2f62189cdeb0d9a0c4c21b853d005e192a189c559093e15d42a88d3906260ecc19e850b078a02c408b4313893e1b3416083290476192c1c3855905620ca414186e70cba10aa069cdeb1a721564366849b08ce36e41a186e7080e10cc67e84350626090c069856f05820a0c3258387085711e45888af102d22bda203cdb91bd6101c29d8500880f119c6dc8da91a720d0c6f582c10652101c11d864a880f10e429e80370c950c4e24d8d430ae90c3e2d8833a85df02a451a42cf891202dc32142998aa2160209fc42f1b1610ac20382850d9a0c3c4ef84e913ba0bbc4d4842f0282057409f88c905320c4c2fa8d15059d04fe14282ef027e10ba275c63719e6328a215c42f061e101c17782850d9a0a2437a858f0ac2362c69782dd0166168c275842b0b8626e2275c5a3085e34bc17784071b1602cc16e830f0dea158414286cd09d60a2430889a3135e170e07a85c28c23168c21780050682) (ReplayFast.packedGroup 6 0x59c26d85d50bba18ec3128240804b008c57d85b115fe189456f8ae30026000c0118afb0a8a16c457f81850382001c0ac819906b609041a38aeb09b617642d28363160600941b98500804b001c25984b108da11c4012817501860eac0a9843d026607741f643638a8a1e7a1adc0230c222bea1a3c5c715bd000e56f8b0700060dec1b18b0480072c1c56f800702fa136c2ed863f09ae0d1c582800307162c221a3c34715be008c57d815900e61862001cb07068e019456f800702fa136c2ec85a500462bec0e0844508da119429e835b15c6000c570837908820da41ce435b80462bec29e8b07068e01940e0846d08ca0f7471f87d3087d0d1e56f800702fa136c2ec85a50b52008c57d81c102b206641ad8b0507862c241de853d15be0dcc1a38ae108760eac020803915c6023470a443b86e6184422043c395be001c26b817d09b617642d285db0c7e0d6c58283630717137c29284ee86b70dec1de402395be0d6c5828075000e05dc26d85d90b4a111457a801500460dcc1bb836716050d6e56f800702ee136c2eb85e106b60dcc1b18b07071614ec58385b109b22bfa1adcadf000e05dc26d85d90b4a0d6c5708071077b008c00a8af486b72b7c0bb800709b617642d285e515c60704041835b160e0de41c5853b1c7d0e2e56f85c916110de60ac819907850d6e0bb800709b617642d285db0c7e17542ee84d715ea0054270835b004607f427741c195be0de41de81c1160e0d8c56f837903822c1c26b8afb000e05dc26d85db0c7e14b427784e115e9070657d800702ee136c2ea85dd0bea0e2c0e08b08871705dc00384db0bb216942f28ae3077a18540ac81990a760f7457a8015004601940388aeb15c2041c573838b08760f0e1d583c302ea2c0a1c5c5b115fe0e2c581800f0c6e2c2a2fac37315f60ef4003817709b6175c2f085b115fe1724584853b09b313f42af856f15fa136458545c9800e05dc26d85d50bba07060e08af48a0314fc28041c1838235ca1dec46509910de656f85b115fe0ef40b08185160e2bd400a800709b617642d2815908de119426481af15c20d8c2e4802286c711141b9837906c62c0a1decadf077a17d226dc159033216c457f815709b6135c5858637160d18ee0d981df16122dcc57a45f582b2171c34285f50c3306bc57045f588de17262e485868b8f059c57a43bd88ca0ef21a3c4450be9096622281ad81b602c2077c0ef15d506a60458aea82b30d1c0d684db035216c457f846f0b0a161c0ee8afd04b2171c29c823b02c206140ac8b070bae158c2f084d880130de40044347835a152c0d485b115fe0d1c2c043bd899a028426441ad8b622bfc585857f1602171c0d4844508ca18dc2a98b070abe135c01081ad15c217ac581863b077a119c26483490a860f14121823f131605840c181b316122b7c57a84df0a4a005430c43bd835216c457f83bd0c4b0d2457543bd8352171c2d88aff161618dc58384450aa6157c2bf8b01004206b457085eb160618ec1de81831c4a090a1decb03160e135c236846515be0e740be83790c4a05645218a330bb616541de46258c4a2c0231dc065013202040488b0515c62b7c295817d0ca518de222856f0aa5170e06f8aea83532bec01081a915c2170c58081a7004118961288afc8c2f14e4290461181422baa01ac46d08ca00d40178093072d17d61b9837906f62c0c6bd8b048bcb004c03580228b87042c57545b18b8616c22e9c08f15d50d8e1e083628b93019c0388ae315d6152457d45c7801a002c5738ae1020e2baa2e1c24b15f910ee21d83f5160916c6144846f08e20a1c57e8af504eb09d4386451389c62d8c2f185128b47111425b457788fe358a2aac29d053e22b2187c30f19c515260ed81290116016a1e8cdcf065d067e1e885491896067c62045498352068c64c42d993020b6226ac53d1c7d002600484d482eb00440ba437d897a0df2065c48d01950dc625d837089b309642a440ef813603ba123c051048d10be03e805a801f136400740cf891a033a158c6791aed05fe0c680df031d05d626e86170cb505ae0ba842f141205ac0b88c5082eb05fc158817502f631fa0bfcc37186605fc61d442f82c605a4217451787e61ffa140c2810ee222ac207889a8377145c60681bb1801145e0e081b51829047e02a830b023d07d6240844309820db40fa40cb87fa032a245c557016e18ea242c4850ede189c2454515832a2e1227accb1193a069c62344e9860a134e07a80510641131e1fb84b9860a03d4028803f040a347a254c0f5016a3402131c49f0576380a12bc0f51bfd093e12b8263049e0964500448b8c82114a23dc5e5173d04f66298cb90336327a013c13d004d114e1f984c6888f126c6ac432b865634e212bc263165e093412b8c64887314542698516886f0a946e340b3816a02ca1e8cb6f16b2066c5b2437f86da0d641d2837f1b1a0f420b6cb2502da30e221ac15518a5009e05d8026817f0c9c05f42ef803a0bba217c165198910ae01680ea880f077c11f43f9817619a21eac01d091602d46ea856502810bbe14e82ee84d70a740548d0a83eb18ec3188e68828301441fe836d016a37144124123816a013c0fa81228167123400e8dd4804302cc01086e71b1634940a68469099e38bc2c2850b08361482010c0b3004235740a584310a150086059802113e6)))) (q (q (q (ReplayFast.packedGroup 6 0x16760b38b348af701b45d541798126063a0b7c17902c605bc6354179987205e464842f185760bc210acc2f181208545c5426d87520e8a0dcc1b9174206d45cc41b9837209b203ac075167e01bc58c406b80d62e2a2bbc4810761057e271815e8863052c218457588de0e8a26ecd050ae9035606c802f01aa0d421a9c12902a501ae0358b1e861b1fbc5588abf081a36e455e4181861a2c940c08c6a861b05e40bb8b4082db05b40bb8163165901063dd840d142d004626e801106a60c34020407580ea01ac5da43a381fe12da00ac4dd0022059c00a837707462c8a29fc4a3085e15645f143d38a7e0f4a29bc5370a15145e0498bba88e3145c3fd403b8076175432d43fb88e20fea27cc85b0c3d10ee01584f9031d0836106843b157a083c4b2420d900208343f6454f902e102440a45458a8a153c02780550fd515163c1890b00a62342170c92105c224aa1c8c0a909060e4229dc1dd036114be40b881b06b22052292cb831211144e5ba8c5f034632aa288cc6d16fe068c65a44f5927e1e640fe897689df30c40e48c1289bf140c00a84e30392057e0af85e30a210e1e22583870edd136e0ca8268870b0e1427e44d98b22207a26ac59111010e962c88a2e823f047c02a83a50b9d064e2c88864826712ec0c9408d811a135202bc1a700ad001e0038132854f120c153448b891e122a254c3f7095112be26b898487fb12d44c4401b860a006a059c3fd016511c614f82a9101911261e681d50a250e9631683a50891099e184826688db0c1423144659b921dba231cd9d053a1742224c3f11b7510ee1088e6687ff282c536815d12d90dfe23f83f106fd0fee477829d10410f566748c6902d2323a1e1c5a111c90c9660481c718250b861ac891a81f70c9407d82e0841b08441068798877b183c51043af87fe2a7c1ff8a8707fe0fec54a43ad82c631a21c0c3f708122b1203cc415091a0074028807901650766028836d07fa37e203cc525082a0db40ec862b0c5e18742d983810a5a01e2038c07118350e2e09d84ce86f30ff41ea4275849609d21b9c14d1c350d9e251849f00610d8e0d581b10dc10d6e0d581b10d990d3665581c7175d0a6e14d816302ce0d6a0d0cc1717fe066c60f419d89ea06740d0834c833b067463441a78a0e069a1aac46306a9069e17d81a686bf00542708e4086b72cd40d08b30834f069c6f1419d89ea0674627434d9962066c66341a7846e00840d3834787660cfa0d3c3b30042069c11b8346834f08dc0d081a70766303a1a3cbf5033a2fca19fcbfb1826066c60e42cd897a15da150c2a118be32ac0cd8cc285430a8464c81a718810a860d0819d18950a6e14d8c77033631f214dc1a7034231c2136c1bf18ed07be0aa81ee84b315642bd41c183820ebc60341c1838230a40b28bfc838305a40b88bf882b71fdc266415782b60cfc0ab8227035a1b420dbcd7718b202c20d6c2a1035a308c12e8bf6835b092c1248bfa835335d451c417582ea1e6c205879682eb105c206896e82b7055c17b834c82b303dc0d7811282af0d040024085810a252a071c46f01c504ce26b817d02ad02ae0558a03142e164450c40ef8e0e1bf42ca8708815b04b423c40ab815628142c98a1a8157163c2ca8a06814b156c394401380262cb204ec2a51cb902164a9824512b5004e0098c9080730b3466a4037838e073c6494035836200960d5802080470b5c2fb8602802705f461c400f8a520ce4395888d05362afa006c16f0025000e57784450b622bfc001800d035a2b9a006caeb001e2b8c0068023160e135c00185b115fe037c012818301360d2401b837315ea05a4270801709b617542ed85dd0c7e057c27781b30a460902012c00f15c600340118b0715f605e426d85d50bba2bd4009c4e11421003e0078b0b001a008c583800302b216c457f8013004a2bac06f803515f605e426d85db0c7e00c41b98af50a5a010201ac5b115fe000c06f81590026008c583819908ca060c1a48037006a0dcc570803903be2c2457a81690a4a16ea01cc05f095e0902012c5b115fe000c00680ef00462c1c57d81790072136a009c08700fa15fc0d8400f804a05640cc800d00462c1c26b826d02b6176430a8003002600e4581800f06ea2c1404e8aea8073021457a4013804a004c001402582b206640068023160e135c136815b000616c457f803916062bd40428183004902160118b070006176c31f844515f60d9c1b9838d008214bc5824025800616c40128afe8083135c0b484e109dd00e60ac8199001a008c58384d704da056c2eb85b9089202ac0528afc8047000c0ac81990b622bfc2228189036e2c0c00884dd004600e4573863716161124136815b0bb218542ce800f06e600dc06180ac8073000c22285b1035a2bfa012c5c3005d008e0018023088a06dc5818aeb0b622bfc0ac800304b22b9c57080650022066404e809b010a2c140d88ae3075a15fc01c8b0b0082169c1af40238ba6000a009c09b15d5000e0128b0515be000c571806d0026001c0118373068e2f3c26d402382b200945828adf00062b8c03680130332008c58183770b8e199a011c44506cd000e0118afb03522b7c001802315f62bd40b38133000e136c2ea85dd0c7616c457f81850a820902099c02315f616c43128afe804b008c57d85b115fe000c0c28adf000e1514012808d15ea) (ReplayFast.packedGroup 6 0x1341cc8581058a341407c8c5701b21cac38e875d0e6e2d8436441638a0a0054711803481b3036408ac5270a62332a06cccc70a5233aa00ac017002a08d4118821d0229005600b8015044e03640108589005f0d141a44015802a00bc08a40d9802a00bc0d7823f01b2012c1df83c51a5e0fa206cc015005e06bc11f8163078a162400b816101b1058e01781af0a1503661a280d8822b13bc0e24015822a0052074c00919d100562d8801481b330c46048c1301b230b200ac1eb002e085c010821b005e0cb42c28473002a058c1a481530b0203a428583b907820fb4678843e81d311dc0c3818501d2154a0b1c51107d62d74293805900d20d240a9802d0faa1d6202cc7ef100a164c4004015842e00541e2804a802b392410b858508d211cc1f581bd006e0e5c00a83a3077e0ea200ac217037a161423b84691c9206cc02c83ab0ca2040c0738031186230245fd8c2d163e0054615405987ea30b201bc187073213f2017c0170466087c2a1802f006e016412d854907fa044a02cc45104c100de00b821f046600dc14d402f802e08ac0204017805e016401a81cd002e07940e98162802f07340d38016839b01640178017040207940b181b9039a0c7c02d419b95e62c3c0cd800284030164712803483cb005c02c8165863a079202cc02f002e016411b822109de058e49f89410b1e37ac4a1414398ce32bc0d18b7880b300bc02c85a9002d0366281852708922e2a02cc017045e00841118543005e13bc49f879100b22d742068413080224ec49c81431279016611780418a0a012a017c31b006a05b412a831b02da05bc02c802f0082089406c8af902c62bca020c4ff02dd00be00b831b006a05b40b7802f00b20d2c0b284ff044a0c7c294842f03721eec10080210a120f4c0208284805f145c017434993062d4218dcdeb063505966498c6d02ca337a1a1caf915e6059458a431b802e0d2402c84fe84ab023c12a8bfa80b3016400b402f83ce079418d8845005e01741c48e27096a05141bb835080b3141428381a700b2012c01a40598a820d2200bc059002e37ac0b84017802e01640b78deb09fd0c9e0dc81e7038908960b7816d161e31f462680d90ba1074e0dc807f03a5016602c8deb064e1b5a02cc01700b208940dc829b9bd6098638386fd0b261c2a0e4cc7d193607246654059802e079c130835b0536016404185050a0e00840ce834315810a6e00b82611c4a0d6a142ccc7075a323a0b7c16f18fa2f34664416d8b3a05b463e4261802e079c112c5050a0e00840d5822500fa012a112c59d053630e200bc017044a098422881c484c3098414283439bd60c9e36c85930db90a162a08225002e004c04385070471098600b82250a82141c11c80870026114449b4225802e04560ed858881bf045407b8152802f00dc00b80df038b37ac05540df8d9e150400985070b7608e200bc01701be06062d881718b6605c42c8859512f105c64bb859312f5037e06f81710b85037e0f580df02e3005c0af41698ade160206fc1710026098406f8153064e0b020afc5b109fd005e01b85230a82150c112801717322ee45c88bb5176e138c26b816902be1a1436c8593080210e431e84ec82bf25940e28794802f08942a185410a4600dc0c082850d0a005c6498ced18da33ac2578413081214144b640178a4600dc1a18c8f1962005c0af43438a460f341a1897306c235c44b6840912d50d0e1e68593082610e432c85990b3613445b18c90850b148c01b89650f2a07146478cb1002e33ac0afc50302bd0716206840112c20f944b1406d80da2c7a0c0c2250a82004c0b8826101be364c0a9406b868601aa0bec181189a2cd40be8cc880eb01d40e28b3484270a1458f4069842601a2036cb8b00da30b22b5c08f06a107162bd8cc680d701ac60e417382e6159461340738ad607145b38073196115ae670807316f115a60e38b66850b2d440338b8a8427084c5bd80671769084e039806d168906fe5da81c7196100360df8213001906e60dc8284806715a42b6803281b315ac2b980d90067369401945d182ca058c661459d82da167462645a98b52001418e823c8b932c7c5a880731859171e5fd8c0902ca309a2e1c0130b77026c13045b996be2cb40398c8e869305c41a482608b67259c4b2858f12d116c66f581dd1a7116a62d4800489bb1d2c26e87b48083010450645a9868a055a2d3c7bd0b1e1ee21bbc0db02210dd659981c5167505ee1ba837682e305ec0b88cdd02ca31aa034cb3f162e01a458c437786f62cf20e5c1cb0b4d0dd61ba837716810d361a68c8889c307542708069176e05a45c844e196b605a45be4325864a2e2a130cbfb181205a461741d180062b940e38af8800f30bc58f8c0909c2001a0e5c1cb173207145d041cb83a2072c63b424d849631541268bca8497092c1308be08b4f2ecc64681c7195d16966218c39038e2e420b8c17b02e205a462f44ef806e11460e6854903a505ce5a88bfb02cf138426b84ed1c9e1142009c01302ce05a40b98b24800f135c0be8bdf000d059e6358b4102ce32420e9c4ef181107360e981cd1926071465a41d3995e33940e48c8c82f7324461c817b191107360e981cd18ed07565af80691731073e6478b2d00da2e6201bc037192631dc0e78b98806f075401b81c91771075665a81d5174116860a282bd06a1)) (q (ReplayFast.packedGroup 6 0x1a62023c44107ae13ec055801103a2072c1098583070a049c0a98be9028d00ee1148d43074e340c20f858109fa15446f84033802e0034000851f0b6208740ef81dd042e00442c3802108d211cc2ae8143006600ec5ae806903aa060c289833304ee1064532403b887a10fc1e0839d03062d5c289827316d100ce0a181850a260ccc3a387450b1e1d0a017c5591a7215b405640178066005a015c08f008d005e000800d006a01640158017007603540c7802f085e03dc25f8b0f0e121a640fd87448077000400b8521006a00ac006805900760f8c02e84fd015601ac21780f7097e2be458781b5000501ae1f0818b00d601b42ba858680db0f8c2c1812d06a6379407085eb01e101ae6048c1d036a304a02ec4fb02d2062c2178031026a2bb429f403b802e003403540178056000428f803b002e07842c3805d0706038a00bc18d00b20354006806d03c60044196801702fe054a036cdab057e142c0a98199185a30745c5806f042900ee000851f0056003401a80591a86066401d81e10b0e11dc237805d04da29a201dc16103c60cb401d84fb002201d40168153002f30b400b8c1c80770d941fa8c8f19ce31a45da803b196100ae01a8059005601b406a818f00fa00be0dc87088057000401a80590a3e01b406a818f0056023c0178c2c80db045c0004059806a0f14006800100b210f471f851f00d706e40774059800200d41e28093031e010c6a1402f84322b3456983f115b5004602c80110b1e1f42008c7ed0b22200a006c06b001a362c0028341068a004411e85c702ad0046006800505ba0d141a08d2f00d6362c0008227004200bc0de806d022a0644217812913160eac00881d10ca2040c07f4011868a02243838c2f185a30245fd8c2b08260042094c3c513150456036800d044e0004697806b1b16350c30b838f09f903fe6098b710fb60654518406d801a01ac00280010b060d04131806d032209f401840118a560042036cd2f1b1601ac017800d044e00141a0850b078a06f40e18345030e00a402d80b101fe0d342d2824b00da1a2a07fc05b068a01b4344402f801a089c010802f000903060df8c8e80d70034035822d165101ae0068005068a08b406f40338a12008401a819b077e0e8c19f400d801a1424010819b035619441a380ff06a100360358033000200345e280d50252362c6978d650e5605bc0dd879b12f625dc4b788b5090e1012006c1610252362c1988d2f018206340c783b3006a10bc006804a8183000400285831b1634bc6b2803309fa148406082b9022903060008d8b0a4200cc27e80050b0601ac0948d2f1aca062c1ca802d00b60dbc1f384b10182369a094c03300d6362c0008129178a03540b78005037625ec18f8317063222d44ae872b037201345b0894c825304a46c5818d031e05841988d2f076600d4285842f001904a600086b31a8504562c680c11bc900ce0358d8b0002156468c8129022a00cc13e80d502de25044bb882d12ba25bc3cd8489026634d445a40338ab215f42908d2f006615bc71a4033893e0dbc2bc855100b600cc66741158252156415d8263022a062a094c06b00020bc408b80d502de34644ae827d105a25dc69c8d2f1aca0bfc45a872b129a0a3c6a78149014e0daa08bcd43008600d2035cd8b0002045c0948179078a01ac0b7835a801b06640064179800205e471f81291b16045c0358188825304a40bc80011b16045c035843d08820f5c0c6858d0926063c1c685a308aa040c01a41798002362c29080011b16045c03583dd02f205bc0dc81bb928625042c7893e82f3063c049803480d713fc27e852107260f74212800500d606e404441179b1600042908179022e00041ee8d8b031305bc0b24179822e0aec0c641179b16000429083dd022e14041c9816d02cb06e43674117822e1564131844102530f1401a41178002362c2908425083e15f46a182bb166d04562d08030822315242e4407380e60dd2074cb5f0ad22d12006c00d185e14b460e40d581aa14c42958cc881ab331c2968ce880670f4c1f384b10b02035401940df8692008206ccb3303462c92041c3ab078e0f146738b3f01d2073a006cc2f171630740068c08802f01bc5c5401581be045a007cb7d16f60b542068adc8003005c00a8035001e000404180d903120c9a023c0470069036615d856b0315020e27b81790a8d00060078015022a05940a481c5000206ec0884001802e005401a800f01b201f40c78083038a04540a483510002161423484730b0213f41cc8d0516e103660e28115002a059406c4047808e04a20e2c115034e003a0ddc1bb039104560078015006a04540c4c07f006a058e02181288257141c094c33f004104560dc81e704c1003e6f5800e822300d41e285090042067408a8708801f005400781651a5e016c00a800f02ca058c06cc1b90e121c2c2c7870680d701ac0c540898b4e1eea007c1631c92005401a83270b121614239800f0ca20d5c095805c801f058c2c284731b9e162400a8327002e003c0c6818f01b2017408884b5011200b41624111831e0634162817f06ed036609581290222036c162400f82c6373c2c48015064e005c27e80d9031200b41a98c271862003c60e40d982c6005401a83271c92005c0b0818b01b210f41ec83a3186230246098c1d163e14a426f40d98b0a13f423984691b9e) (ReplayFast.packedGroup 6 0x33f4171855905ea37ac69c84570a1a0bfc01b8075150628fc1918ac480eb02d469c82ff1bd614342ac821100a20a8c1568dcb0c0618c432f84ad094a0cec6d08463018a031c2a5844f148100de48a88e3122e0a7424180a90676180c30286070c12189c27885c10cc603346d0845f0a9600dc1e7405f802601b4171805f0b2201bc17a803100ea01e456c8a990646294203ac211124e2414029803b11b6336447d405f802601b467e859112360bd45458a4700620c8c56540318b6a35dc24881010212168c1db8454802727cc23580f7027604c4097803100da08442918013003a2c6c17e802c802727cc23580f7027604c417f812f009a126c1c5841b07de00c41088cfd05c613e419d86090b5e01dc01e805f017e0b14009406d99fa0164282806d1556243c0378ab702820de40598289157e139424d8dbe80df33f420d83a7099e16d40858df080db141402c8cfd00da36e424d84670ab2106c0848075016a01fc0398a4f053a20942de85c10fe6181c69f806f152d01fe6dc83ef0ab2291456382a30c0601bc22b806880eb33f403a891880e7050469e80b280db141402c8cfd05c60bd417e8021040a01cc03a80b500da1cac0cb82ff056e0a741548a5880eb0bf4010820505ea0b8c481803b0e5633646e788d9047e14340ca8313181e000c49281011ad901ce5228919151201c607a846c80df0b8c1798d2300421cac102830910fd01b605a830905a101a6034891880d7241c5568aa5154e28cc05a854d086e0a9405484a71a1603b46ff4069948a2b241918a8880cf02a414e80c880bb22e41354059871627cc07b867e80a707f42878312808f033c2cf84610acd010666c854480770a4c05b8301056d00e6029830e806f129422740338906356a018c13b099600c2017c0f504cd00b60ed823e801b0034490402b95720a9451b4017852228ea00ac911054a2382009c01303b62c745a780671711004e58e8071169d00463f886950a9a1f0a007cd130b6d003649382e11b59002e247851c801329345238daf14a1001e1a280048003001c004800100160102000c001000e14e40068009011e04aa006c009001a01fc00080070a72058a006c001000e146c29c853502fa059400080070a720024006808f02c5003629a8539031d002e28380068013001c00085390069001e003800d0016002427f817102de004c0d7809104850026015800f001a001c00580111a721564000857d093e005c2908015025a369c0b483430011005600a81b90e4e089200bc001001a001c0058011001e005c2af851f00120a141128203041a14c4284847104160c3200bc3c51c7e10f41e9851f02da0052007c00d000e002c008800f002d00ae00680070016004400bc16f001100560dc8941127e165449b400f801a001c005800f002306bc2d8823a801f0004003800b001a003c6a18009005605b2007c0430017001c0068001006a002c12082430302147c0af85b103be142421e801109c20f52005c00d000e00d400584ff0b8605c2005c035000e003400780870016021c003800d0b6208ec28480010afa148424f82991a99003e01a8007001a003c2e18008801f001c00680350b6234e42ac80010afa148424f8beb06de12c425a858108f20b7c2a881471c15002e00980098dae1b6c2ca86d8800f00340008017000e06bc0048081080d0026000800d002e001c00581af0012061c04881bd047e07742c3846908ee11bc239839700960efc32883a30206039c01840098002003400b8007001606bc00481bd047e06cc28f85b103ba00442c3846908e600dc1cf850b05b6020c1d7805d0071002600b8007012a003c1d583c70012005c003821d001e0efc04a8001030a185c5f6847508e60a1c6048bfb184e09d4611400f800206bc4c5400b835e02641e2843d0a3e08fa003c01702c200340008033005e002c007823f033214240468007030600546168c2f181214ac0b94015801a000411f85090a9204942c3846f097d001e11f819900b234e42a4855f185a30bc5fd852b000d003e00b82290042002c0458348801700bc019801702c20034005823f033214240168015030600ec0558011069a19ec06085a50aca07542958167001e2b5201dc3671b7d00560168033002e0034005823f0a1200bc000819100d2004469c82bf056a00542c08d050ae219f401d8e591caa0cba01dcd390ab2054c07e81270d1207440608479096e0f7c1fa402d8066005c006800b047e14240178001088210f41eb803b030600b412c80ab03a2005425b80fd064900ee0008033002e0034005823f0a1210f41ed83d7005e064401d80ab0022072c0e882130b06035c61e8152807714242ac84dd0f6a115c1b4400b802e08a4010800b01360d22005c033001a011c055803b002e08a40108065005e058433d80c10a5603a42d280d909ae002c0d1837b06be31da02ec52b073605ec5558acf0b262b32023c033007634e4051802f001a04dc0c882b501f20cba01dc02f002e027c05082290a160eac1e08009971630bc6098c09163e30ac0e38008805f00cc00b800d0002061c30b803b07ba011c0178059815600442dc811100e500be0198017008e000430b803b07c634e42a48581022612cc0174047802e00ec114808b01bd00ee00b80010066185c0c3800d007608fc2848047001a01a434b86910b2a))) (q (q (ReplayFast.packedGroup 6 0x540a58c450b8a133c0ad83ef0a1a005c2c888a9112e00dc4524017915a22544538067114500563b985910ee9003662c8d5d0d01002e00482fd0026003401882fd0042081417a801314d63164171800b003e00fc00a801701ea00ac133802d081e1644211887319b2214a016c8950e56102466c842310a100ae0c98866803f227c2c8889c80170bf4010820505ea004c5358c5905c6126421084c900160fbc00a8017060a014445285911145005e26a8882802b1364410400d80120bf401082f5002629ac62c82e3084e10cc2c58205001600fc0068015002e102400f88a1097221f200fc409007e081423f835900560c1407a805100b2347c1338423003e0134436884b03d2209a015c88310f600762a683b0802f21dc182802a802b217c2638856801b208440c881b0a9e14bc406854d0aed002e44f885d102e226443c829f09d1002617e80130012005c01882e300260bd417e8021002a0074535800b001a00b40a585c502b614340198039040e16440388a9c807301a454d806115ad00ce05a89e5064600cc545402d80be1a52006c01d14d600b469f85cf0c5a00340a585c502b6143401c8591148e1dbc528403980d21dbc527400d8f9a081c01d400b802a004c535800b12561644494400b802629ac17e8021002a0b8c17a801d008202a42418c5907f600e40a585c5099e37040ad83ef05fe143400586050b7e18a419d80cd040e117c6868924801712f431184f10016003201cc0390f190106477859111d9007653587490082011c1038d4500ed005617a801314d635742138695008e162c2418443003a005402fc03300bd00563e787c90f8a1f041b680f5002a047c3df8cd90f5d0076221878f0f121e143be854d001613041b6844b0c62122c2868dcf0efd005e00482fd00420bd40098a6b05c6311424c84330d2a132400b8207003a00ee34a8017007216443e780710fc900e62c8878e80130bf401082f500260b8c03f8009006336e400ec5371bd500261028a6b18b2002403b803f003a02d4018802d00722a6c2c88a9c80630c1469f85cf0fe616bc301803109f20cea016c3a5146100761fd806f00f200b403d4009840a109c032803f003a02d4004829d00e200e45428141152500e617789e51515002601c83051a7e173c3f9862d0c060024154833a807328c45148379144d0076213806507f600740168381122e23fc01c803b11ed00b6177891b13ca002c05b863911e618340168196803b23bc47488e711c60f0c24784bd003a186a032c0650e920204036807101522a040658a8c80db01b45264081923a23f4489803b11ea33646e788d30a1a0c4a03fc2fd00260f2a03dc591125501e62c888ee80ef1d24020807700f201c42c88a9080f3164452640778b222482037c91912520bbc4764039803a109c491829d1a462f9c47f806f11aa0c0c01c40758ac207d2037c2ef03f62352036ca3d11ca1f1c42e83791491017602e87c280d70c1442a406786b211fc1b68386806f0d6425e803680c3119469f405f8f0a0c8c3ee405d90b223845198053146d01662d685af09e2182402e405180a2184c2d5805880bb0b3422682650675016601f841c806712340194053803a0db402884a906fe29f2023c7df0f0e0c8c3e340419496247c1918a8e806f0db43104033897a02a41ac8b2704d500c600e807a805b0bfc19d401398b2004a00ac4c30172155c33a8ddc802710c417d80130d22004c34080150936133408489f3088e004c17182f505fa115c01086950906005c1038d3905fe00b4345829d00b900b624d89f30d05005600980150eea16442828772802b004c02c82f500621a5400a80310d2a0bd42c88505002f1f8c3e683230f1900563f2878f06461f3a009ccfd0026005444280171b72126c1f7841b13e62224409805106da156417a887501ea37e200bccfd00260054442888f0066148c2738017102601bc444805105ea0bf427e887510b21b9c5b0886b19b221240308195174d005e67e8013002a2214447803309ce148c4f9813b01ee3644235813107420cb442481fd05fa13f400b82c5005a3312019c015002614144464015802633f400a806f0c6a00cc01b86ab1bd6143469c82ff0ab2126c10882e30546180c32f833b0512367c6df403794ce1a72019c01519fa004c03782f504220b8c02c8591112e220c452882101ea0c1402881d90642157414a4015802633f417a806f002a0bf4010820500de0bd400982e300b21414451881f1102219402880f5060a1554190402b912221dc27c84d2802b111c5338559112a228c440881f01ea0762009c06d0026016417a82fd0dce08240378031006e007420a80151a7237ac17f850d0d7e0ab405a8032802b105400e848d002a01e455c8a7b146e00ac71d811b0082298a00ac48d1222242c00a88e1121a139c2a680a9008d00de67e890714ee28cc5528aa7016a095c0288403090602a42e585cf00d613c4331849b0ab237ac6e5850d094a375c6d04033946e29ec55a8e010065004e03682e30422004c02f8db909360fbc20d84cd021200dc17a8d3908ae0bfc02980b500f20adc14e871680a734e417f801d04220b8c02988e700ce248a029cd3905fe37ac286855909360844171805300ea0a7419d86090cc615fc6d0407591be233c01d8cd911b900de24d84cd021236e420d83ef0422) (ReplayFast.packedGroup 6 0x88c0d5804b078a0dcc0ce871b0802104c38b83c90e2501060038021034e010437b8223008f38940d54041834e1a2c0038021036606540f980410d72016c027831117462e745c78233068211ec3684041834e03dc09c8e2c807b002409d8e4480770a642a883bb05fa362201ccb29035500a601481a7007212ac38f4039829e1c6a01bc337000100ce0f8803185fa0082016c0b71c2100ae1238690802702bc62b40078d66001c17c801302720562009c00705f2004c09c8350800f35940158029000e38142a880b0800f00b40d7800719f500b66c582f900260d44016802b1a4e0004014855f03320cc42848e050aa200cc00b82ed0bfe18042cb803110c228ac34a874913d2381c474403188fa1a2c38686f700621ae2019c1070361005e1da801704be09245e3402d9a3200ae2838e0500b2014c061800505fe0b746b285091b1634bc17c8013005600b40b08227006600dc01c8a5711de288c526806913dd00e60618037007600e446d892f11f62db419e403b95ba2a8453a833d143100e6061803b0c9a1fcc3208a3915aa283c53881fd106500de01b8802805b34bc029802b0a12362c00282dd002613fc016816b068a0702016c979116e257c4b8879d1c0e250a015c053000a0bfc16e8d6505f2362c697804102c2089c019802b11d603cc38d402b85f2004c152803d005600b446b890111f224b41228c24805b123c016858f00721cac02f8646805700ac3c5403d854a02d4079803d0b9a170404e80a7076901060028d2f002613fc0208047068a05ac45780f31295011e17c84ff00260142020cd8b1aca13fc02982dd000a34bc00982a500820d140b5804701e6163c45a4047808e021465c404185f20102029ce0500a601663fc855280a7014c02c88671c9a218a02ccd2f00a6018417c82dd1aca01640b080330d6203cc437405980a60b746b28d8b002613fc02c888310a620bc516887280b3001417c8d2f002601641a2804080b30d440b5882b01e6201a029c2f9002605141a88033044e13fc0e04051838200ca023c05309e900ee07981190076019201bc0370fc9010600981ac807b193401e81208067055c019403d93f21f84027890080670d44009c6b31a5e141c01e82f705ba35940028d8b0a120ecc70283410a9600cc15d8d270aa20104023805100261cac47c88dd101e1a4c47b40138d8e004c4578175116619ac403401380260dc460188d28027202c40f8013027d014645880671021011e3bf87810eee1e34028877a808300cc6b2803d1c0a362c15d82dd05ee0ecc2a88d270a9600141a082ff0a120a24020805900ba1cac023806d0001011e02381fd126501b67258c1880bb03d402e806d129625d4153882a80db02e402980d302ba0ffc4f5884f142612f46e3405d817203d46ee85cd0fe61704320805d02ea09e44148a390e91017605c8c03059e2134140827880b3362c6b2805900ba1c8202cc05912b50176387805d1806256423e806c80bb211c15589f680831a54020805d0f7e1f5c155876480bb03d405c869700de01743af406f855609e43e6840b0f8d01763b9876300a307e409f40418f821d9c15587e08067362c17b83b305ba00141a082ff0a12359401e8289058e11644f8805100661ca412286970d8e38ec56e8041143100ce019872b0b1e21cc01b88fb14e2381c4fa4033848a00cc715800118323044169803700ba047449781fd11b501762e687f30be2190413f827b08b606d43238a0e806f1dd43fe88050f1e01743de403380de38ec01980370352387a037ce3b005501465e1873500a224143f288830077122401d4051890e01442c789fb151e1014016403d8a0e00f2028c7e30b1e1f9201ec2f7055e199415c82bd000a362c2848e05068200f4028807100de29544f583bd0f96034a037c2af057a01bc395858f144501be15c82bd00ea01dc4a788af090e01ba03bc2bd00ea0a2438f85570b1e27b427588ec80eb1f342c787ce80e305145b84051815e154a01ec0050682362c15c82af028a0b7401e87c1128a278c6018a1c807b362c17b814505ba0ae4702800506820af427f82af0a12199401e895b14b627e4029800102ba014201ec54b036200f45b880dd01b602bc682864b12b237644ab817502a22552037c93102662522036c9510f2624d4202895680d312242024067920223c41b888fc80cb220c079881080b30d3c18e805913f10186019881c80bf19042f78e1e80bb12ec205866e80b3240402c87e080a7014c3dc820f142d01660fb804f00b62e1a029c1f703f22002028c8931865011e0fc820f0f6101060fe8c18807727f4548840514bd00e628480378cc22482019c81f0b1e2082018c4050e2900b6481858f120900ae3c7858f0f19007e2a98252802707f4009401d846a10ea00bc25d0495005600485808027083c41140118e8a163c3a3400d87a21622005c0fb0e5d002617d800b05fa004c285800905fa008417a801314d631646ae84270866162c006888710b21da444788851112222c01f848108120d6400e400d801a1f9c3f487eb0f061a5400887f1016a01d41be400d801a017401f8015002e2ae40298aac802f02d41528df713ca050455a4015801a242c4838911121a14941fb848d003900364848ab315460de455740098012002e2bf82b080130bf40098009001600340188c59003e)) (q (ReplayFast.packedGroup 6 0x122419d860b0c92114c28286c0801b0c0c165804b01ea00543ae800d0a3214341348750802b34e46f5832f0a1a156c3b6805300aa1f64355400f80120c0c1658003000e164c2ca80050e3a1ae438f8507001a03d43ec80210a1a136c38b40098006001c00280091cc61c3a004c5930b2a398c35e87370e72002418585070fb2156c01087310d4e0bac02a829d001e0cea004c32f1a721ce2001c0070b26165473180030e1e005400c87390a0e0c1c2ac802105d6007c38781351bde1b540ae815517e1000e07b80070b261654004871d0e3e141c00140099b22002407b80070b26165426282e5048a0004396872b05fa000e3ec8021032a000c6bc40098012001c73185930b2a006c387801500321ce4283830702ba008436a82eb13ce007e353848910fe181c2e0802d14c2360c399401b800e131400d82e500020c0c6c8859505fa00840ca82d70bf2181400f887f0e55007e00384c500020bf40108c3f02aa325c6c8859310fe1cb43698deb0fb208d429e87250d1a1004652401b8606364400385950e3a0124351870d0a0e0a4c01082e7032a008c19d4009800e398c2ca8c7300121c743878507002f0654010400998e6001c73184c5001200641728195002d00666c887208013001c2ca828b060e09ec2f786030ce2002400ac0fb0e6d00260028c7905160c1c13d85ef0c063204138833b05d60084602822b026a0b02003c0070e36007c731873500121d6c00a87290aba3644363819706521c1c00c828700361ab415986d91cc61cd40cb83290e0e36443638047000216446e782fd0eb2008428c819502aa1d3c0318055171d006e0258033006d006600f80070e36398c39a80150e52065c6c886c7007202f414186ad009607b401b82fd00790056003871b003e011c00a801780420bf40004015800e1c6c0028e630e6a09141388009003e00e400b80150db20b0c21a4017800e1c6c0028e630e6a091413880090eb6007c01c813d058a005c38381f1032a325a00bc49d1c761b1a00ac75b002a087c2c88758802b07b439a8301048a09c43ad804700721c1c0ca8a2516aa327c16b8a1f065e06140c185fb0bfa04d41fc8ca70bda35bc02681d70ac614341378e6b0b0900260038e630e6a1c6c00f80470072002435680a5048a000417e8021002e1b6415f8029002a327a00bc1ff02aa312461f80158b6206543834009800e1c6c00f80470002001400f80070e360024731873505fa008400a86c71b560cac3838729032a0914608401585fa008439a832300961d4c0f68457021a0b62004c0c31cc61cd40048015026e1b1a00ac04706461d4c000810908ad002669c82ff008e00e434b815306a603ec6d5832b0e6a1c1c39481fb048a21fc30185ef0bee09ec16b81c7032a00c45d64007803e00140048c5901f2005401f80070296005c351870f0d721a2c05a8d3f0b9a173c2e08663004a1c7c2ac849b1b7234e46f582991c5e0fbc28687190e3a120c00d82110da214cc2728dbf05120ad4068832f003216c40c74025855220942c8871308661c7200bc015007e002407c8c59003e009400b85530b6a013c14e803503da150c02580530b221ce201ac14b0012001401a804500820f1462d82c91c2617a40c7404f8d4e1ac471d86a50b22157471786ae802f009400a803f0296152c00480f918b2007c2ac8db91a720a6471782ff0162005c14480590d5e1a9c340821105ca03d413383210d4a013c66c86a080b318cc3aa87330d2a08440254025802a00fc0a58007001203e462c801f000a1af434e868305ca00942ac8db9053238bc36280b10d9202a400b8be1042209145ed86bb0b620ad41204025800e002400a803f0296007c2a986cb0b6a164436485070a86389401240538e6e012c357401f800a007c348874300121c4462c86a900a601642ac8db900b61cf407c8d39002a0a6439782ff0a961d043268d170721016e24d842d08361cec039873e80b300143a3869118b21aa4029811900121c4407c80150e5e154c07a8e3b0b6a1c8c0cb855d19b2373c17f8e2f0dfa016c29083d70e8a048c67f873a80a7001400386be803f001438887430012052c279801f036e094a00bc0170769014622b874080970a74172806a808f0b8c17280f90e6900e614580390e51011608481070069005e00b824c8083002401a83b5020e06da01ec0210542067c086857f049d00e614f829d0eb6156c356402980120bf417a80210e6a091409e401f88ce154a003c03d027606da002c2fb0052001c010800505d2007c0004005800a00e4014403f88ce35dc2a9403980720d041a281ac807300e400380210356142c1e2819d1c32011407c868f0e6a105c39b4039800e00840d38047007200040d3800700420d0401f824904a231040d28e2516b100fe0d38007004238945ab4039834e001c0108505009606ac1a28b20803f00a469387f9029a06dc00f4029800a010401f8007004200e46b2870d1b161bdc02080290d46001c010823106821b440ae82970bbd01060208d8b0ded010669781b3007e1c7400380210d16082435c805b009e014402082dd173a065438740519cbe06541888ba280831a2c35c804f0366016c0038021068a0b7428a870e807f001c01081a700821a2c028870f1cbe1bdc28283150e2a012c35c805b007e0d8c02783451685014634580070042) (q (ReplayFast.packedGroup 5 0x398c39780010d7e00241fc804d1b2e0bfc09a80bb0946091424e8deb0dfa143400780110dae279c15f80eb004e10ac3a285211b7e1a4420883dd030e32fa008c245051a28b40ae80db186a09ec59581770bce17ca007c6fd026a02ec62b897d05fa128421580210dae08e40f74009800a000c004874100021afc214800d0e461c44731872f048a002c3a386a9016202a45eb8bd315d215646d586fd038e06545c080210a12251a004c0050006002c3a384950f6e1544006864f0011000600180051cc6003400587470e22001c3978723048a000439782e305d2008469d81191a7237ac197850d0a76147c021802b0e7d000669d8119098a34e42ac8deb065e3994000850d0a3e16c417e873f0042091c1aa8b290d2100360028003001a000c002800f1b221afa007c0070006001400587470ab61aa438880f51a76003c1448e171b02152c2a88c850e81003e69d80f51a9e0a9c05380508017000c00380050abe004400586bf01e6003c6918be70aba1cbc37e8d2d0e7e018c28380550a2a0082007c0050006002c35f87110e4638ec006ce630e5d002e0018005000e157c0088711001a1aa41528d910016364c39182c50dfa141c1228017193d00360028003000e003c2af8711002236446c9800b0a0e003439186fd00421d042a98245032a1534654400f80060014003855f00221c442628e630a0e1cbc01082e9000215fc0018005000e157c00885070042398c39786bf01e61c4465d87410a9a38ec0d087230a72373a006c13507f203dc05d8445092e025c0578013021e039417e807d06b9002622b8299020a00ea001c007098a16542c9800303da00dc19a833900121c743ae8e6305fa1cdc010803d03e207fc38486db1b560afc36486af1a9e0c8c05384570ea9002600385930006002401081f1040a00340ff8339066a07b47318007000a015c007871f0e721c2c36e8751007a364c5f38505003a0b14365872d0e9a32f407a80b907e609e43ab400f800e37ac32b850d0d9e1c0c00e85050dfe1214380400d8d36195c34440098006001c26282fd006d000e00385930b2a000c0048e630e6e195c39c40098006001c2c9859500121c7432b871e8013164c2ca82e500121d746c98be70d9600bc39640098b2a36ac22e865705ca1b24017872a8007001c2c98595000a000c38586f70e1234e4731850705fe1bec01082e50012364437c8245001a1a8409a89e714ba1b3a006c48910fe181c2e0802d14c2360c38240098df6156435b8e650096156c35040038012000c0038005001e1314172800105fa00840ca83030596164c2ca800d0d921b2c3ec85590d8639942ad869d053a) (ReplayFast.packedGroup 0 0xa000c00587470e22001c262800d0e46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19086 : (runProg 6 (evenMask 217) (s19086,get4 s19086 0) p19086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s19086 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4894,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1213,Z5544,Z1213,Z1213⟩,⟨Z2058,(R (R (R Z7307 u16 16) u83 83) u85 85),Z2058,Z2058⟩,Z3613⟩,⟨⟨Z382,Z5008,Z382,Z382⟩,⟨Z1385,Z5717,Z1385,Z1385⟩,⟨(R u43 Z2245 43),(R (R Z7512 u83 83) u89 89),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u81 Z3974 81)⟩,⟨⟨(R u78 Z700 78),Z5263,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1573,(R Z6414 u85 85),Z1573,Z1573⟩,(R (R Z2677 u114 114) u115 115),(R u81 Z4390 81)⟩,⟨⟨Z1008,Z5420,Z1008,Z1008⟩,⟨Z1862,(R Z7042 u89 89),Z1862,Z1862⟩,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z4773⟩⟩,⟨⟨⟨Z161,Z4934,Z161,Z161⟩,⟨Z1235,(R Z5593 u90 90),Z1235,Z1235⟩,⟨Z2080,(R (R Z7343 u16 16) u89 89),Z2080,Z2080⟩,Z3671⟩,⟨⟨Z399,Z5036,Z399,Z399⟩,⟨Z1427,Z5744,Z1427,Z1427⟩,⟨(R u107 Z2277 107),(R (R Z7579 u85 85) u89 89),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u81 Z4066 81)⟩,⟨⟨(R Z749 u16 16),Z5289,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1611 127),(R (R Z6779 u82 82) u83 83),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R (R Z2836 u115 115) u117 117),(R u81 Z4470 81)⟩,⟨⟨Z1100,Z5443,Z1100,Z1100⟩,⟨Z1889,(R Z7098 u85 85),Z1889,Z1889⟩,Z3337,(R Z4800 u90 90)⟩⟩,⟨⟨⟨Z270,Z4962,Z270,Z270⟩,⟨Z1252,(R Z5619 u90 90),Z1252,Z1252⟩,⟨Z2101,(R (R Z7413 u82 82) u85 85),Z2101,Z2101⟩,Z3758⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5213,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1460 u90 90),Z5789,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7638 u89 89),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u81 Z4222 81)⟩,⟨⟨Z813,Z5336,Z813,Z813⟩,⟨Z1656,Z6851,Z1656,Z1656⟩,(R u118 Z2879 118),(R u81 Z4566 81)⟩,⟨⟨Z1155,Z5475,Z1155,Z1155⟩,⟨(R u118 Z1981 118),(R Z7179 u16 16),(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z3434,(R Z4827 u90 90)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4985 u90 90),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1321,Z5664,Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R Z7447 u82 82),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3827⟩,⟨⟨Z610,(R Z5237 u90 90),Z610,Z610⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6050 u85 85),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u49 Z2579 49),Z7770,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R u81 Z4318 81) u90 90)⟩,⟨⟨Z989,Z5374,Z989,Z989⟩,⟨Z1768,(R Z6959 u85 85),Z1768,Z1768⟩,(R u64 Z3057 64),Z4736⟩,⟨⟨Z1194,Z5503,Z1194,Z1194⟩,⟨Z2038,(R Z7239 u89 89),Z2038,Z2038⟩,Z3501,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1217,Z5555,Z1217,Z1217⟩,⟨Z2062,(R (R Z7311 u16 16) u83 83),Z2062,Z2062⟩,Z3617⟩,⟨⟨Z386,Z5014,Z386,Z386⟩,⟨Z1413,Z5721,Z1413,Z1413⟩,⟨(R u43 Z2249 43),(R Z7522 u83 83),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u81 Z3994 81)⟩,⟨⟨(R u78 Z709 78),Z5269,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1578,(R Z6438 u85 85),Z1578,Z1578⟩,(R u126 (R u118 Z2780 118) 126),(R u81 Z4406 81)⟩,⟨⟨Z1035,Z5425,Z1035,Z1035⟩,⟨Z1873,(R Z7058 u16 16),Z1873,Z1873⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4777⟩⟩,⟨⟨⟨Z185,Z4946,Z185,Z185⟩,⟨Z1239,(R Z5601 u90 90),Z1239,Z1239⟩,⟨Z2084,(R Z7357 u16 16),Z2084,Z2084⟩,Z3682⟩,⟨⟨Z475,Z5044,Z475,Z475⟩,⟨Z1432,Z5756,Z1432,Z1432⟩,⟨(R u45 Z2306 45),(R (R Z7586 u85 85) u89 89),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u81 Z4082 81)⟩,⟨⟨Z758,Z5299,Z758,Z758⟩,⟨(R u127 Z1616 127),(R Z6794 u83 83),(R u127 Z1616 127),(R u127 Z1616 127)⟩,(R u64 Z2849 64),(R u81 Z4494 81)⟩,⟨⟨Z1107,Z5449,Z1107,Z1107⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),Z7108,(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,Z3378,Z4806⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4969,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1308,(R Z5625 u90 90),Z1308,Z1308⟩,⟨Z2175,(R (R Z7423 u82 82) u89 89),Z2175,Z2175⟩,Z3762⟩,⟨⟨(R Z586 u16 16),Z5217,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1465 u90 90),Z5803,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z7655,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,(R u81 Z4238 81)⟩,⟨⟨(R u78 Z817 78),(R Z5344 u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1668,(R (R Z6917 u16 16) u82 82),Z1668,Z1668⟩,(R u49 Z2902 49),(R u81 Z4626 81)⟩,⟨⟨Z1161,Z5482,Z1161,Z1161⟩,⟨(R Z1991 u110 110),(R Z7192 u82 82),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z3460,(R Z4831 u90 90)⟩⟩,⟨⟨⟨Z357,Z4991,Z357,Z357⟩,⟨Z1325,Z5669,Z1325,Z1325⟩,⟨(R u107 Z2229 107),(R Z7455 u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3847⟩,⟨⟨Z615,(R Z5241 u90 90),Z615,Z615⟩,⟨Z1524,(R Z6190 u89 89),Z1524,Z1524⟩,⟨Z2646,Z7782,Z2646,Z2646⟩,(R u81 Z4334 81)⟩,⟨⟨Z993,Z5379,Z993,Z993⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R Z6963 u85 85),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,Z3080,Z4741⟩,⟨⟨(R Z1199 u83 83),(R Z5515 u90 90),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2046 u111 111),Z7251,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3542,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4926,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1221,Z5568,Z1221,Z1221⟩,⟨Z2066,(R (R (R Z7321 u16 16) u85 85) u89 89),Z2066,Z2066⟩,Z3633⟩,⟨⟨Z391,Z5022,Z391,Z391⟩,⟨Z1417,Z5729,Z1417,Z1417⟩,⟨(R u107 Z2269 107),(R Z7534 u83 83),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u81 Z4010 81)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z5274,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1586,Z6474,Z1586,Z1586⟩,(R Z2809 u63 63),(R (R u81 Z4430 81) u90 90)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z5431 u90 90),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1880,(R Z7073 u82 82),Z1880,Z1880⟩,(R u64 Z3282 64),Z4785⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4952,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1244,(R Z5605 u90 90),Z1244,Z1244⟩,⟨Z2090,(R Z7367 u16 16),Z2090,Z2090⟩,Z3707⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),Z5197,(R (R (R Z509 u66 66) u73 73) u90 90),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1446,Z5764,Z1446,Z1446⟩,⟨(R u109 Z2322 109),(R Z7599 u85 85),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u81 Z4110 81)⟩,⟨⟨(R Z773 u111 111),(R Z5327 u90 90),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1625,(R Z6806 u85 85),Z1625,Z1625⟩,(R u64 Z2860 64),(R u81 Z4526 81)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5456,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1965,Z7131,Z1965,Z1965⟩,Z3397,Z4814⟩⟩,⟨⟨⟨Z309,Z4975,Z309,Z309⟩,⟨Z1312,(R Z5635 u90 90),Z1312,Z1312⟩,⟨Z2201,(R Z7429 u82 82),Z2201,Z2201⟩,Z3795⟩,⟨⟨(R Z590 u16 16),Z5225,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1471,Z5819,Z1471,Z1471⟩,⟨(R u49 Z2490 49),(R Z7691 u89 89),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R u81 Z4262 81) u90 90)⟩,⟨⟨Z823,Z5352,Z823,Z823⟩,⟨(R Z1677 u128 128),(R Z6923 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,(R u126 Z2984 126),(R u81 Z4662 81)⟩,⟨⟨Z1165,Z5489,Z1165,Z1165⟩,⟨Z2018,(R Z7200 u82 82),Z2018,Z2018⟩,Z3465,Z4839⟩⟩,⟨⟨⟨Z365,Z4998,Z365,Z365⟩,⟨Z1360,Z5684,Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R (R Z7489 u83 83) u85 85),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3861⟩,⟨⟨(R u45 Z631 45),Z5247,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u126 Z1549 126),(R Z6302 u82 82),(R u126 Z1549 126),(R u126 Z1549 126)⟩,Z2653,(R u81 Z4350 81)⟩,⟨⟨Z998,Z5394,Z998,Z998⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),Z6973,(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,Z3094,Z4746⟩,⟨⟨Z1203,Z5527,Z1203,Z1203⟩,⟨Z2050,(R (R (R Z7293 u16 16) u82 82) u83 83),Z2050,Z2050⟩,Z3575,Z4865⟩⟩⟩,⟨⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨Z1229,Z5578,Z1229,Z1229⟩,⟨Z2076,(R (R Z7332 u16 16) u89 89),Z2076,Z2076⟩,Z3652⟩,⟨⟨Z395,Z5029,Z395,Z395⟩,⟨Z1422,Z5735,Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R Z7568 u85 85),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u81 Z4034 81)⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨(R u127 Z1605 127),Z6739,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u127 Z2821 127),(R (R u81 Z4446 81) u90 90)⟩,⟨⟨Z1095,(R Z5436 u90 90),Z1095,Z1095⟩,⟨Z1885,(R Z7086 u83 83),Z1885,Z1885⟩,Z3317,Z4794⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4958,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,(R Z5613 u90 90),Z1248,Z1248⟩,⟨Z2095,(R (R Z7402 u82 82) u83 83),Z2095,Z2095⟩,Z3715⟩,⟨⟨(R u43 Z531 43),Z5208,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1456,Z5771,Z1456,Z1456⟩,⟨(R u45 Z2330 45),(R Z7633 u89 89),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u81 Z4202 81) u90 90)⟩,⟨⟨(R u78 Z806 78),Z5331,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u64 Z1643 64),(R Z6834 u89 89),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u118 Z2870 118),(R u81 Z4542 81)⟩,⟨⟨Z1151,Z5460,Z1151,Z1151⟩,⟨(R u118 Z1972 118),Z7142,(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z3417,Z4821⟩⟩,⟨⟨⟨Z336,(R Z4981 u90 90),Z336,Z336⟩,⟨Z1316,(R Z5647 u90 90),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R (R Z7438 u82 82) u89 89),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3821⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨Z1488,Z5840,Z1488,Z1488⟩,⟨(R u49 Z2530 49),(R Z7705 u89 89),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u81 Z4294 81)⟩,⟨⟨(R Z907 u17 17),Z5367,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1742,(R Z6936 u82 82),Z1742,Z1742⟩,(R u127 (R u107 Z3031 107) 127),(R u81 Z4694 81)⟩,⟨⟨Z1173,Z5495,Z1173,Z1173⟩,⟨Z2026,(R Z7221 u85 85),Z2026,Z2026⟩,Z3495,Z4845⟩⟩,⟨⟨⟨(R Z378 u16 16),Z5004,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1371,Z5709,Z1371,Z1371⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7501 u83 83) u89 89),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3868⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5253,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u126 Z1560 126),(R Z6366 u83 83),(R u126 Z1560 126),(R u126 Z1560 126)⟩,Z2673,(R u81 Z4374 81)⟩,⟨⟨Z1002,Z5409,Z1002,Z1002⟩,⟨Z1853,Z7001,Z1853,Z1853⟩,(R Z3101 u128 128),Z4769⟩,⟨⟨Z1208,Z5537,Z1208,Z1208⟩,⟨Z2054,(R (R Z7297 u16 16) u82 82),Z2054,Z2054⟩,Z3591,Z4876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4895,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1214,Z5546,Z1214,Z1214⟩,⟨Z2059,(R (R Z7308 u16 16) u83 83),Z2059,Z2059⟩,Z3614⟩,⟨⟨Z383,Z5009,Z383,Z383⟩,⟨Z1392,Z5718,Z1392,Z1392⟩,⟨(R u43 Z2246 43),(R (R Z7513 u83 83) u89 89),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u81 Z3982 81)⟩,⟨⟨(R u78 Z702 78),Z5264,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1574,(R Z6422 u85 85),Z1574,Z1574⟩,(R u49 Z2694 49),(R u81 Z4394 81)⟩,⟨⟨Z1032,Z5422,Z1032,Z1032⟩,⟨Z1863,Z7044,Z1863,Z1863⟩,(R u127 Z3255 127),Z4774⟩⟩,⟨⟨⟨Z164,Z4938,Z164,Z164⟩,⟨Z1236,(R Z5595 u90 90),Z1236,Z1236⟩,⟨Z2081,(R (R Z7344 u16 16) u89 89),Z2081,Z2081⟩,Z3672⟩,⟨⟨Z401,Z5038,Z401,Z401⟩,⟨Z1428,Z5753,Z1428,Z1428⟩,⟨(R u107 Z2278 107),(R (R Z7580 u85 85) u89 89),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R u81 Z4070 81) u90 90)⟩,⟨⟨Z750,Z5292,Z750,Z750⟩,⟨(R u127 Z1613 127),(R Z6781 u82 82),(R u127 Z1613 127),(R u127 Z1613 127)⟩,Z2840,(R u81 Z4474 81)⟩,⟨⟨Z1101,Z5445,Z1101,Z1101⟩,⟨Z1890,(R Z7099 u85 85),Z1890,Z1890⟩,Z3352,Z4801⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4963,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1253,(R Z5620 u90 90),Z1253,Z1253⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7414 u82 82) u85 85),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3759⟩,⟨⟨Z565,Z5214,Z565,Z565⟩,⟨(R Z1461 u90 90),Z5792,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7643,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u81 Z4226 81)⟩,⟨⟨(R u78 Z814 78),Z5337,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1657,(R Z6885 u16 16),Z1657,Z1657⟩,(R u118 Z2882 118),(R u81 Z4570 81)⟩,⟨⟨Z1156,Z5476,Z1156,Z1156⟩,⟨Z1982,(R (R Z7189 u82 82) u85 85),Z1982,Z1982⟩,Z3436,(R Z4828 u90 90)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4986 u90 90),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1322,Z5665,Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R Z7448 u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3829⟩,⟨⟨Z612,(R Z5238 u90 90),Z612,Z612⟩,⟨Z1519,(R Z6118 u85 85),Z1519,Z1519⟩,⟨(R u49 Z2588 49),Z7771,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R u81 Z4322 81)⟩,⟨⟨Z990,Z5375,Z990,Z990⟩,⟨(R (R Z1779 u66 66) u97 97),(R (R Z6960 u85 85) u89 89),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,(R u64 Z3063 64),Z4737⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5510 u90 90),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2041,(R Z7242 u89 89),Z2041,Z2041⟩,Z3506,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4923,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1218,Z5561,Z1218,Z1218⟩,⟨Z2063,(R (R Z7315 u16 16) u83 83),Z2063,Z2063⟩,Z3618⟩,⟨⟨Z387,Z5015,Z387,Z387⟩,⟨Z1414,Z5722,Z1414,Z1414⟩,⟨(R u43 Z2250 43),(R Z7526 u83 83),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R u81 Z3998 81) u90 90)⟩,⟨⟨(R u78 Z711 78),Z5270,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1580,(R Z6442 u85 85),Z1580,Z1580⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u81 Z4410 81)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5426,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1875,(R Z7059 u16 16),Z1875,Z1875⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z4779⟩⟩,⟨⟨⟨Z186,Z4947,Z186,Z186⟩,⟨Z1240,(R Z5602 u90 90),Z1240,Z1240⟩,⟨Z2085,(R Z7363 u16 16),Z2085,Z2085⟩,Z3683⟩,⟨⟨(R Z484 u14 14),Z5047,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1433,Z5757,Z1433,Z1433⟩,⟨(R u45 Z2308 45),(R Z7588 u85 85),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u81 Z4094 81)⟩,⟨⟨Z764,Z5300,Z764,Z764⟩,⟨(R u127 Z1617 127),(R (R Z6795 u83 83) u89 89),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u64 Z2857 64),(R u81 Z4498 81)⟩,⟨⟨Z1109,Z5450,Z1109,Z1109⟩,⟨Z1943,Z7109,Z1943,Z1943⟩,Z3392,Z4808⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4972,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1309,(R Z5628 u90 90),Z1309,Z1309⟩,⟨Z2176,(R Z7424 u82 82),Z2176,Z2176⟩,Z3763⟩,⟨⟨(R Z587 u16 16),Z5218,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z5804,Z1466,Z1466⟩,⟨(R (R Z2483 u110 110) u111 111),Z7657,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(R u81 Z4242 81)⟩,⟨⟨(R u78 Z818 78),(R Z5347 u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1673 u128 128),(R (R Z6919 u16 16) u85 85),(R Z1673 u128 128),(R Z1673 u128 128)⟩,Z2946,(R u81 Z4634 81)⟩,⟨⟨Z1162,Z5483,Z1162,Z1162⟩,⟨Z1996,(R Z7193 u82 82),Z1996,Z1996⟩,Z3462,(R Z4833 u90 90)⟩⟩,⟨⟨⟨Z359,Z4992,Z359,Z359⟩,⟨Z1326,Z5676,Z1326,Z1326⟩,⟨(R u107 Z2230 107),(R Z7456 u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3854⟩,⟨⟨Z616,(R Z5242 u90 90),Z616,Z616⟩,⟨Z1530,(R (R Z6242 u16 16) u85 85),Z1530,Z1530⟩,⟨Z2648,Z7784,Z2648,Z2648⟩,(R u81 Z4338 81)⟩,⟨⟨Z994,Z5385,Z994,Z994⟩,⟨Z1784,(R Z6965 u85 85),Z1784,Z1784⟩,Z3087,Z4742⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z5516 u90 90),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2047 u111 111),Z7255,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3545,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4927,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1223,Z5572,Z1223,Z1223⟩,⟨Z2067,(R (R Z7323 u16 16) u85 85),Z2067,Z2067⟩,Z3635⟩,⟨⟨Z392,Z5023,Z392,Z392⟩,⟨Z1419,Z5732,Z1419,Z1419⟩,⟨(R u107 Z2270 107),(R Z7536 u83 83),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u81 Z4018 81)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z5277,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1589,Z6486,Z1589,Z1589⟩,Z2810,(R (R u81 Z4434 81) u90 90)⟩,⟨⟨(R Z1040 u83 83),(R Z5432 u90 90),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1882,(R (R Z7082 u83 83) u85 85),Z1882,Z1882⟩,(R u64 Z3283 64),Z4788⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4953 u90 90),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1245,(R Z5608 u90 90),Z1245,Z1245⟩,⟨Z2092,(R (R Z7399 u82 82) u83 83),Z2092,Z2092⟩,Z3708⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨Z1447,Z5765,Z1447,Z1447⟩,⟨(R u109 Z2324 109),(R Z7600 u85 85),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u81 Z4190 81)⟩,⟨⟨(R Z776 u111 111),Z5328,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u64 Z1632 64),(R Z6809 u85 85),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R Z2863 u54 54),(R u81 Z4530 81)⟩,⟨⟨Z1148,Z5457,Z1148,Z1148⟩,⟨(R Z1967 u54 54),Z7137,(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z3399,Z4815⟩⟩,⟨⟨⟨Z310,Z4976,Z310,Z310⟩,⟨Z1313,(R Z5639 u90 90),Z1313,Z1313⟩,⟨(R Z2202 u110 110),(R (R Z7434 u82 82) u89 89),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3799⟩,⟨⟨(R Z591 u16 16),Z5227,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1474,Z5828,Z1474,Z1474⟩,⟨(R u49 Z2495 49),(R Z7695 u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u81 Z4266 81)⟩,⟨⟨Z828,Z5358,Z828,Z828⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6933 u82 82) u85 85),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R (R Z2996 u90 90) u114 114) u121 121),(R u81 Z4674 81)⟩,⟨⟨Z1166,Z5490,Z1166,Z1166⟩,⟨Z2020,(R (R Z7204 u83 83) u89 89),Z2020,Z2020⟩,Z3467,Z4841⟩⟩,⟨⟨⟨Z366,Z4999,Z366,Z366⟩,⟨Z1361,Z5689,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R (R (R Z7490 u83 83) u85 85) u89 89),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3862⟩,⟨⟨(R u45 Z633 45),Z5249,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1553 78),(R Z6314 u82 82),(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z2654,(R u81 Z4354 81)⟩,⟨⟨Z999,Z5398,Z999,Z999⟩,⟨Z1837,(R Z6983 u89 89),Z1837,Z1837⟩,Z3098,Z4747⟩,⟨⟨Z1204,Z5528,Z1204,Z1204⟩,⟨Z2051,(R (R (R Z7294 u16 16) u82 82) u85 85),Z2051,Z2051⟩,Z3577,Z4868⟩⟩⟩,⟨⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨Z1232,Z5581,Z1232,Z1232⟩,⟨Z2077,(R Z7333 u16 16),Z2077,Z2077⟩,Z3653⟩,⟨⟨Z396,Z5031,Z396,Z396⟩,⟨Z1423,Z5739,Z1423,Z1423⟩,⟨(R u107 Z2274 107),(R Z7569 u85 85),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u81 Z4038 81)⟩,⟨⟨(R Z746 u16 16),Z5282,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R Z6767 u16 16),Z1606,Z1606⟩,(R u127 Z2822 127),(R (R u81 Z4450 81) u90 90)⟩,⟨⟨Z1096,(R Z5438 u90 90),Z1096,Z1096⟩,⟨Z1886,(R Z7087 u83 83),Z1886,Z1886⟩,Z3322,Z4795⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4959,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1249,(R Z5614 u90 90),Z1249,Z1249⟩,⟨Z2098,(R (R Z7406 u82 82) u83 83),Z2098,Z2098⟩,Z3716⟩,⟨⟨(R u107 Z545 107),(R Z5209 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1457,Z5775,Z1457,Z1457⟩,⟨(R u45 Z2331 45),(R Z7634 u89 89),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u81 Z4206 81)⟩,⟨⟨(R u78 Z807 78),Z5332,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1646 u16 16),Z6848,(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2872,(R u81 Z4554 81)⟩,⟨⟨Z1152,Z5461,Z1152,Z1152⟩,⟨(R u118 Z1975 118),Z7147,(R u118 Z1975 118),(R u118 Z1975 118)⟩,Z3418,Z4822⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4982 u90 90),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1317,Z5658,Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R (R Z7439 u82 82) u89 89),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3823⟩,⟨⟨Z605,Z5232,Z605,Z605⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5843,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u49 Z2531 49),(R Z7707 u89 89),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u81 Z4298 81)⟩,⟨⟨(R Z908 u17 17),Z5368,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1754,(R Z6937 u82 82),Z1754,Z1754⟩,(R u107 Z3035 107),(R u81 Z4698 81)⟩,⟨⟨Z1182,Z5496,Z1182,Z1182⟩,⟨Z2028,Z7229,Z2028,Z2028⟩,Z3496,Z4849⟩⟩,⟨⟨⟨(R Z379 u16 16),Z5005,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1381,Z5710,Z1381,Z1381⟩,⟨Z2242,(R Z7502 u83 83),Z2242,Z2242⟩,Z3875⟩,⟨⟨(R u109 Z660 109),Z5255,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z6402 u85 85),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,Z2674,(R u81 Z4378 81)⟩,⟨⟨Z1004,Z5412,Z1004,Z1004⟩,⟨Z1856,Z7003,Z1856,Z1856⟩,(R Z3103 u128 128),Z4770⟩,⟨⟨Z1209,Z5538,Z1209,Z1209⟩,⟨Z2055,(R (R Z7298 u16 16) u82 82),Z2055,Z2055⟩,Z3593,Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4898,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1215,Z5547,Z1215,Z1215⟩,⟨Z2060,(R (R (R Z7309 u16 16) u83 83) u89 89),Z2060,Z2060⟩,Z3615⟩,⟨⟨Z384,Z5012,Z384,Z384⟩,⟨Z1393,Z5719,Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R (R Z7514 u83 83) u89 89),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u81 Z3986 81)⟩,⟨⟨(R u78 Z703 78),Z5265,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1575,(R Z6426 u85 85),Z1575,Z1575⟩,(R u126 (R u118 Z2774 118) 126),(R u81 Z4398 81)⟩,⟨⟨Z1033,Z5423,Z1033,Z1033⟩,⟨Z1869,(R (R Z7055 u16 16) u85 85),Z1869,Z1869⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z4775⟩⟩,⟨⟨⟨Z165,Z4942,Z165,Z165⟩,⟨Z1237,(R Z5598 u90 90),Z1237,Z1237⟩,⟨Z2082,(R (R Z7348 u16 16) u89 89),Z2082,Z2082⟩,Z3675⟩,⟨⟨(R u1 Z414 1),Z5039,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,Z5754,Z1429,Z1429⟩,⟨(R u45 Z2299 45),(R (R Z7582 u85 85) u89 89),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u81 Z4074 81)⟩,⟨⟨Z752,Z5294,Z752,Z752⟩,⟨(R u127 Z1614 127),(R Z6784 u82 82),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u64 Z2845 64),(R u81 Z4486 81)⟩,⟨⟨Z1103,Z5446,Z1103,Z1103⟩,⟨(R u45 Z1892 45),(R Z7101 u85 85),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3357,Z4802⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4967,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1255,(R Z5621 u90 90),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7415 u82 82) u85 85),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3760⟩,⟨⟨Z579,Z5215,Z579,Z579⟩,⟨(R Z1462 u90 90),Z5796,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2435,Z7647,Z2435,Z2435⟩,(R u81 Z4230 81)⟩,⟨⟨(R u78 Z815 78),(R Z5341 u90 90),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1659,Z6892,Z1659,Z1659⟩,Z2885,(R u81 Z4574 81)⟩,⟨⟨Z1159,Z5477,Z1159,Z1159⟩,⟨(R u118 Z1985 118),(R Z7190 u82 82),(R u118 Z1985 118),(R u118 Z1985 118)⟩,Z3437,(R Z4829 u90 90)⟩⟩,⟨⟨⟨Z353,(R Z4987 u90 90),Z353,Z353⟩,⟨Z1323,Z5667,Z1323,Z1323⟩,⟨(R u107 Z2226 107),(R Z7451 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3830⟩,⟨⟨Z613,(R Z5239 u90 90),Z613,Z613⟩,⟨Z1520,Z6134,Z1520,Z1520⟩,⟨Z2628,Z7773,Z2628,Z2628⟩,(R u81 Z4326 81)⟩,⟨⟨Z991,Z5377,Z991,Z991⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R Z6961 u85 85),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,(R u64 Z3070 64),Z4739⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5511 u90 90),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2043 u111 111),(R Z7246 u89 89),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3517,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4924 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1219,Z5562,Z1219,Z1219⟩,⟨Z2064,(R (R Z7317 u16 16) u83 83),Z2064,Z2064⟩,Z3619⟩,⟨⟨Z389,Z5017,Z389,Z389⟩,⟨Z1415,Z5725,Z1415,Z1415⟩,⟨(R u43 Z2251 43),(R Z7531 u83 83),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u81 Z4002 81)⟩,⟨⟨(R u78 Z714 78),Z5271,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1583,(R Z6450 u89 89),Z1583,Z1583⟩,Z2787,(R (R u81 Z4422 81) u90 90)⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5427,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1876,(R (R Z7068 u82 82) u83 83),Z1876,Z1876⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4780⟩⟩,⟨⟨⟨Z187,Z4948,Z187,Z187⟩,⟨Z1241,(R Z5603 u90 90),Z1241,Z1241⟩,⟨Z2086,(R Z7364 u16 16),Z2086,Z2086⟩,Z3684⟩,⟨⟨(R Z485 u14 14),Z5051,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1444,Z5758,Z1444,Z1444⟩,⟨(R u45 Z2310 45),(R Z7591 u85 85),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u81 Z4102 81)⟩,⟨⟨Z767,Z5303,Z767,Z767⟩,⟨(R u127 Z1618 127),(R Z6797 u83 83),(R u127 Z1618 127),(R u127 Z1618 127)⟩,(R u64 Z2858 64),(R u81 Z4502 81)⟩,⟨⟨Z1112,Z5451,Z1112,Z1112⟩,⟨Z1956,(R Z7119 u89 89),Z1956,Z1956⟩,Z3393,Z4809⟩⟩,⟨⟨⟨Z300,Z4973,Z300,Z300⟩,⟨Z1310,(R Z5629 u90 90),Z1310,Z1310⟩,⟨Z2177,(R Z7425 u82 82),Z2177,Z2177⟩,Z3793⟩,⟨⟨(R Z588 u16 16),Z5219,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,Z5807,Z1467,Z1467⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z7688 u89 89),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,(R u81 Z4254 81)⟩,⟨⟨(R u78 Z819 78),(R Z5348 u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1674 u128 128),(R Z6920 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,Z2962,(R u81 Z4638 81)⟩,⟨⟨Z1163,Z5484,Z1163,Z1163⟩,⟨Z2006,(R Z7194 u82 82),Z2006,Z2006⟩,Z3463,(R Z4834 u90 90)⟩⟩,⟨⟨⟨Z360,Z4995,Z360,Z360⟩,⟨Z1327,Z5682,Z1327,Z1327⟩,⟨(R u107 Z2232 107),(R Z7458 u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3858⟩,⟨⟨Z617,(R Z5243 u90 90),Z617,Z617⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z6258 u16 16),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨Z2650,Z7788,Z2650,Z2650⟩,(R u81 Z4342 81)⟩,⟨⟨Z995,Z5392,Z995,Z995⟩,⟨(R u43 Z1789 43),(R Z6971 u89 89),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3092,Z4743⟩,⟨⟨Z1201,(R Z5517 u90 90),Z1201,Z1201⟩,⟨(R Z2048 u111 111),Z7257,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3566,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4928,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1224,Z5573,Z1224,Z1224⟩,⟨Z2068,(R (R Z7329 u16 16) u85 85),Z2068,Z2068⟩,Z3639⟩,⟨⟨Z393,Z5025,Z393,Z393⟩,⟨Z1420,Z5733,Z1420,Z1420⟩,⟨(R u107 Z2271 107),(R Z7541 u83 83),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u81 Z4026 81)⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z5278,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1601,Z6534,Z1601,Z1601⟩,(R Z2811 u63 63),(R (R u81 Z4438 81) u90 90)⟩,⟨⟨Z1044,(R Z5434 u90 90),Z1044,Z1044⟩,⟨Z1883,(R Z7083 u83 83),Z1883,Z1883⟩,(R u64 Z3284 64),Z4789⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4954,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1246,(R Z5609 u90 90),Z1246,Z1246⟩,⟨Z2093,(R (R (R Z7400 u82 82) u83 83) u89 89),Z2093,Z2093⟩,Z3712⟩,⟨⟨(R u43 Z519 43),Z5204,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1448,Z5768,Z1448,Z1448⟩,⟨(R u109 Z2326 109),(R Z7602 u85 85),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u81 Z4194 81)⟩,⟨⟨(R u78 Z804 78),Z5329,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u64 Z1634 64),Z6820,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u118 Z2867 118),(R u81 Z4534 81)⟩,⟨⟨Z1149,Z5458,Z1149,Z1149⟩,⟨(R Z1969 u54 54),Z7139,(R Z1969 u54 54),(R Z1969 u54 54)⟩,Z3412,Z4816⟩⟩,⟨⟨⟨Z320,(R Z4979 u90 90),Z320,Z320⟩,⟨Z1314,(R Z5643 u90 90),Z1314,Z1314⟩,⟨(R Z2203 u110 110),(R (R Z7435 u82 82) u89 89),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3800⟩,⟨⟨Z596,Z5229,Z596,Z596⟩,⟨Z1477,Z5832,Z1477,Z1477⟩,⟨(R u49 Z2525 49),(R Z7700 u89 89),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u81 Z4270 81)⟩,⟨⟨Z894,Z5364,Z894,Z894⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6934 u82 82),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2999,(R u81 Z4678 81)⟩,⟨⟨Z1167,Z5491,Z1167,Z1167⟩,⟨Z2021,(R Z7209 u83 83),Z2021,Z2021⟩,Z3488,Z4842⟩⟩,⟨⟨⟨Z372,Z5002,Z372,Z372⟩,⟨Z1362,Z5699,Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R (R Z7491 u83 83) u85 85),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3863⟩,⟨⟨(R u45 Z634 45),Z5250,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z6350 u83 83) u85 85),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,Z2671,(R u81 Z4358 81)⟩,⟨⟨Z1000,Z5403,Z1000,Z1000⟩,⟨Z1849,Z6992,Z1849,Z1849⟩,(R Z3099 u128 128),Z4748⟩,⟨⟨Z1206,Z5529,Z1206,Z1206⟩,⟨Z2052,(R (R Z7295 u16 16) u82 82),Z2052,Z2052⟩,Z3578,Z4869⟩⟩⟩,⟨⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨Z1233,(R Z5587 u90 90),Z1233,Z1233⟩,⟨Z2078,(R Z7334 u16 16),Z2078,Z2078⟩,Z3654⟩,⟨⟨Z397,Z5032,Z397,Z397⟩,⟨Z1425,Z5740,Z1425,Z1425⟩,⟨(R u107 Z2275 107),(R Z7572 u85 85),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u81 Z4054 81)⟩,⟨⟨(R Z747 u16 16),Z5285,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1607 127),(R Z6769 u16 16),(R u127 Z1607 127),(R u127 Z1607 127)⟩,Z2823,(R (R u81 Z4454 81) u90 90)⟩,⟨⟨Z1097,(R Z5439 u90 90),Z1097,Z1097⟩,⟨Z1887,(R Z7095 u85 85),Z1887,Z1887⟩,Z3326,Z4796⟩⟩,⟨⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z1250,(R Z5617 u90 90),Z1250,Z1250⟩,⟨Z2099,(R (R Z7411 u82 82) u85 85),Z2099,Z2099⟩,Z3719⟩,⟨⟨(R u107 Z548 107),Z5210,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1458,Z5779,Z1458,Z1458⟩,⟨(R u45 Z2334 45),(R Z7635 u89 89),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u81 Z4210 81)⟩,⟨⟨Z808,Z5333,Z808,Z808⟩,⟨Z1652,Z6849,Z1652,Z1652⟩,Z2876,(R u81 Z4558 81)⟩,⟨⟨Z1153,Z5473,Z1153,Z1153⟩,⟨Z1976,(R (R Z7173 u16 16) u82 82),Z1976,Z1976⟩,Z3432,Z4823⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z4983 u90 90),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1318,Z5659,Z1318,Z1318⟩,⟨(R u43 Z2214 43),(R (R Z7442 u82 82) u89 89),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3825⟩,⟨⟨Z607,(R Z5235 u90 90),Z607,Z607⟩,⟨(R (R Z1516 u85 85) u125 125),Z5863,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u49 Z2532 49),Z7736,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u81 Z4302 81)⟩,⟨⟨Z941,Z5369,Z941,Z941⟩,⟨Z1755,(R Z6940 u82 82),Z1755,Z1755⟩,(R u127 (R u107 Z3044 107) 127),(R u81 Z4710 81)⟩,⟨⟨Z1183,Z5499,Z1183,Z1183⟩,⟨Z2032,Z7232,Z2032,Z2032⟩,Z3498,Z4850⟩⟩,⟨⟨⟨Z380,Z5006,Z380,Z380⟩,⟨Z1382,Z5711,Z1382,Z1382⟩,⟨(R u43 Z2243 43),(R Z7503 u83 83),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3881⟩,⟨⟨(R u78 Z698 78),Z5260,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R Z6406 u85 85) u89 89),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,(R (R Z2675 u114 114) u115 115),(R u81 Z4382 81)⟩,⟨⟨Z1005,(R Z5418 u90 90),Z1005,Z1005⟩,⟨Z1858,Z7004,Z1858,Z1858⟩,(R Z3104 u128 128),(R Z4771 u90 90)⟩,⟨⟨Z1211,Z5539,Z1211,Z1211⟩,⟨Z2056,(R (R Z7302 u16 16) u82 82),Z2056,Z2056⟩,Z3594,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4921,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1216,Z5548,Z1216,Z1216⟩,⟨Z2061,(R (R Z7310 u16 16) u83 83),Z2061,Z2061⟩,Z3616⟩,⟨⟨Z385,Z5013,Z385,Z385⟩,⟨(R (R Z1410 u83 83) u89 89),Z5720,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u43 Z2248 43),(R (R Z7517 u83 83) u89 89),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u81 Z3990 81)⟩,⟨⟨(R u78 Z708 78),Z5268,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1577,(R Z6430 u85 85),Z1577,Z1577⟩,(R u126 (R u118 Z2775 118) 126),(R u81 Z4402 81)⟩,⟨⟨Z1034,Z5424,Z1034,Z1034⟩,⟨Z1870,(R Z7056 u16 16),Z1870,Z1870⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z4776⟩⟩,⟨⟨⟨Z184,Z4945,Z184,Z184⟩,⟨Z1238,(R Z5599 u90 90),Z1238,Z1238⟩,⟨Z2083,(R Z7353 u16 16),Z2083,Z2083⟩,Z3680⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨Z1430,Z5755,Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R (R Z7583 u85 85) u89 89),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u81 Z4078 81)⟩,⟨⟨Z756,Z5295,Z756,Z756⟩,⟨Z1615,(R Z6788 u82 82),Z1615,Z1615⟩,(R u64 Z2848 64),(R u81 Z4490 81)⟩,⟨⟨Z1106,Z5447,Z1106,Z1106⟩,⟨(R u109 Z1918 109),(R Z7102 u85 85),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3375,Z4805⟩⟩,⟨⟨⟨Z289,Z4968,Z289,Z289⟩,⟨Z1266,(R Z5622 u90 90),Z1266,Z1266⟩,⟨Z2155,(R (R Z7417 u82 82) u85 85),Z2155,Z2155⟩,Z3761⟩,⟨⟨Z585,Z5216,Z585,Z585⟩,⟨(R Z1463 u90 90),Z5798,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R Z2457 u16 16),Z7654,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u81 Z4234 81)⟩,⟨⟨(R u78 Z816 78),(R Z5342 u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1662,Z6895,Z1662,Z1662⟩,(R Z2891 u128 128),(R u81 Z4578 81)⟩,⟨⟨Z1160,Z5481,Z1160,Z1160⟩,⟨(R u118 Z1988 118),(R (R Z7191 u82 82) u89 89),(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z3439,(R Z4830 u90 90)⟩⟩,⟨⟨⟨Z354,(R Z4988 u90 90),Z354,Z354⟩,⟨Z1324,Z5668,Z1324,Z1324⟩,⟨(R u107 Z2228 107),(R Z7453 u82 82),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3831⟩,⟨⟨Z614,(R Z5240 u90 90),Z614,Z614⟩,⟨Z1521,(R Z6182 u85 85),Z1521,Z1521⟩,⟨Z2645,Z7776,Z2645,Z2645⟩,(R u81 Z4330 81)⟩,⟨⟨Z992,Z5378,Z992,Z992⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R Z6962 u85 85),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,Z3076,Z4740⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5514 u90 90),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2044 u111 111),Z7248,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3540,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4925,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1220,Z5563,Z1220,Z1220⟩,⟨Z2065,(R (R Z7320 u16 16) u85 85),Z2065,Z2065⟩,Z3620⟩,⟨⟨Z390,Z5018,Z390,Z390⟩,⟨Z1416,Z5728,Z1416,Z1416⟩,⟨(R u43 Z2252 43),(R Z7533 u83 83),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u81 Z4006 81)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5273,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1584,Z6458,Z1584,Z1584⟩,Z2797,(R (R u81 Z4426 81) u90 90)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5428,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1879,(R (R Z7069 u82 82) u85 85),Z1879,Z1879⟩,(R u64 Z3281 64),Z4781⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4949,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1242,(R Z5604 u90 90),Z1242,Z1242⟩,⟨Z2089,(R Z7365 u16 16),Z2089,Z2089⟩,Z3688⟩,⟨⟨(R u78 Z498 78),(R Z5195 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1445,Z5761,Z1445,Z1445⟩,⟨(R u45 Z2311 45),(R Z7597 u85 85),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u81 Z4106 81)⟩,⟨⟨(R Z772 u111 111),Z5307,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1619,(R Z6801 u83 83),Z1619,Z1619⟩,Z2859,(R u81 Z4514 81)⟩,⟨⟨(R u118 Z1137 118),Z5455,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1964 u54 54),Z7128,(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z3395,(R Z4813 u90 90)⟩⟩,⟨⟨⟨Z308,Z4974,Z308,Z308⟩,⟨Z1311,(R Z5634 u90 90),Z1311,Z1311⟩,⟨Z2178,(R Z7428 u82 82),Z2178,Z2178⟩,Z3794⟩,⟨⟨Z589,(R Z5222 u90 90),Z589,Z589⟩,⟨Z1468,Z5811,Z1468,Z1468⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z7689 u89 89),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,(R u81 Z4258 81)⟩,⟨⟨Z821,(R Z5349 u90 90),Z821,Z821⟩,⟨(R Z1675 u128 128),(R Z6922 u16 16),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R Z2968 u62 62),(R u81 Z4654 81)⟩,⟨⟨Z1164,Z5488,Z1164,Z1164⟩,⟨Z2017,(R Z7196 u82 82),Z2017,Z2017⟩,Z3464,(R Z4835 u90 90)⟩⟩,⟨⟨⟨Z363,Z4997,Z363,Z363⟩,⟨Z1330,Z5683,Z1330,Z1330⟩,⟨(R u107 Z2233 107),(R Z7459 u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3860⟩,⟨⟨Z618,(R Z5244 u90 90),Z618,Z618⟩,⟨(R u78 Z1548 78),(R (R Z6298 u82 82) u85 85),(R u78 Z1548 78),(R u78 Z1548 78)⟩,Z2651,(R u81 Z4346 81)⟩,⟨⟨Z996,Z5393,Z996,Z996⟩,⟨(R u107 Z1815 107),Z6972,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z3093,Z4744⟩,⟨⟨Z1202,(R Z5518 u90 90),Z1202,Z1202⟩,⟨Z2049,Z7263,Z2049,Z2049⟩,Z3572,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4929,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1228,Z5577,Z1228,Z1228⟩,⟨Z2069,(R (R Z7330 u16 16) u85 85),Z2069,Z2069⟩,Z3641⟩,⟨⟨Z394,Z5026,Z394,Z394⟩,⟨Z1421,Z5734,Z1421,Z1421⟩,⟨(R u107 Z2272 107),(R (R Z7567 u85 85) u89 89),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u81 Z4030 81)⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z5279,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R u127 Z1602 127),Z6722,(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R Z2812 u63 63),(R (R u81 Z4442 81) u90 90)⟩,⟨⟨(R Z1065 u17 17),(R Z5435 u90 90),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1884,(R (R Z7084 u83 83) u89 89),Z1884,Z1884⟩,(R u64 (R (R Z3287 u62 62) u63 63) 64),Z4791⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4955,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1247,(R Z5610 u90 90),Z1247,Z1247⟩,⟨Z2094,(R (R Z7401 u82 82) u83 83),Z2094,Z2094⟩,Z3713⟩,⟨⟨(R u43 Z522 43),Z5205,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1449,Z5770,Z1449,Z1449⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z7607 u85 85),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,(R u81 Z4198 81)⟩,⟨⟨(R u78 Z805 78),Z5330,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u64 Z1640 64),Z6824,(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u118 Z2869 118),(R u81 Z4538 81)⟩,⟨⟨Z1150,Z5459,Z1150,Z1150⟩,⟨Z1970,Z7140,Z1970,Z1970⟩,Z3413,Z4818⟩⟩,⟨⟨⟨Z335,(R Z4980 u90 90),Z335,Z335⟩,⟨Z1315,(R Z5644 u90 90),Z1315,Z1315⟩,⟨(R Z2204 u110 110),(R (R Z7436 u82 82) u89 89),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3818⟩,⟨⟨Z597,Z5230,Z597,Z597⟩,⟨Z1487,Z5839,Z1487,Z1487⟩,⟨(R u49 Z2526 49),(R Z7703 u89 89),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u81 Z4274 81)⟩,⟨⟨(R Z906 u17 17),Z5365,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1731,(R (R Z6935 u82 82) u89 89),Z1731,Z1731⟩,(R u43 Z3009 43),(R u81 Z4682 81)⟩,⟨⟨Z1172,Z5494,Z1172,Z1172⟩,⟨Z2025,(R (R Z7216 u85 85) u89 89),Z2025,Z2025⟩,Z3493,Z4844⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5003,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1365,Z5708,Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R (R Z7492 u83 83) u85 85),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3866⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5252,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1559 78),(R Z6354 u83 83),(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2672,(R (R u81 Z4370 81) u90 90)⟩,⟨⟨Z1001,Z5408,Z1001,Z1001⟩,⟨Z1850,Z6995,Z1850,Z1850⟩,(R Z3100 u128 128),Z4768⟩,⟨⟨Z1207,Z5536,Z1207,Z1207⟩,⟨Z2053,(R (R (R Z7296 u16 16) u82 82) u89 89),Z2053,Z2053⟩,Z3589,Z4872⟩⟩⟩,⟨⟨⟨⟨Z160,Z4933,Z160,Z160⟩,⟨Z1234,(R Z5588 u90 90),Z1234,Z1234⟩,⟨Z2079,(R Z7341 u16 16),Z2079,Z2079⟩,Z3656⟩,⟨⟨Z398,Z5033,Z398,Z398⟩,⟨Z1426,Z5743,Z1426,Z1426⟩,⟨(R u107 Z2276 107),(R (R Z7578 u85 85) u89 89),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u81 Z4062 81)⟩,⟨⟨(R Z748 u16 16),Z5288,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1608 127),(R Z6770 u16 16),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u127 Z2833 127),(R (R u81 Z4458 81) u90 90)⟩,⟨⟨Z1098,(R Z5440 u90 90),Z1098,Z1098⟩,⟨Z1888,(R Z7097 u85 85),Z1888,Z1888⟩,Z3335,Z4799⟩⟩,⟨⟨⟨Z263,Z4961,Z263,Z263⟩,⟨Z1251,(R Z5618 u90 90),Z1251,Z1251⟩,⟨Z2100,(R (R (R Z7412 u82 82) u85 85) u89 89),Z2100,Z2100⟩,Z3756⟩,⟨⟨(R u107 Z557 107),Z5211,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1459,Z5783,Z1459,Z1459⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7637 u89 89),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u81 Z4214 81)⟩,⟨⟨Z809,Z5335,Z809,Z809⟩,⟨Z1653,Z6850,Z1653,Z1653⟩,(R u118 Z2878 118),(R u81 Z4562 81)⟩,⟨⟨Z1154,Z5474,Z1154,Z1154⟩,⟨(R u118 Z1979 118),(R (R Z7177 u16 16) u89 89),(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z3433,(R Z4826 u90 90)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4984 u90 90),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1319,Z5660,Z1319,Z1319⟩,⟨(R u43 Z2223 43),(R Z7444 u82 82),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3826⟩,⟨⟨Z608,(R Z5236 u90 90),Z608,Z608⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z5978 u85 85),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u49 Z2576 49),Z7738,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u81 Z4314 81)⟩,⟨⟨(R Z959 u17 17),Z5370,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1756,(R Z6950 u83 83),Z1756,Z1756⟩,Z3052,Z4735⟩,⟨⟨Z1184,Z5500,Z1184,Z1184⟩,⟨Z2034,(R Z7238 u89 89),Z2034,Z2034⟩,Z3500,Z4851⟩⟩,⟨⟨⟨Z381,Z5007,Z381,Z381⟩,⟨Z1383,Z5713,Z1383,Z1383⟩,⟨(R u43 Z2244 43),(R Z7507 u83 83),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3892⟩,⟨⟨(R u78 Z699 78),Z5262,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1572,(R Z6410 u85 85),Z1572,Z1572⟩,(R (R Z2676 u114 114) u115 115),(R u81 Z4386 81)⟩,⟨⟨Z1007,Z5419,Z1007,Z1007⟩,⟨Z1859,Z7006,Z1859,Z1859⟩,(R u126 (R u118 Z3202 118) 126),Z4772⟩,⟨⟨Z1212,Z5542,Z1212,Z1212⟩,⟨Z2057,(R (R Z7305 u16 16) u82 82),Z2057,Z2057⟩,Z3604,Z4885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19086 ok19086)
