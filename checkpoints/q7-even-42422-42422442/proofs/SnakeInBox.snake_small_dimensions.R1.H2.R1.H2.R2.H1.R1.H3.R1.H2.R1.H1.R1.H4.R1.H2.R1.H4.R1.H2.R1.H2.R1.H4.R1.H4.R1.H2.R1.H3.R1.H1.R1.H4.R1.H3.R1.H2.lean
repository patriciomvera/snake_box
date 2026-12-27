import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 1071957877122252856) (lf 57349)) (node (lf 1315106069458231330) (lf 131948912074810) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128107132035269) (lf 918821190502973470) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1144027563506499662) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 3457359) (lf 8707691961886615994416) (lf 110510650499207)) (node (lf 1342130965958639626) (lf 11275468840) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192783) (lf 7600959370658021179432) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 950356289404665892) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 88520417992841) (lf 3375485) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476094877844) (lf 1008919575893114958) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728711) (lf 13825441870) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 936836692550746120) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573011789929414664) (lf 819744752982736926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833759) (lf 7600959361861928157208) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 954873077803057210) (lf 794719) (lf 794719)) (node (lf 1711436586065756252) (lf 792721504877281294) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1597579) (lf 3244331) (lf 1062977066146562152) (lf 1597579)) (node (lf 15503646887) (lf 954875284275494988) (lf 15503646887) (lf 15503646887)) (node (lf 15772278987) (lf 8855355976573503766558) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 950373879711924232) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767399558) (lf 3391835) (lf 8707908139066776682552) (lf 7379454317793767399558)) (node (lf 12819193999) (lf 13422952520) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556937) (lf 12214288438) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 1004407182319927344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252850316) (lf 83572547674136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 711652307900809240) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 17046683772) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 7010555456314998652936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302683) (lf 918841537642201128) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 8855392002071987912728) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 1008922871206674490) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099733975230) (lf 828750302298963988) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 6789194542823244169252) (lf 11074084997)) (node (lf 31338833158153) (lf 1117024659922944112) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 1144001175227432990) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 122606285078542) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 3178857) (lf 1153055660595642472) (lf 1155085)) (node (lf 1369155863667154984) (lf 1116992772810670134) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1745107) (lf 15033172026) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 1062972119954849848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 123158389719136) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 109961363914776) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 1144014369366474806) (lf 761883) (lf 761883)) (node (lf 66528440393785) (lf 8707908112678497615880) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302559) (lf 13691543628) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 756691607138664478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1117004865827602496) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8781587009179482718228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8781713118765142343716) (lf 10134560903)) (node (lf 97318121808009) (lf 954846693550620696) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465414) (lf 819747499480105000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 122606687879206) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 3178869) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089971177395601554) (lf 123154966773824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 116561655005256) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 140753462091886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 1008889885857701912) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 83567179153432) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 9150539923744552026166) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360920) (lf 1071944681640542220) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 123705863954577) (lf 100066497347638) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259987013) (lf 7379517371482252951582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 136347764326464) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 140748629737510) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 936853186835775550) (lf 548875)) (node (lf 11342749829) (lf 139648916504634) (lf 11342749829) (lf 11342749829)) (node (lf 128107132035209) (lf 1116979577060065310) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 1117009264142909524) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 3391829) (lf 8781505959779352690736) (lf 92918464454789)) (node (lf 12819243179) (lf 900812294115098664) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192777) (lf 900812292772921384) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957302001868) (lf 1004410480049553444) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 114910844559503) (lf 3473789) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508531) (lf 1008922874427998292) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826967) (lf 136353669906516) (lf 1826967) (lf 1826967)) (node (lf 136905641320661) (lf 140748226887688) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101715094462601) (lf 954852741804097566) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047669808) (lf 9371846792941266337816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 109959484866618) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 6272631653468280750094) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3211569) (lf 1099008062188847212) (lf 872488965)) (node (lf 26940786663461) (lf 112163273277516) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 9150512888952648220702) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 1004380791624548364) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3408225) (lf 1153051259327840312) (lf 2885787659)) (node (lf 16040583335) (lf 15033565280) (lf 16040583335) (lf 16040583335)) (node (lf 132505178579089) (lf 113261912113206) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 1004417077924724784) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 107212988088350) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8264852997332330070040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 927841584031416374) (lf 15101272277) (lf 15101272277)) (node (lf 113039213253971786519593014) (lf 7674647250169005228040) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10671579275) (lf 107213659013160) (lf 10671579275) (lf 10671579275)) (node (lf 46734412128261) (lf 9371954879332323426328) (lf 46734412128261) (lf 46734412128261)) (node (lf 8302034753247350751392) (lf 1144030862041055290) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358969585) (lf 1062937482922655764) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 8707655926492527198244) (lf 13221601413)) (node (lf 57728186064937) (lf 136352529088632) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886822541) (lf 109962437656616) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 1004403881503293454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482449645572) (lf 3178861) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879653521) (lf 109960827043898) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 17046683706) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 1004410481794383934) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876933) (lf 10939924604) (lf 10268876933) (lf 10268876933)) (node (lf 11511308765289750265880) (lf 123155503644696) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 614427) (lf 900819989354315830) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 720654015100207116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 10603724830) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 1117005965339246656) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 765702107344224292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 128104447385737) (lf 83572548403224) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967755) (lf 918826688061063208) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 122607493185586) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3309941) (lf 9731956871) (lf 9731956871)) (node (lf 1466517) (lf 139647641436224) (lf 1466517) (lf 1466517)) (node (lf 974931) (lf 13422788680) (lf 974931) (lf 974931)) (node (lf 7986913395) (lf 7231754255613330292744) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 954846689523875864) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 9371954895824997842998) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302006923448) (lf 6494001588452941152268) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 123705863905425) (lf 918841538581725238) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874309) (lf 819742001921966110) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8265096218100487585864) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 828759099197292592) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 140750240350270) (lf 1335429)) (node (lf 10846928731713944436742) (lf 918844288233209928) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262138234951729288) (lf 7600959365160463040542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1144046255204171888) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001391241) (lf 3539285) (lf 9003074054247129382960) (lf 92919001391241)) (node (lf 11879637135) (lf 1008898685172187176) (lf 11879637135) (lf 11879637135)) (node (lf 132505178595533) (lf 8265096200508301541416) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 1004399485067329574) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559501) (lf 3383707) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 1144037460319125600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 136354475212896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 8560027915313891016712) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576596) (lf 1080971123556745246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926222979120) (lf 9150503878454858579992) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 1080976068271767610) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 8707655914397899292686) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 6494001601647080685604) (lf 1409392645)) (node (lf 31339370061863) (lf 1117009268907638868) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551661581) (lf 9150539910550412492830) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 1004403881369075724) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3514795) (lf 8781587032269226901566) (lf 9597722763)) (node (lf 1071961176731369638) (lf 17046831230) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353681) (lf 136351656640566) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 1099000916437008432) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074117) (lf 107214598701110) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 92369177608216) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 100063880101942) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 7674728314962298044424) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269901) (lf 548922) (lf 1269901) (lf 1269901)) (node (lf 117111747322053) (lf 92369580261406) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1144037459110920250) (lf 843877) (lf 843877)) (node (lf 141304291852528) (lf 7674638249566820237332) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8560118002699601379364) (lf 1105927)) (node (lf 101716168335525) (lf 756688309945958424) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707800064226900869260) (lf 123156577386536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 87970863013908) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3162479) (lf 9731940485) (lf 9731940485)) (node (lf 131953274978448) (lf 123154966773818) (lf 131953274978448) (lf 131953274978448)) (node (lf 102762974726248130400632852) (lf 14227767360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 1071979319612260414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1745045) (lf 878294296514854936) (lf 1745045) (lf 1745045)) (node (lf 101717107875993) (lf 139648178307096) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 918834387863830582) (lf 1810635) (lf 1810635)) (node (lf 141303956300021) (lf 8781289767206029213708) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8191210140627843104910) (lf 16107044931) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181895) (lf 116558836432926) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 1117009263874179136) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 936838893184614436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 8781695105466144456742) (lf 40133852209159)) (node (lf 128105521160329) (lf 86871082745886) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 1116985074618155048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722712141) (lf 122608298491966) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892722831) (lf 3408249) (lf 13892722831) (lf 13892722831)) (node (lf 1515669) (lf 1117002668415320136) (lf 1515669) (lf 1515669)) (node (lf 581655) (lf 123158993305676) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 720654014831771656) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 1143997876691820568) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 1143997876692008984) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 109955995140154) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 8781442889593360089100) (lf 8389615723) (lf 8389615723))) (node (node (lf 352291) (lf 1080971125167358006) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 927828389891883038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 1117002667073142856) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 1098975076840013872) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1044949473497514064) (lf 1335431)) (node (lf 12282306727) (lf 1117002671837872200) (lf 12282306727) (lf 12282306727)) (node (lf 5302231115) (lf 900806795214782494) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1004393985495842824) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 3473751) (lf 1153029269094957112) (lf 6198790635083801870468)) (node (lf 16040468623) (lf 1144006673993547816) (lf 16040468623) (lf 16040468623)) (node (lf 114912858284177) (lf 9371954888128416448552) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 1004399485335765034) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844690577) (lf 3506559) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015777091751) (lf 136349106536568) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 16107143280) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 107212987924510) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8265069170114444247064) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 954876376337989690) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 7674728318260832927758) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 57727112241161) (lf 1117015865977405536) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1080950780309930014) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1044957718492545036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3228003) (lf 8781695128555888640080) (lf 10403045515)) (node (lf 1071961176328683662) (lf 927841588460765238) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855446076609906933904) (lf 13422362682) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 1004410481391730744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678052057092) (lf 109964250185800) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772715033) (lf 756688308603781144) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 954863182198341686) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 8707800026287440527368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1810593) (lf 548928) (lf 1810593) (lf 1810593)) (node (lf 117111747289221) (lf 7527028273677414498334) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 954873077803057216) (lf 942183) (lf 942183)) (node (lf 141303889133792) (lf 7674674278363839266836) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 8560226089090658467876) (lf 2617368583)) (node (lf 97318121824393) (lf 83572547911704) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 139649252048936) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1004407180440879124) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 139647641436218) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834406036) (lf 1015872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 140753059438696) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 7822239225953552613400) (lf 16711622825) (lf 16711622825)) (node (lf 1826971) (lf 927841587118587958) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 1153002877862707212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805829777) (lf 16644595832) (lf 10805829777) (lf 10805829777)) (node (lf 13490512007) (lf 10604216350) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 1144037459110920256) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 140748495519780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098481635332) (lf 3490125) (lf 8707664940288851722288) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 1080950781652107294) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412365) (lf 1116985074618204200) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 134155385176180) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892837519) (lf 3506553) (lf 13892837519) (lf 13892837519)) (node (lf 1351829) (lf 1117004867438575692) (lf 1351829) (lf 1351829)) (node (lf 1827033) (lf 139651667968076) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 720657313366704136) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31337759301653) (lf 10603487262) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823216705567) (lf 1080947480969347096) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 136347495432250) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 7674728317161321299980) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400995) (lf 116553870164003) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 1116979577060016158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 9371954907919625748556) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 882806692772347960) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 1098979474886524984) (lf 155653)) (node (lf 10773348921001831055364) (lf 136350381572154) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 954849988058808350) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 8855446078252865290324) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325703) (lf 3490127) (lf 1153022671488221232) (lf 92919001325703)) (node (lf 10994736881380117200906) (lf 819747500822282280) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395977) (lf 7822320299542938452008) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 1004399484933111844) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 1080977169931173966) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 139651802185806) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 1044923083607834632) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988180) (lf 878301993499017246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 7822320290746845429784) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 1008916274136809530) (lf 778319) (lf 778319)) (node (lf 1711436586065690716) (lf 855771899660582926) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597587) (lf 3260715) (lf 1071984265401319528) (lf 1597587)) (node (lf 15503515783) (lf 1008918479804039244) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 9150503881753393463326) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 1004417075240370184) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767399556) (lf 3490139) (lf 1153049060304551992) (lf 7379454317793767399556)) (node (lf 16040583339) (lf 13691387980) (lf 16040583339) (lf 16040583339)) (node (lf 114912724066449) (lf 12214337590) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114734831) (lf 950367285326413872) (lf 17114734831) (lf 17114734831))) (node (node (lf 7674638256168252850312) (lf 89620399390744) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418983) (lf 711652308303462424) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 100059853570102) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 7674638242969750470664) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269907) (lf 954870334661230632) (lf 1269907) (lf 1269907)) (node (lf 55531042054213) (lf 954846692208443416) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345441441) (lf 1080980466318344250) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099197104318) (lf 882793497827508244) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 57728185999397) (lf 1117024662070427760) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 100066832859176) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 1004392886386851854) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 147335430619140) (lf 3211625) (lf 147335430619140) (lf 147335430619140)) (node (lf 167133284016168) (lf 100065222819894) (lf 167133284016168) (lf 167133284016168)) (node (lf 1728707) (lf 16107044922) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 140749837066296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876933) (lf 131954482741360) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 112160387203096) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 7822320307239519846454) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 8781695088973470040072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960965571011592206) (lf 13691805772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 9371702681051725103134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 112158508154944) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9002947938064399990804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 6789194543922755797030) (lf 11208302727)) (node (lf 128104984289445) (lf 1008889889079164952) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 9371765736944066543656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 122606956314666) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 1515699) (lf 131951059927104) (lf 1515699) (lf 1515699)) (node (lf 974937) (lf 123158724870216) (lf 974937) (lf 974937)) (node (lf 141303419117745) (lf 140753864745076) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671562903) (lf 1008913529116033048) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 900803493190123544) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056347) (lf 954863184882860086) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360888) (lf 7231862344203410636812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780625) (lf 107214597996598) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 7527091324072197799966) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1144050653250650176) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 792727003643379754) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1044939577892864062) (lf 77978150488493595035746308)) (node (lf 15369314469) (lf 139651063988282) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443769540) (lf 86869740617758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 1144030862041382996) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 3424597) (lf 8707800048277673082928) (lf 110510650499205)) (node (lf 11879669903) (lf 918826692624613416) (lf 11879669903) (lf 11879669903)) (node (lf 12396716473473078755400) (lf 8265060171711282511912) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 1004417077119418404) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3506557) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638441930791) (lf 116557897236564) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 14228095060) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 6125057697579801018376) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715631349897) (lf 954870333990141982) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028280) (lf 7822338305145354944536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 1144024264971190330) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 8560027918612425900046) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 140753327358060) (lf 1409359877)) (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 927828392979054622) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 122606285062156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 3440993) (lf 1153052358839484472) (lf 2885804043)) (node (lf 16040386703) (lf 16107307120) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353737) (lf 116560447045686) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 1044951123838697520) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 107213659177000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 9150296712871999160344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 954863182198292534) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 7674674271766769500168) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805797005) (lf 1144021519011135528) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 1080947481775046680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 1080987063388209210) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304358969569) (lf 140748226986004) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1153018272636338212) (lf 13221666949)) (node (lf 57727649128457) (lf 1144050657881211000) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629901) (lf 112161460944936) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150634525732254580904) (lf 1004407180038225934) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 147339658502148) (lf 3244397) (lf 147339658502148) (lf 147339658502148)) (node (lf 16174686377) (lf 112159850332218) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 13422362688) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1004417078864248894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441557) (lf 13087408252) (lf 14295441557) (lf 14295441557)) (node (lf 12416639145) (lf 131951596797976) (lf 12416639145) (lf 12416639145)) (node (lf 1007643) (lf 9371846809433940754486) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 6051171644292049518604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912811079) (lf 109961766567966) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 113258019799104) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 792723705108496420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 101716705222793) (lf 1143997877900525592) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125297862) (lf 954855485616898088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 101165807853624) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 2007219) (lf 927851484065415240) (lf 2007219) (lf 2007219)) (node (lf 679959) (lf 139651399532616) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 7674476113383164837896) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 1116999920173121560) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 1008889885857628184) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1080963974449463350) (lf 6510321741) (lf 6510321741)) (node (lf 9445854496202495295672) (lf 6789194529629104635916) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1008894837821472912) (lf 954870335600754742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1008916276016054344) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 936845490254381104) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 936856485370658884) (lf 1597573)) (node (lf 10847144912192706764834) (lf 954873085252239432) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443769480) (lf 7822320294045380313118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1004380791356112904) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 3359063) (lf 1153051258790969392) (lf 110511187435657)) (node (lf 16040468647) (lf 1080956279210246184) (lf 16040468647) (lf 16040468647)) (node (lf 114912858316945) (lf 8855392010868080934952) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 1004403883113906214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 97317584773257) (lf 3408255) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104703966975552176150) (lf 1117024658647875696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 15033401440) (lf 1777753) (lf 1777753)) (node (lf 16712114389) (lf 8781388844198808289288) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822186296669536392) (lf 1116982328389730334) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1597507) (lf 918817895189413912) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1117004865827602490) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 7231952417295469838350) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 26940786663433) (lf 116561319788628) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 954849990743326750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 950363984375562252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3539297) (lf 1153052359242137662) (lf 10403029131)) (node (lf 1071953479747289230) (lf 100065222279222) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8855446076609906966728) (lf 12214829110) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 140752455073840) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 9664151587) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 7379454317788934766616) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 1144014369366425654) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 8560172030501967134728) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747853) (lf 1597498) (lf 10805747853) (lf 10805747853)) (node (lf 112713432342661) (lf 756691602709479454) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 1117024657037197370) (lf 876645) (lf 876645)) (node (lf 141304291852512) (lf 8560081965106489327636) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 92919941079177) (lf 10201727000) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 131952670539816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 122606285127700) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758505101) (lf 3244399) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 131951059927098) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 15033172032) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 1099000917376532542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 10939990040) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 819738698957897752) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056413) (lf 7822347328837284118582) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 6051198665889813790732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8191210140627843072142) (lf 16107724912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 123155906297886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 116556554731584) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1044925284241702948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164741) (lf 3391821) (lf 8560081977201117233194) (lf 22541666164741)) (node (lf 6789194545579406164104) (lf 86871082795038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092016033906830) (lf 92367298707496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792478797) (lf 114359947485264) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 2007225) (lf 109960827469896) (lf 2007225) (lf 2007225)) (node (lf 974871) (lf 131955086458956) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 7231763262812585050120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 1143997876692082712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956063) (lf 900803493190172696) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 116553870213178) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 7231952416195958210572) (lf 8389615675) (lf 8389615675))) (node (node (lf 417827) (lf 1116999922186387510) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 954849988058759198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1144024264971616328) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 828760198708920370) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1062963872007028816) (lf 1597575)) (node (lf 100616656707719) (lf 109964250021960) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893214411) (lf 9371846796239801221150) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 1004399483054063624) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 8707800052675719594040) (lf 7379382255801213173892)) (node (lf 12819194023) (lf 12214992950) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353743) (lf 9150666016837537234984) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 1004407181917274154) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 1144050654458658936) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 139654083887216) (lf 5973385241) (lf 5973385241)) (node (lf 8121147507) (lf 8560036922513145774088) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595987) (lf 1144021518340046878) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 8855364980474223640600) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1117005965339246650) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953151) (lf 8707908115977032499214) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7674611236765148987428) (lf 4630814725)) (node (lf 31339370061861) (lf 123158389555296) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 9372026940224896368670) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 1062972117002059788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3260771) (lf 1153049061915164752) (lf 11476787339)) (node (lf 1450033) (lf 954863186225037366) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 13690830906) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 950373882933149752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 112163273441356) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 100065759117336) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 1008906378532094006) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968363702) (lf 8781587002582412951560) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220749) (lf 1597504) (lf 1220749) (lf 1220749)) (node (lf 125907840311429) (lf 7822176178857304195102) (lf 125907840311429) (lf 125907840311429)) (node (lf 876611) (lf 1008916274136809536) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 8781587017975575740452) (lf 4764852231)) (node (lf 128104984289447) (lf 900803498022076440) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 819747495050919976) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 936830091924209684) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 3457393) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920815357025861650) (lf 109960827043904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9002984002601856041108) (lf 17046683712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347121) (lf 1099008066416705644) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080563219) (lf 918841536568459288) (lf 2080563219) (lf 2080563219)) (node (lf 16711622809) (lf 8264961083723387158552) (lf 16711622809) (lf 16711622809)) (node (lf 2056403) (lf 9371873831031705026614) (lf 2056403) (lf 2056403)) (node (lf 141303956185305) (lf 747685508469276684) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15100813471) (lf 1335420) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 139648580960286) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1117024657037197376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 792724804620124198) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 7010591507102250238000) (lf 9740205152082650513412)) (node (lf 8560118009301034107016) (lf 1116979578671136798) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843434573) (lf 92367298756648) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 17181179987) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600770206283894702214) (lf 3539321) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2007205) (lf 112159850725452) (lf 2007205) (lf 2007205)) (node (lf 1777863) (lf 123159127523406) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 7674512142180183867400) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301641) (lf 10940039198) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823216672799) (lf 83571205734424) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 8322023482) (lf 14832804045) (lf 14832804045)) (node (lf 139654823035114) (lf 8781587004781436207116) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1466531) (lf 123156241842234) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 86869740568606) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 9150666037728258162766) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 936849888300892216) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 140749837697080) (lf 90119)) (node (lf 10773348921001831055364) (lf 10939760698) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906181) (lf 1008893184392560670) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 9150666041026793046100) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370119) (lf 3342673) (lf 8560145030894435418160) (lf 110511187370119)) (node (lf 128654337392778) (lf 92368640884776) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843418185) (lf 8265042157312772997160) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302051020) (lf 1004403882979688484) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 97317584773263) (lf 3416479) (lf 97317584773263) (lf 97317584773263)) (node (lf 34638441930803) (lf 1117005966950203470) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827015) (lf 123159530176596) (lf 1827015) (lf 1827015)) (node (lf 13724918087124272316500) (lf 1062937482117349384) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573028832560988168) (lf 900827138461597726) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139650796011678) (lf 8855337958876459368472) (lf 139650796011678) (lf 139650796011678)) (node (lf 1040479) (lf 1080973869248479290) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 1062937482520002574) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 140753058922600) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1080976073842098252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 918821193724297246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 1044957718224109576) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3318163) (lf 8781713129760258621496) (lf 1138699)) (node (lf 16040419471) (lf 13825605710) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353741) (lf 109963377180726) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 1004410480854859824) (lf 16175194319) (lf 16175194319))) (node (node (lf 7674638256168252833928) (lf 83572547936280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 7379409281792660979736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 900819985864540214) (lf 5973286937) (lf 5973286937)) (node (lf 8523800679) (lf 8560081958509419560968) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1008913530189774888) (lf 1269899) (lf 1269899)) (node (lf 46734143692805) (lf 9371900836136794882072) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345375905) (lf 1117009263874179130) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881518900173848766) (lf 936836693356052500) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7231916400593078714404) (lf 10000375941)) (node (lf 57727112224777) (lf 131954482577520) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 11274764328) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063176) (lf 1004393985898496014) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1207006482449645572) (lf 3260777) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 167133284139057) (lf 1144014370574942262) (lf 167133284139057) (lf 167133284139057)) (node (lf 1990867) (lf 16643981370) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 140751649833016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253525) (lf 136350381768824) (lf 1253525) (lf 1253525)) (node (lf 66524279021593) (lf 113259898847256) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 8855337975369133785142) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 1153049057083326472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 13826023502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 100066161770526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1144026463994478656) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 1153035863748902932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 8560081975002093977638) (lf 13355786375)) (node (lf 101716168319113) (lf 1080947483117223960) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 92363272175656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 116010289201200) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431691) (lf 3228021) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187379) (lf 136349106503744) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 131954818023496) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 720652915320127496) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893319) (lf 1080947480969109528) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 918817891968040984) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956932425629850) (lf 9371900852629469298742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812229816) (lf 7674584201973245181964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15100813465) (lf 900819991971561526) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874311) (lf 7822239229252087496734) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 8855355999663247949896) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 140748898172970) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1062953976402378814) (lf 1106053)) (node (lf 1026913085091496068) (lf 123156241842240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 1144001175226941470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 9150666047623862812768) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325701) (lf 3473749) (lf 8707908134668730171440) (lf 92919001325701)) (node (lf 16040468651) (lf 927833891879370792) (lf 16040468651) (lf 16040468651)) (node (lf 114912858317001) (lf 8855355982071061905448) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929871) (lf 1044957720103157796) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697043081) (lf 3539325) (lf 114908697043081) (lf 114908697043081)) (node (lf 65425170178103) (lf 1080987065535823968) (lf 65425170178103) (lf 65425170178103)) (node (lf 1630359) (lf 139652204838996) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 6493992579054663139336) (lf 16443662549) (lf 16443662549))) (node (node (lf 6789122479188201341064) (lf 1008895937332641822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028272) (lf 8265060162915189489688) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089183) (lf 954875276826345530) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 8707601871202370748430) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 140753461575790) (lf 2483101701)) (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1004392886252634124) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033287691) (lf 3473761) (lf 1153055657374416952) (lf 5033287691)) (node (lf 16040583311) (lf 16644178040) (lf 16040583311) (lf 16040583311)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 1044957720908464176) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 1335440) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 711652312329994264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1008906378532044854) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 1153022668803866632) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 475171) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 9372026936926361485336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 1117015860944044090) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358904033) (lf 7231862348601457147924) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 7674647265562168016932) (lf 13221798021)) (node (lf 57728185999369) (lf 139651063988348) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 113260972589096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 1044957718626762766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731940491) (lf 3309933) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 113259361976378) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 13690830912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 1044957721847988286) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220741) (lf 139651064135806) (lf 1220741) (lf 1220741)) (node (lf 12416639129) (lf 136349643374616) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 7822338321638029361206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 6493893502061884063756) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191075032088930599054) (lf 16107044899) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4899528711) (lf 112160789856286) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 1008922871206674496) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 828752502127525924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3490121) (lf 1153022670817132582) (lf 1122313)) (node (lf 128105521225897) (lf 756691608480841758) (lf 128105521225897) (lf 128105521225897)) (node (lf 8191291231262545068174) (lf 1008898681950650408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 101165807951928) (lf 1941613) (lf 1941613))) (node (node (lf 10671497359) (lf 3277175) (lf 10671497359) (lf 10671497359)) (node (lf 12013838485) (lf 1008916277358231624) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 113263388508236) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 8559919828922833928200) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 89620399226904) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 1080947480969297944) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 1116992771468492854) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 7231916387398939181068) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 1008913531129298998) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 86865714036766) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 9150666034429723279432) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1044931881311469616) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1062957274937262148) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1008916280780783688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 8855337962174994251806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 122606285029384) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 3408215) (lf 1153049059901898802) (lf 110512261177481)) (node (lf 12819243151) (lf 1116985076229275688) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573321) (lf 954855488301465640) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 1004407181648838694) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817673) (lf 3441023) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 131951060025456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 139653010145376) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 1153011673687425032) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576584) (lf 1116999920575774750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 9371864807339775852568) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 112158508154938) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985967) (lf 8707691943194918322190) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 57727649128487) (lf 1144030866671910996) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 9371900839435329765406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 1004407179904008204) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3162467) (lf 1153049061109858372) (lf 11476770955)) (node (lf 1071961176731369614) (lf 100065222328374) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855378520966094717072) (lf 139650191573046) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 1004407182454145074) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678253408274) (lf 10939924538) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 35737953558553) (lf 7527028270378879615000) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 900819985864589366) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 9002893888271801679880) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319061) (lf 524323) (lf 1319061) (lf 1319061)) (node (lf 117111478853765) (lf 756691603112132638) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 1144046255204073530) (lf 942181) (lf 942181)) (node (lf 141304291786976) (lf 8707655917696434176020) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 1153022670682914852) (lf 2617319431)) (node (lf 128104447402149) (lf 819738704729260056) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 136350717116456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 1004399483859370004) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758472325) (lf 3285391) (lf 13758472325) (lf 13758472325)) (node (lf 11289668611578869858322) (lf 136349106503738) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9003002018649834406084) (lf 16107044928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363505) (lf 140752455188542) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 819738699360550936) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810587) (lf 8265069186607118663734) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 6493920523659648335884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140077751713934) (lf 16644333688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 131951999451166) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1144030862041055296) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1062939682751217700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 8781695107665167712298) (lf 40133852209157)) (node (lf 8560118009301034123428) (lf 900806796556959774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 1144006672785031208) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 127558315409512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3449251) (lf 13892706443) (lf 13892706443)) (node (lf 16443187365) (lf 1144024266179592264) (lf 16443187365) (lf 16443187365)) (node (lf 103367511432038938879508502) (lf 136353133035596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 7674485120582419595272) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 954846689523925016) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 123151745286202) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 7674674273965792755724) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 107214598537270) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 1008893184392511518) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 9150539935839179931724) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 140749435043890) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1098992669026058320) (lf 1204363)) (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 7600977379558972555294) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1004403881100640264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454313395251101828) (lf 3539287) (lf 9002947957855609290808) (lf 7379454313395251101828)) (node (lf 11476983951) (lf 1179706) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573265) (lf 1080956277868068904) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735783) (lf 140752455024682) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674566190327676371080) (lf 107212987195422) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 139647641436284) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 16644014200) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 8781397851398063046664) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595979) (lf 900812289282998307) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 927825094444171288) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 113258019799098) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 8781695092272004923406) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 8781415881189735350308) (lf 9463472261)) (node (lf 26940786647049) (lf 1144037461594194016) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1116979577328959518) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 1071979316256817164) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3309923) (lf 1153055658985029712) (lf 11476885643)) (node (lf 62126769446953) (lf 1008906381753581622) (lf 62126769446953) (lf 62126769446953)) (node (lf 942163) (lf 13825065018) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 1004417078461595704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 123154966773795) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 10201022488) (lf 66524279136281) (lf 66524279136281)) (node (lf 761939) (lf 1080963973643763766) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 9002947931467330224136) (lf 2039929) (lf 2039929))) (node (node (lf 1810573) (lf 13423108168) (lf 1810573) (lf 1810573)) (node (lf 8412670172896167502018) (lf 8855193846986918133790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 109959484866624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 8781695104366632828964) (lf 4765048839)) (node (lf 128104447402121) (lf 918817896531591192) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 819747495453573160) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 140752454844436) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3482023) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282388627) (lf 112159850332224) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 112163608428616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 140753326932051) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080563207) (lf 954870333587488792) (lf 2080563207) (lf 2080563207)) (node (lf 136901614182553) (lf 819738703387082776) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728667) (lf 8265096208204882935862) (lf 1728667) (lf 1728667)) (node (lf 141303956185273) (lf 882793497290637324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357598865) (lf 1597564) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893165191) (lf 819741997492781086) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 131949717749824) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 828753601639153702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 84122371432583) (lf 3408207) (lf 7674674293757002055728) (lf 84122371432583)) (node (lf 1342104577679573002) (lf 86871083286558) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 53331750412361) (lf 1144006672785080360) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 17181696160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007189) (lf 1144026465202847820) (lf 2007189) (lf 2007189)) (node (lf 2023641) (lf 131955220676686) (lf 2023641) (lf 2023641)) (node (lf 68727597867109) (lf 828750301493657608) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759285257) (lf 10603749406) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 1143997876692058136) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 139646432968762) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 8781695091172493295628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 123158389325882) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1144001175226892318) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1080977168588996686) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 1044936279357980728) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 882809991307231294) (lf 155655)) (node (lf 1315106069256880132) (lf 13087244346) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595131529) (lf 1080950779504230430) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 9372026969911710318676) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 3375445) (lf 8707718983484380266544) (lf 84122371432581)) (node (lf 11879669927) (lf 92368640933928) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192781) (lf 8855337967672552390696) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307833233612) (lf 1004407181514620964) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114909770817679) (lf 3441021) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339772796967) (lf 113259362353230) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023647) (lf 131955623329876) (lf 2023647) (lf 2023647)) (node (lf 13724936101522781798484) (lf 1071944681372106760) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560971784) (lf 918841536971112478) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 900803496679899160) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 1117002666804314170) (lf 778271) (lf 778271)) (node (lf 1711436585663037532) (lf 6125057700878335901710) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1071986464424575084) (lf 1089541)) (node (lf 1384489) (lf 1117004870861127756) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9371864810638310735902) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 140752454746120) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3375457) (lf 9003074058645175894072) (lf 1006739467)) (node (lf 12819161231) (lf 14228258900) (lf 12819161231) (lf 12819161231)) (node (lf 123709085556881) (lf 112162400469046) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 936845485086998576) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 107212585435160) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7822131139562495524888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 918834384642457654) (lf 8120901657) (lf 8120901657)) (node (lf 8523800631) (lf 1153018270757289992) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 1080971124227833896) (lf 10671579283) (lf 10671579283)) (node (lf 55531042086981) (lf 1008889887736987672) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 116556554731578) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9408965512754617893054) (lf 1044923084413141012) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 31339370061833) (lf 1144046259834699888) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 11274813480) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063144) (lf 1004399483456716814) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1369155863667154984) (lf 9664200762) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728659) (lf 1015866) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 140752455139384) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295441557) (lf 136352529252472) (lf 14295441557) (lf 14295441557)) (node (lf 11511308769138242404392) (lf 116558433779736) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007691) (lf 9150485880549023481910) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 1153051256106614792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 14228676692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 10603675678) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 954876376337989696) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1153049057888632852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 8707655927592038826022) (lf 11208351879)) (node (lf 128105521160357) (lf 1116976280136253464) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 900812289283145768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 122607358967856) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 3277173) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466533) (lf 9664692288) (lf 1466533) (lf 1466533)) (node (lf 680007) (lf 136352864600136) (lf 680007) (lf 680007)) (node (lf 9445818464106941382832) (lf 6493884492663606050824) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 1080947480969371672) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 927825091356999704) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9150593966940080570422) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 8781388846397831544844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813457) (lf 900827140072210486) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 8855256897381701435422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 9371873840927309676616) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 801737501433020464) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1071961175657136190) (lf 1138821)) (node (lf 1368103) (lf 123158389325888) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 7527172388865490616350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1117024657305698416) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 3490133) (lf 8781713125362212110384) (lf 110511187370117)) (node (lf 12819243175) (lf 954855489643642920) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573325) (lf 918826691282436136) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 140752454975524) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 114909770817677) (lf 3359103) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638307680295) (lf 123154967003232) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 131956428636256) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 7674584199774221926408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969714099905612644488) (lf 1008913529518686238) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 8855355973274968883224) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 1008918473160097850) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 8781388847497343172622) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 140753864228980) (lf 4630585349)) (node (lf 57727112241189) (lf 1080980471888609364) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 8855392005370522796062) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803303) (lf 1004399483322499084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033517067) (lf 3490145) (lf 8560226103384309628990) (lf 5033517067)) (node (lf 855780697633505422) (lf 1179772) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178546321) (lf 131953610063926) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718415) (lf 1071979318672736304) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 1597584) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 9371657641756916432920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1080963973643714614) (lf 14564368537) (lf 14564368537)) (node (lf 16712130743) (lf 7674701293364533772296) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269909) (lf 1335354) (lf 1269909) (lf 1269909)) (node (lf 97926681115943859833552900) (lf 1143997876692549656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397715736690848) (lf 123153624596538) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303956250849) (lf 7674584206371291693076) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7674674287159932289060) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 711652313672171544) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 116559507521576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 140752454795278) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758472331) (lf 3342701) (lf 13758472331) (lf 13758472331)) (node (lf 132503030800529) (lf 116557896908858) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762089264516544363790356) (lf 13825065024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 1062972120357503038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 878288798956634136) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 10201563160) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 9150503894947532996662) (lf 1827037) (lf 1827037)) (node (lf 13872496542763149099064) (lf 8559928838321111941132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104918) (lf 16107462768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 113260301500446) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 1080980466318344256) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 882795697656070180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666164743) (lf 3539273) (lf 8560226090190170095654) (lf 22541666164743)) (node (lf 128104984289417) (lf 10604380190) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297806) (lf 1080956277062320168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 122607895838776) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113810124972175) (lf 3375481) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515685) (lf 1080973871396290632) (lf 1515685) (lf 1515685)) (node (lf 974919) (lf 116561923440716) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 1152998479547695112) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 107212585271320) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 83571205685272) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 1144014369366966326) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 8707655913298387664908) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 1080963977066709046) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 918821190502924318) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1080973870054113352) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 1062946279820984368) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 140750643003460) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 9150485867354883948574) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004392885984198664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3424599) (lf 7674728341350577111096) (lf 110512261243017)) (node (lf 16040583345) (lf 92368641425448) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595529) (lf 1008898683830009896) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 140752454991910) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114910844559497) (lf 3473791) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 1144046256412147824) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 136355548954736) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 6494001586253917896712) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7969822190145161560200) (lf 89620801880094) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 581699) (lf 7822347312344609701912) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 1144026463994478650) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985919) (lf 1153022669206519822) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 57728185999399) (lf 1080987068958376032) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 9150666011339979096094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 1004417075508805644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3195235) (lf 1153051260133146692) (lf 13624254603)) (node (lf 1071961176731336846) (lf 900819990696493110) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609906966672) (lf 524346) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1004407182856798264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981044251920580612) (lf 9664225338) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 7822176175558769311768) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 927841584031465526) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 8560226073697495678984) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319053) (lf 1335360) (lf 1319053) (lf 1319053)) (node (lf 125908377247941) (lf 7379454321087469649950) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 139646433460282) (lf 876647) (lf 876647)) (node (lf 1157564758855909600) (lf 1153018271562596372) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 7674701308757696561188) (lf 4764803079)) (node (lf 101716705222823) (lf 83572547862552) (lf 101716705222823) (lf 101716705222823)) (node (lf 8707854109071898083468) (lf 11275305000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1004403881905946644) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920815357227327522) (lf 9664692282) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8117540287063797563540) (lf 16643981376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1099000917779185732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 878301993096364056) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7527091320773662916632) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 9150512902146787754038) (lf 1827019) (lf 1827019)) (node (lf 141303956283577) (lf 7231790286609372577804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805829785) (lf 16643981379) (lf 10805829785) (lf 10805829785)) (node (lf 15503794375) (lf 136350046027806) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 123153624596544) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1071946882005975076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 8560090987698906873904) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 918821195066474526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523156041) (lf 1008898681950699560) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792429645) (lf 130856850292846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480967) (lf 3473785) (lf 10671480967) (lf 10671480967)) (node (lf 16443187349) (lf 1080976070419546188) (lf 16443187349) (lf 16443187349)) (node (lf 1777875) (lf 13691224140) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 1152999579059339272) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 878294296917508126) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 1008889885857677336) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 131948912050234) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 1153022669072302092) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 1080950779504181278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 954875279510765644) (lf 16443613413) (lf 16443613413)) (node (lf 3473689) (lf 855785095008075832) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 140751448309840) (lf 1335435)) (node (lf 12282290311) (lf 954875282128011340) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 7822338308443889827870) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1004407179635572744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793297612932) (lf 3359067) (lf 1153035866164822072) (lf 7379454317793297612932)) (node (lf 16040419495) (lf 1179712) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595473) (lf 1144006672785571880) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 1004403883784994864) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638247921714299016) (lf 107214597963811) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 86871619387416) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 139654620758136) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 7674611221371986198536) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959676955) (lf 900812289283219496) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 8265096191712208519192) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 1144027563506122810) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099734106334) (lf 792721505279934484) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 6567833613938326896676) (lf 10000343173)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 9372062969021915398174) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 140752454778892) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3342691) (lf 8781713156148537688168) (lf 13624500363)) (node (lf 167130062790696) (lf 1080963975791640630) (lf 167130062790696) (lf 167130062790696)) (node (lf 679955) (lf 14227767354) (lf 679955) (lf 679955)) (node (lf 62129722499121) (lf 1044957721445335096) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220755) (lf 123154966773827) (lf 1220755) (lf 1220755)) (node (lf 35737953443865) (lf 10201071640) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 100063880151094) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 1153035862943596552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990879889287708812) (lf 13423370312) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7822338331541218279556) (lf 9150341752166807830558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 954875276826345536) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8707800032884510294036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 1153049058962374692) (lf 9597689991)) (node (lf 101716705222821) (lf 927825095786348568) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028197523471) (lf 7822239234749645635624) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 122606553661476) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 3506545) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308953267) (lf 116557896908864) (lf 16308953267) (lf 16308953267)) (node (lf 729171) (lf 113263120072776) (lf 729171) (lf 729171)) (node (lf 141303419314353) (lf 140753327874156) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691241495) (lf 1008889885857439768) (lf 3691241495) (lf 3691241495)) (node (lf 1116994424628641944) (lf 9371765728147973521432) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2056395) (lf 8855392018564662329398) (lf 2056395) (lf 2056395)) (node (lf 141303956054201) (lf 1062937482385784844) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 123705863954585) (lf 17046986878) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 819741997895434270) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1144046255204073536) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1062940782262845478) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454791) (lf 3440975) (lf 8560118009296671146032) (lf 92918464454791)) (node (lf 1342130966965346338) (lf 1144001176435408926) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 62127843434569) (lf 7527172394363048755240) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 1004393987374891044) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443023509) (lf 954876380364570702) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 136353267253326) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 882793497022201864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428896601853558792) (lf 13087522846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325175) (lf 7527172385566955733016) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 918844280247222330) (lf 1810637) (lf 1810637)) (node (lf 1711436586065756268) (lf 1153002877996924942) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1315073083908046852) (lf 131948912001059) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912455614601) (lf 900806791725056030) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1117005965608026190) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 1062950677867495480) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p31601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1413f834722362072004c2e700123ca23dec6691e3e07c417c82fb1df63cf409386eb10621f02004c04704ce095479b86691e3e07c417c82fb1df63cf437585df0f821ef440e88b5050200242de47c1808e099c1288f2b04aa3cdc3a285df044e2304470862d0e0a0f7c88c426785de19a478c8f1f03e2011c1138f2b04ce0b9c7948307042620543e088330cd23c7c0f882f91df6049c16c86eb224144560f88813103a085400282808f8b0afc89d80c288af23fc3ee42678b72011c3348f191e3e07c4113845705ce0be47948efb04ce049c002912288af3c6488a8f2a84cf19a478c8f1f03e2011c11385b70b72181c1408f37103e208413387c10f8a3cac40a8835060e115c10851258cb23cea891c2d92226084242cc7bb001519a60238227049e3c8c1778f2b0cd20e1c79782f905f60b9c77d8f3d1e52049c37581f322463c6418382d910661f0440a88590425448e1778f2b049e3c8c334838705363cba334d1231e5e44943345115860e4452892c24f227e07bc8918f2f05de3cac0238227049e3c8c15182a11dea445c40987bd104e0b0489290c6a2470bbc7958047044e448c3de8813224e239478c5127a27a449c0239143008e095479b824f22823c8a8a1c219195d450614f86bb1e7544f6127913d227f02d405d811f153d44f689187bd102644f40fa8284a27b0bbc7958047044e093c33086671e761b9412a8f1903de0c2c3048212a247209c891512583ea19841425123808e089c12782bf1e45445e47280591e5e216410a48e98f7e002a473c1ef0426085418780591e5e0a8477a48598c122162472c1ef0616084c108860900b23cec1528ef48cd30a6c78c41bd816a06f40d880bf050a19a42b248cb91ca23ac46548e391c623fc461444987320f1622483c4875f0e542f484cb075d111e223843b0ac920c63de883105b1217e47e88308ff706143e9c7d30ff521661518f3a8f931c1c09c87cd11d11d6e41a88eb10411d4e30882250c8e01a4035875b0ea61442343c399078917ee46a88e6826f0aa4797404785f63cf41278f2303ea388417c82ef1df63cac09b8047041a441c2fa8f311e6e132c1248745189e445c62a413785de3cac1738f2905f23bec17d8f3d1dd600c48838f31072a17a42658137075e109c3e484311e7217ec33086868f933bac8838f3105f63cf417c8efb0062132c1738f29024e3c7c89280a905f23bec1738f29024e0bec79e86eb03e60bbc795881d1062448c14082d9225219641838f2f1e760aa478c4137824e1bac0f9885910be1ef43e488310fda239c16c8705067a04da89dc7dd227323fc41448cf9e760ab477a47cf8f9e233a89bc8fd1025232646486788193109c06451358f8a205a45fc5bd0f9e22fa899c65704fd44c632e912f8cbe1592896c81311fa209a895c1710659448e054827ca21f2054131c8ff103d093e131910f04c6448c895824ea24707c4891512ba24644a61b09114a24f0bbc8938f2a849f0bbc795824f224f0c1488a424f85f2098c12791071e620bec1738efb1e7a132c01c8f29024e0b5441891258f7a1f9c09c5123850e3c7a131c26322430bec79e42d5824e0b52366c0a90506194432c86571e763ce43668680a23f3cfc33086db0d014476418911b91fa20fa2ffc399009a17fc1e051198992132c7988399009a17fc1e1426384c63c6288bc52d09b51fbe0f782128f9b1f343f7426384c644561738f28875b23f440e426383de0be477d82ef1e56049c375830705b220c43de885911c2098c8838f31072a17a401c84cb0e0a0eb439e874507be3cdc79f86df0c99098e1778f2b060e07bc37582f91df6049c16c88330f82205411382631e6e181c1095113902a444647f8832a21f0a3c797510d9dd606cc7804457800e0b62228c4570aa21142466c8cd0fc322943f0510b8a5644262be84d890bb23ac42e510783ea01342ff820ca20b23ac405466b8bce00dc10340bf8cd602fc14248b98f8a22e42de46898aea14a42d446858d0a17043444f4192221ff2799c561089d3bb67998f4108623bb279ac0550c0e08521f4c39500760ebc1d58f3507d2132c77d4f359e7a0fa479a510398aa18946734c93993a326c37f8c92a2031c743a690f9871e23cc47a88508b4316242d185a10f3e157c2354bb7a1f22edc60b8623182943fe47b90fd91ba21aa87dc5890a6212b42d440e781ce101287cd0f9177e18845de50f98c4a189c61b464f8dba193632785bf0c9943de2c484c10a521442788c23504523c4287ac5890a661ebc2d54ea58b12123c20d846c880b06840e643fb880a0fec2884ea39d4a3a8c2884e339c6638d428850d78cc61ac220ad0d703aa06a4012440f882a13ec20746638cca198c2b250f38a72064a878c1a3034a0092877c8a921db241444450eb920a22a2874c4190869439e21184729107163428887930ac91f46348891908c21f4444144ed89e613b43c650e58b160f5420d848d08d9438e2c4849521c30f5423850df87aa162424a846ca1bb1ff448887f0a1b7161c0cf8775038e43663c68197900622c448c418d832e13fc0c640bd817a0a1286bc169034e075286ac5f10c89434e04b8410a1a3149c19e874aa19f0dbc86450cd8b0214542b48596a19706840e750c982be0712863cf3b1e721ae479150c58a42164a059c0b3016e1592861c1ed0405) (ReplayFast.packedGroup 6 0x49c17e8efa84b70a1c14991251e3d01ae1018f2f002e3ca40048f0f03da096c035830f060a3c64795828705260a4478f8f3b1dea0d8430180ab1e6e0a0c3ac8821229a23ac79c880b054501ae30082031e5e005c79480091e1e07b414d8f3b051a0a4c14c8f1f1e323bd41b0860700b202ac79b82830be21b4c41088eb102e0844113822b00d6191a14dc5b904063cbc00b8f2900123c3c0f686091e320a1c1488f1f1dea0d840558283104223ac13bc83505ad096e13b8f390536096c79d429b84063cbc00b8f2900123c3c0f6828d05260a6478f8f191dea0a241878059104244d410b425b84ee3ce41018f2f002e3ca40048f0f04b623fc404881f05123c7c1438f1905e60a6c795430b8006081a14dc0091e1e08ac334428983da0d84899425b9e7e20541018f2f00123c3c12d8f370be21b7c3aa82f31e560c2c8a48f1884b7205413b8f3904b6080c79780171e52002478781ed11ca090c78f83610f7a44ca13bc2031e5e005c79480091e1e07b41e285f704ee3cdc88f8f1f06c20a2478c82911dea02ac141882111d6202c14d824304b50a6e00490c31e1d0a261018f2f002e3ca413b8f37078a002478781ed061e08bc1099115040909de36c85f7078a080c79780171e52002478781ed0d02198478f836104ee3bac3e086cc84ef1b642fb86810cba1a147108e23036210fa133c217000a0a0a101c20304ce3c7a101c20300123c3c144829b1e4608a478c42678406002478781ed04ce23ac41082771e4608a478c82a9054e450a151c0091e1e07b4191426784ce202c151432385ee19ac77d42a380123c3c0f6876b040d099e10180091e1e17ac79e82671e4608ec12d426784060024787828f1e3208ac12dc2f31e55080e0048f0f03da096c78c829b05520a9c78f8f3b1dea450441088eb101619a2000c1ed1016205c10180010421096e12d8f1f00123c3c33485b3100e3bd447e82ad04cd096e00b8f2905463cec30488e704ab210c409401780123c3c0f682e31e56005c791823b04b6201c47e881307d23c641918f2f04aa3c7c15091171de909561918f2f07d23c6412d880711fa0b8c79580091e1e005c791823b04aa16cc46743e986463cbc12d880711fa20740048f0f03da0a6c15482a722863c7a191c25b101223fc41482e31e56002478780171e4608ec1c382be864344e4404430b86161824891425b85c63cac0048f0f002e3c8c11d8668802f005c1448f1f04b60024787828f052a44fc78c4277852e44940048f0f03da0a548a5425b802e0b8c79580091e1e08ac1478f1881931d5479f401780123c3c797801704b63cdc2f182e304ee089c190880711fa20740648f3900123c3c0f6828705223c7c77a86572279032600b822700123c3c797825b1e6e178c190880b11d61f7c1718277050e3c7c1918eeb006602a479f86db01921a12191c017044e00247878f2f04b63cdc2f18321101e229443082eb05d23cfc7108e230db61a141f481b10cba10fa190c0091e1e07b48a2425b844e0b8c795825b1e320c2c8a380091e1e07b410982110c1201648864017907e0b8c79580091e1e08ac78c82431e6e184400b81fb1c42388c2698f39229a1b642f786490a6e0bac3b2875305a20c84340868507f6197c2bf80d3089d005e0fd86ef0646005c112483f907e3cbc1718f2b166231147808c4706860dac1b68f3f18aa2ec462c87a903b20b428a3c81311fa201c0048f0f03da0bac1748f3d1df617ac01b8204908723f44038668907f3cbc17191471e7220fc78c88431e7d453636c85ef2293184412d864690871b6c17582e9031a078c0f282d10f721ed412d853b0e561d9a41fc17505c63cac0048f0f04560c2c41f83490e7a3c0479f81e50db61ee241fc1ed107e210c47e88d51026203410982110b6200041025147a28e134e0048f0f0bce0b8c79581ed04563c641488ef5050e3c7c32b80ab05022084475880b040e19ac269514780123c3c2f38f2f05c63cac0f68201100e23f4409881d228e3c7c32b914906163c64148914ba27a3bd28a4c0091e1e07b414080050156084477a82911e31451e17188e51e5545163b58204a2873cec77a91418cb244f2334c0091e1e07b4334513f9dea16ce02c81ed0b6608542d885b70402446c89e45b383da204c40a88fd11fe201c40f82010b6644f2334c2010cd207fc2f38f3d078a3ce22d0c4fb09fa168289ec0ab050144ee3f688d5101944a639791278a6e190c3b3512383da08ac10948e580123c3c14382891e323cbc11588e4a24316dc10b511b875a201a1f4c0091e1e3cf42f586810d0a17e42f784271e620fa479b5119914a218288ad137100d112e0f68206887f10fc2258564a21b3cec14c8ef4887b10f42b248318c1e176a3e0c82111d6202c103424f8156093a3dec82111d6202c1004017802e0b82160c80922720b023b5c03709a700cc8868efa878b17dc0048f0f004e00ec01b80331e623bec775839909a60f12334c1ed0bd60802133cf3b04ab182432c911484a3029c061424f83da09f209bc52b0a2101ae3ac8f2a808f01ac112400984ce19a478f80090cb23cec2db804704a23cac1738f290f7a0c1409b4009808e099c1288f2b04aa3cdc17d8f3d0e8a0b9c79480090c063cec12781368ec71d8c27e876a849f011c13382511e5619a478f81f1044e093c79183872252)) (q (ReplayFast.packedGroup 6 0xc823acc1e715011d4e866875187161c3e45786ef9162214a369c5370c7a1da2191c32311111b363b790cd0cba1a0e45386619222243a32fc5850e4e0dc43c6465d8b0a1c9c1bd878c8287050c3898c4e8ca314842cb46158f1a180648789110b7721341c545b986e6161c1fdc56d04b60f1448184e3120a22a42cb42b98e4e0dc41e2414387f60ae209dc143027600921fdc57118ad0ae615c8c470dea0bcc17583fb18ae311462887730b1215e429985ab0ea21eac3c08c5912060db41e2890509e61c9c3ff84d318862ec40b7837d065116de2c485790b550ae637a82b91762076c62883fb8ad20fea185c30b0f0116c64828902857307042d88b3103ca314415c8c568b63161c0dc81b7188e12ec37a851b02ae31140cf84d30ffa1ffc4888905110e24044508c570ae21dcc26687850a9a0e7c33684170852115462544d38b0e0dac0cf81c4887f2224218c90510cd0fee62b8c450ee61e0418590cc87d323d444543c58b0a1dbc12d878d12060c8e4828912864313440c18889120a1fca18ec1c509e61e3218dc7810b2e0c2e8758902860b1cac2c6862f0bb61de434c879e858b059c0c842b98ada2ec429d86f5188e0ae41628c4302ce1cbc182830b120a240c3c0877318890c3e260870f0cc6176a185cc470572161c29d87ff115243342cb8c4f09ca147426081c518920dcc0a38c590326084c2c683fd0a210c162b6854b0f02240c48288a9219a313c0a3819105af078c54042c58ada161c37a8713189e433445388a9122224143fe8903219e152c3c042b98b0e0cc41aa8c4306de0e2c42689110ffa433c151c19f18890a7e4588802853b1d2c14dc8af116223e2146c38b05071ff413fc911109909de0b387370651099e1b783371fed096e3b7878084ab0c043b380410bea0832127c5890d11084e295857d09ad08162bd83b109ad080e1a185270309037e3d787ab18a6315c62c86910ede1e3a064c07b102623f43ea40518c2a184c28840478e6e1e8200bc1f70c2a011a004c8f9000722c43fc40018002080c79780031e460e1c7958051002e3ca40048f0f03da0bc477d8037024e0bcc79e85eb0dd6081c16d80c790be201a000c05100063c8c1018f2f002e3ca40048f0f03da032479580c71dea000478c82ab053a3cec78f865904fe207c47f8829057e0b14113823f0d66431c79b80df1e7d00061878229057e20ac47582770001031e0018f2304063cbc00b8f2900123c3c0f680c71e320c3c1148059057e44b410840c781923cac79f820511d6031a102c0c91e563cfc02880031e46002478788211056093c15f82c51e3e089c11f86b3053e3cdc86380df8c221d742f78646818f01440018f23002e3ca40048f0f03da202c41a8669047e3cdc30880c70eba19a411385f10c8e1b5c1518f388193000c79180091e1e08ec15f83210cd1031e79e85eb0dd60a6a028c2031e5e005c79483611e3e032414f829d0006081408f8f2300123c3c7758ef5018e089c11d8f2b047e3cdc3088213218e00cc02882c5105223fc3ee825080a30024787820301923cbc00b8f2906c23c7c14e8003040a047c7918eeb1dea031c113823b1e5608fc79b861104263ce42f380a700660a7c0fc81ed06d60db479f875d04aa089402880df040e44143f242559e7218447758e211c460c6c18e825b1e6211442188a7704aa2bf212dc5f307f6192a12ac7a70ac60752109cf2f002e3ca41b08f1f03f2388c33080bd050a0054112831b03aa29bc1b58a9e818f19a40018f2304063cbc00b8f2906c23c7c064829d1dea081477580a700123c3c019829f1e76202440588ff11d620a43ef82c3018e1acc86386bb084e198479b85ef0d0508161018f2f002e3ca41b08f1f03f2388471181bc8193080c79780171e520d8478f80031e46002478781ed1e320c3c11480c91dea0a9479d860904aa084a064c0031e4600247878f190452005c79482031e5e0c3c0f6805904aa0842035c1f9016a0a12001c2031e5e005c79480091e1e07b40358f3d0bd61bac06483611e3e0a2c143828d1dea3c6479d8059061e182410b8813102a23f447f880710660b640018127040a3bec11582f11e55032600b8f2900d63cf437580091e1e17ac0f680c91e3e099c78c829104b63bd40558283104223ac405883505370c2c16d426781923c7c00b8f2900d63cf437580091e1e080c79781ed061e0b5c41b88d51032208c14d8ef505323cec32c860904cd0a6e055805922420a0a064c0171e5201ac79e86eb00123c3c1018f2f03da0a2c143828d1dea3c6479d830f00b2182416b9113042d01ae0048f0f053601ac2ee85e70bc63ce479b86d90192198434040c9853601ac1018f2f002e3ca40048f0f1e3e0d840648ef505223c6415c830f104223ac13b42b984063cbc00b8f2906c20024787829b03da09fa13bc5b503da09da064c203060a0024787829b00d6178c79b85e71e72036415c80c922990c1614d806b0b62080c79780171e52002478781ed051a0a4c14c8f1f1e323bd41b0830f00b202ac10b910f05050a6e1018f2f002e3ca40048f0f03da16dc12d8f19061e0a6c79d828d05323c7c77a836100b202ac10b881511fe207c13e429b802e3ca41018f2f04b63c6418785b70b7619440048f0f03da19643298f1f1e7207e414583c51dea016410b881511fe1efc14280a50016) (ReplayFast.packedGroup 6 0x200c5d8837302862cc42908c570ede15b415187bc82870b5c0a14837989e13044674803a21a050a3e8d10d1761050e6238f291762453c5988157028614b462790cd114e244441b41439e522ec48a78b3102ae148478f8c470bde31641b9880318861cbc2c887d10b0a050c3b38c570f6a1dbc2b686dd0c7a1b7c4728c49114e22ac48888f50ffa243c43481c90f1a03642778a810c32048409180d300da312c78c83f6a2a302cc012514f9e522ec462385ef18b20dcc4018c430fa205143b54f298b1e3ca48a5c16f06fa432a794cc470bde3164621837122962cc419a8f290eea31128a6c0f30049452e3e8853b02c6451a78fc7d10286311c78f8c510b1214cc2bc87650b561cbc0ed8c43223f447c5d84f1f988e3c7c6225149893e11c278fc7d10bde31640a1877506da3c7c5d88803033e310c18e872f12221d94453852d219a313a78fd10d02861f44802914916620cd4621872f0eca14b462790cd114e24443fe8f1f107f20fc5d84f1f8bde31643e8900522922cc419a8c4306fa3c7a8a4c7d1028614ec3b2850f228f05140c851458ede19728a1c577094a169a89fc3a1202544e60d38024a22f1dbc88b90c8a2670d8c1698328a24b1a2c15a4819909a214c48888b10ffa22bc40c81c4a24319440ab88b3038a201642b8804a21f15dc25385a8907723d441d4f3991563cc647a87f48fa3311c3e8910f17623cc42f78c5906e64484401c5ef18b216140a18f390cba243c48c89111162229c40188e50a824322891c5791085447e2f78c59223e3112890c75918a1447e3ba8867222f065c32e510f8fa244360ec8a80a1d705040125009851a0712377c6ef07153cbe48289030f051f4662385ef18b21f445d883731e5e1d7c8048c51218f16242bc80df81be16a2804c33120123cc2806c84d10a6244445887fd115e07142a08596a01317bc62c83731e523ce62f78c590b0a050c2a5853f21921efc4724f2f869e311c2f78c590fa22ec41b98f2b870a40423e8cc470bde31642c78f391e563cbc62885790b521f44865816f18860dc406f47d186ce037e54084750f5e314c2f78c590b0a127487d84a7189a312462580df079210643e84f398b1e0cc42f78c5909fe3ce48654f2386e23c8a13fc27f121d3cee42683889e5f163c62383310bde316479d90cb02de310c1b88f2f07153cee19885ef18b23ce61b38c450eea3ca4798c34f18853cbe2f78c590286213442989111162243c457865f0a7e2392795cc47066217bc62c8f1f06ce31143ba8f2906fa310a794c5ef18b23c8e300865e9e3f163c865901102de0dc462145ef8bde311a787c15906ea3c3a78cc4870906314c31e8c488f7f1efc3fe4f0f8a4216040cf886103893bee3bc87770bb53bd626287770de5388640186ef0719239e1bf83288e1f13042bd84d88bdf17bc3878c570f5631442b68a81028623940ec81e3114e2ec4598891102ae20de3fe88369087130426c45ef8e1e1eac62887a915021cac47388430bdd23962c090cd0b2e313c2898521098215f447248439086315a57ec0d30afe124c20d844e908731141b38c530ee60dfc62186bf12221ff4421886782be134a35fc56d0b0221344538901071a166435f87828bdf314c62b858d0f4e1db43bc8c4510ce15b42c0900f0bde0e344278853120a22c448188af0f061adc2cc45ef8d721aec806900b0bde1a02473c70f0f5631442c08c570ada1ea46298a810f3a1abc62684810b3222bc45888df1152241448188a7122221ec35686a911ce1a2c39581431c422bf41c390091dea1d9c80585370d7a31243c183c90a8e118277acc530c321b0c33686751dea312a57ecc5318ae2bf47fd866d0cea1af46258ffd1deb034c2bf84a3189219241e485f308c2388e20b84549c431c3c3d58c510b02315c2b68599115e22c446f88530f52314c540872b0b1a050c1c686c70c321d9c27f882317620dac6224afd9ff6314c62b8fff0f061b0c34286810bf2151c2518ff908c20f8462448e78e1e1eac628858118ae15b42c6879d06b62cc42908597115e22c44298331150231141c5886786d60da45d88c43106b05bc411481f89821352387c72b0b1a050c41a87650662219c3d0879f11ce207c6288c5718a615b42c083670d5e3134240838b0e1e166253bc8b1115d207e41a8a8103ce207a473c72b0b1a1f94433cc570b1a2a0441a8553111631442b68581188a156c0a1872b0eca0cc44338c4306d20e2c42988b1115e165c8668521189e239659888cf828e1362445c1e70b55219e0a1872b069e1d923a8c7510b2d218686e8182906b14ec5988a8109fe14b4627853318a2433445389110ffa20d441f884387062ec241fc157106f134c62248358b1a31144118bb11067055c269482383b2432a40fc72b02861d84540858d0b5616bc25684a718ae154c2ba84b11892312c342879f189e314c33a83a10c1a19242f990b6903b16341c180a38d461e92050c0a1001a028a182c635060920662728596902f0dfc2c687a7065a014435485da90271aa435685da90171c2c38885da8fcb1a8c3cf47dd8eda1e0234ec7730f011a6634c869d0bb51f0629d81908f7b16143de47bf9222229a18ec58506391ef62cb88a712220c763fe890f06391e1603e808721e11dae29d82c487f716141fd40e782da039a0d4c1a901c20732190c51b0976))) (q (q (ReplayFast.packedGroup 6 0x4714666910f153d4716213867507421a1481091c5202947363d58cda90f322c443c51cb911e242a8a1c589228510c6218887291ef1cac1ad886b8eca1da438583048ff3332c328c5810ca21fde45788ab116223d447c87f52309135626080770a4e0d1447b84f309de06143fb87f911ba22c443588f907ea1d3c1cf86f509a947262578a9ea30b149c1a280770c4e46128e3c2470d9147162f983bca38716042cb51c1895e024c0c7850d082546fe193878098a3055c62848f78982149c1a28627237e1d3427888f711f22374458886b0ff20fd40bf839f025a135a8dfc527068a01dc31391bd830a00243a651bb869a452a8dcc58702ae07128dbc47d230146d6798818484ff09fc1c751b3825a210a8d8c12d0321461e2729186a35f21341c651ad91ea21a2886d10d0fe946ae2718614a30b46140c251a982c60774049818ea1c31a9487051618b0a45828d3c0ed024545863ba9160a34b1d3447791a392221614487878c8fcb16343f251a18eea16141bb87270f191ef63de919f89ca138c377519d8d861184711c66d1c45466e28f877506f21ef28ccc33b232f1c843a651938b1e464a8cac0ef199d011e2c78381008d464e1c181cea323106423c851f0b02189c1d083c907e2118c8c7d16d10c943862c780f921c1463625d84ce95032a04479518b883210da8c4c58f06ce03b40e942838b0e0a0a8c3c587071e2134428891111ea1ff447981c5230b13cc3a651838c46189c672518187920fda8bfc3d5199d236636488f311ea23628bec333057a0e3a8bdc72b0ec945e61d083f0a1cb121c2448481199a332c8728cce98ab0dcc38e83410b0e055c2938c5522c51f2e00588a50f9544862c39120a2ef055c0c151758182047a373c4af0dcd45ce2c3837b219145c638c87210a22059c651516f8a1a063a8b3c74d0d22459c47b488f9162223a78ec64d20493c4e7a18f13045e3c728b6c91110f545ae15e8aaa830f2a8403b8a5282ff061c272817ea2d3130410251678d8e236e46e88daa1b313fc2878764a0131cac3d04c578c720832070c1630b1e07740e681950322038409e915898ab244442688ef0fe20e3c3a6824b030931463b9871d0eb1313e2c3900884ef0d3413b4327864e240a41fc36b02ae20fa623c5b1109d1d661bc86ef8b0a436206fc0df0eb21bba622d15b0e9518562c28614966304fc0a680248fa3054c87540df81be3154628851f0b021bbc62381b9036a315c2b68597115222bc48288b11206214c622869d0dea1bfc62784c109b214bc598834307160dac3e851658d461ee278cc5810ada1dbc78c51638ffa243c0e2854b0f190c9e48288f0864b0c942878326a1b343640e2514b828e059c62cc52f03210b5e3ba82d6976312ec37f84d08ddf037c62a8c4718b22ec43778b310686055c622836b107f0a3426946ef907e312c3774c59907e16248a586ee989714d48a3483f988e037c62a8c510b02147c62b856d0b2e229c48887fd121e312c598883f0dde05bc62c4c4b81be315428f858118ae15b42cb88a9120a240c62291630d3a14bc6254c598b1e432c62c8c44a2c71bbc8a3c167069a451a8b0c71d06da1852141c1c505060e3a8afc27f0719316637780df18aa0d9c1c08c590e3a1dd43c6515da1e206fa8add0ed11e14566043807d0049455e2c781a1039a039c07081030276063a8aac71d07890c6e2c0851f0ada0c6a885c4c12215211e4828846a2a712ec1d084cc9073244441c514f91e21d2a88fc6a90e69442603e90f0a18f198447747519222224c27a47358e621cd42ed46ef8ea21d643774c4386de0a3443346ef9886037c62a8c47066e31442c0851f0ddd314e2609108989b152c32e4c498982051c29784d8950323d486348378b1212ac29885a68ea3310c06f8c55188e0cdc3a88bb1106e0d7c1339005189a15e454087ad07092a0606f8c5518a62a0487d8c490c9a18847fe4c4d9886037c62a8c47066e20dc3a88bb11662149c1b7815f0b0e313462846bb8d761d32863c8ab0b2d20de06f90c718a2162429a85791886311c3a88bb10b52315c41b8c55066e1c8488f874b0a4631242568a80a23f0dbc06f8c55066e445e479910d91ea21441c550c79886311c3a88bb106de057c2c380df18aa0cdc28f8c4da01a0e2a625c6ff189d1d4662180df18aa311c19b8c4b1886037c62a8c47066e1d441af8e6d1662149c62886ef98ae15b42cb8c45115e0da4377485786d20e0c7fb485590ae21523a8cc47189a314406f8c550a3e16042c7816321960d9c6218c47066e315c2b68750906f037c62a86f50dfe20da794c917110323744404c4d9886037c62a833718972a042bc81a10b1e037c62a8c430e4243ec62485231896093c2d48c4f09fe14d425d8405166203bc0ac8c4d0b060f2427a8893122223bc86886ff18ad312e06f8c550a46163c23a84b1093a129c6298c4d189618842c183c908321d34477891110f6118c23080d90d2207441c18c589e3f161c1bd91169e331e34341859691cb12c42d648cf81da07422f7c523028718843a640df828631443ac814318a2311c2f78c5901be2ec41b98533218e3c7a401c0650139037e06f8c430286314418ec58903b6452a06fcc47223e17bc62c814318a2311c1b88f1f0af214cc2c481db01bd0b5e1bc819f06390a8e28e84890b25050e62385ef18b2) (ReplayFast.packedGroup 6 0x479a039c4bb0a4216042cb88a9120a222445389110a6e055c03987f9194601b4397840f0ece0e7c37a84cc80df14dc669806f04aa336486688a9120a240c44488a7122215a425d8cd50a6e148406f83d70672328c39787650ed21bd42f8863109a205f426c8bc90b1e07648ca816f203e3c24081840489b31ff4267825b19b5133e4db89bb0b1a3bec65b87a1033e0d9c8dc43d7a19a229c488900503b22f241eb8cdb05ae32da1ebcec70a6e26dc4dd872b0eca1da42f8863110163bec354879e80df14dc037825599a2081e2be84c102a21362037c0df00de2f246698cd5232a076466c87b50fee328c19c8ffb094633340a6c6850cea3ffa037c06f19b101ce393837b22c501be66a8cd30f6a163403784750902121c6678ccd07aa106c2bf80d308a611ac22785f90d4e1a02037c157219a22ac47a87f511522414481888910e6229c48887fd0ad2335429080df00de1fe40c08339025a328c03984a3093233346678675083210cc265878680e71cac2c685690a6e14844db89bb00e618c431c87551df632dc0cf91b906ce00043d382550d520b7c2ed40738e5612ec29b89b713761d9c37a87110e1613341cf840b0a1a14041eb8efb102d01be66a80df136e01bc2678ffb02fa09341208fa520323f440a68c5680df037c037807300da433445788b111be22a448288730ad233542518499199a1a146678675083210cc103824d238d081e0ab90cd115623d43fa88a7122221ec3fe88a9120a15a429b85210b02060c09784cb040e1d5485344cf81be01bc039806d219a22bc45888df1152241444485690976148475d817d049a091c26786c9073e19b433a8ccd01a6114275dc58d02ae433445588f50fea229c488889f10f61ff445489050ad212ec29b85210b0226dc4dd81831d7604bc10386310c723bec65b8773033e153420b81b9201306b42b24f6582ae05645e487f719453d1e24f84a9199e33341e483a107e53b16096860c921f163c07380cd01fa00940b48404919f243c2c787270f1a0d9c467460d8afe1832449ccd519b23cfc2518ccd0d0a19d47a3483599a6081441a8893167d183606981be828326dc4dd812d029e05040c1815502ae2f242c781d901ce1832449c52119b215b42c08597115623d43fa8331069e328c0ac8183025a224c66884c11d89224e2c0852119b215b42cb834f1946056419888ab11ea1fd40c1812d030a01b406f8a9f00ee332c4498cd500de01cc454890510e6229c488887b0ffa26dc4dd812f2156336c2c6917f179247ac10386310c721d7477d90090f77067c65b4207953e21cc4da89b923da333c86283c723de036c00587bb11fa201c3ed80c3040e128c66686752315081e25d888910e626d4207839f220e13348748703199a081c0698f64a3df070c2a48462a18b47b466784130822128c1cf90c5199947b61ea8499082547ae24090e501e2333a8bfccd519b215b40d081d922fe465480f84a3199a473e34291c98cea40aa8cac481232a43928bfccd50eba464c2868413082211d42518499073e333466790c58cea42b620c8432a15715b42c08597114e244448791a1196d224e31e84af0826103c28583c70a020e7c4498cd11d8b15f426cc71309b1224e45489051112229c48888930976133427a86f50e4e473c3b04ec38a4216040c28f39218920d659f8537199614b46688331069e037c03b8ca302b21fe629087f921991fee20d84528ff31fec459460d835200922e4c60d19b508166698b3f01be335c1028cd90ada1fe42b683450a42160441a8a810b2e17244578cd51162188c47c874e95031bfc66884c123c9172641a85c919a213042be815105e6136241ac56d068a14842c0852b19a21bfc41a8cd50c462a0241ac52b0b9233423fbc58d070220d2306d189196d164e1108616840b037c59f8cd719a608142c98ccb19b215b4328459381be2cfc66b834519a614ac668859319b217248f545938a56334466b8cd3167e037c66c85c90f71081606f8b3f19ae334c3fb859319b21ee42b685c919a213042be91e50982037c1a285210b02165c45788ab116223d447c87f50e961d3c279861903060614096806d048a081426b8a9f199a441c257904f082611e48bf45c9897615b429090cd115222bc4558905116223d444488f90fea47222c9c0df19ae0d14290858119b215b47628ec319aa188c85191eb23ca42b43a785f111e6191c47a85c90c1a22ac34090ab0b261adc85451eb99ae037c66a86232146336466886ff215a47a62f887170b96191a8f3c90323a347443c04ec381be0d147618ec50ada14842c08597115222bc4558905116223d444488f90fea4724668857d23ca1d2c3a784f303060614096824509ae441c82a51e58afa1bd40a884d8a3930d1437f84cd0e961d3c1cf84f30c32061403691c9081d46263ba91a10f1a328c0b791888fef037c59f8cd719a6332c31387f719a215f426a51e38afa03440a781bea3c3189c26a4a8195021d3a3fbcccb19ae2cfc06f87f72199477e0668024a3bb162c1ea8510a3b71e243b787b50f0218f48ecc6f50ecd475e0c8818d0a1e01b43b3861907f147561e484190d220fdc8c784608353163c0d450c9873e1032804c58722e6432466d83672011474e2c48577094216a28e8c773196d473e3d48cdaa38b037c6658cd50c4a16246688cd91376)) (q (ReplayFast.packedGroup 6 0x4bc098843b199a0004080810b011202541df8ccb07420fcc7bc8f99079b0f34334c251014e1f0c3ef443b83b22f242c38227084e15fc06986690202025465b8cd9033e1dcc44d8417089e10ec22946698cd23bac40787e1019524460f38cd303b22f240378c510c7e0b3c040806d167e14840378569115e229c4548f4122da43b44888c4b199633341d0918d02fa0d6484b85ff04f531460f38cd303b22f2466a8073167e14840378cd10ad222bc45388a91e8245b487689111996312c66683a1231a05f41ac9097077a17e484d867519b1312e59f8911199601d4038806d02ae01bc21380d3189646341cf83e315fa333c47580d90592047a625cb3f02ae01bc4dc89b502fa04bc1ac8f7501961f7c3e1819d014e070a488c06d167e055c0378227137226d41ef85370c8647b4209840f199e0f1c1cf88eb231a036c06e88b5805604bc03d88b50fad243e1ea840a8877332c1cf80430bf20fcc1e083c7079210ec2368cce920b00fc02184d6920705c4032851091ff0b347f548fd8d0a19d480d48f78aea169a47ac16b004923ce23d8675086611848b6887091db160c8ce47098a76475a187c709061d21ae3d4886a91d7160c8f748e983ba455a472c1d9121d237629d88f691ab160480648198b02206220ac58f0829234629c91c0918f067c62848bd833e466a182c7a9060922ee1bc90da916f162c8a4488b8b12222a458c1ef227919ae1198f1085ab07cc16a459b84723cd20f6c1ed0cd5071e2c381c6842307bc10842db8b02166a16cc1f305b10a060f982da842b07bc10a421783de085a0f8c1f1050109f60f8827c87570e541d5420183da0802231c58308c5134625d84d0899b12ec26645998b0216623c6c5850f19072e2c381ca8387161c0e141c98b0e07223c7c5850f1d1e2e2c2878a88cf160c23344618b061182232c58308c907fe0f681fe8a9b22c42a648639162218a436c8b110d91f0e47587c28fd723ac3f5489d91fe227245ac8ff11d1216e47f885a8fd323fc3f4480991fe202243bc8dd10ed225647a8894914b23d44794899920a2262439c90510e5226e488889a908b2444422484b9096231a442c84b11091f6645287d88e53235439447ed91aa1fb2450c8fd1141216647e8858914723f4468472991da1ca22dec8bb0b79228645a85bc913f22f42de489d916e16f22a6c8a30a99226e44f854c913322842a644f5913213d244bc89d09e9225644b84f490c7226c27a47c7912a13d21e9c86307a5002e3e3800a8f871f0c00548df8e3a1d663ba819f0eb10a8e2c082a2919f057c0e2c587038922be29085958b021652444c1a103ae058c0e747918b0a1e4243dc72121a121a62c390ce906b162488748238a7246a240bc49721c1202e0f28c4a8ed70d543b542138982084a1d7c039075d1ff60f891408de70d4c89440e78b1e039a202c58f0809131e2c590e6877b0e641de43c387320f0a262c4c50de502f60fc80bc8257131c095420d83ea0832112c1f7044916b62c485ac8b5716242d545a98b1216a22d3c5890b4d137626084dc89af130426b44db8982136a212c39d08490efe1cc83be87830e641e0446d8b1611b22d7c5890b5d0a160fc828488df162c237446b8b1611aa238c58b08e111ce2c584728f4f16343d3479f8b1a1e7a3d1c58d0f450b860fd82e083a7163c0e947f98b1e432a0e6c58f0399073e2c781ce83a3163c0e847a18b1a1e823d2c58d0f491fd629891d28e631cc477a40bf83f202fa344c1e301a203342cbc025027605840c742d7a3d63352037c2d700dd0f5e2bc858903ce239216bcb3f01be0b5c66b83d7153e149c1a285790b12079c87d84b119961a243138cd119b21bfc2b8874f11e224148f343d785ae2cfc1eb8a9f19ae037c66a86230af216244dd81e7111643ec2d68529199619342538cd100ee3d1466683a10b2e42d21ebc3d7153d1cb63a78a8119b11aa60788ea48b2f010c1df44d59e6618321ebcb3f01be079c2bc90fb199601dc16b864d19ae33543118f0307ae13ec2cf9019090a11fc6668ccf1d4a2bf40758043013d0f5e87d8ccb01be33543118b3f09aa471216bc5790b1214cc16b87af11162a7a16bcb3f01be335416b8a9e8673010c22742d78a6615e42c481e7111647342c285890b5211d488790fb093a33346658ccf0a4a01dc31291d4840f14dc31e8766840b04b40df406f906a081459f806f153d07562c781d480df334c0378ccb0102037c1038cd500ee148486688a71156244447a87f507ae165c19c8ca30e5e0b5c5e4858f034207640b781cd1e1203bc0818ccf08fa407a16bc7fd196e0b5c0cf8cdb2372028e2c683670145165e802818503b2055c5e443d7a19a22ac47a87f5114e244406f820719aa01dc29087a919b2336c1eb81850672328c65b82d7179213662c7816f06fa208a1ebc52102aa13cc0ab8f1917920d9c12ac58f1045081e03b85210b021224312859b115623d443483f707f20f241cf8ccf15fa33341d0808199a201ce296820680df037c4db853700de18f425780730ed2142c397872d0826102c6518081220e0ce41129055214608bc8364073895e18f429b87a919b6095466985210b0233642b6859711522414481853701be01cc19c8ca30e5e476a039c5210b0215b42cb88a9120a229c488876f0a6e01cc5e481a103b2233c651872f23b2) (ReplayFast.packedGroup 6 0xbe59f830d19ae149c037822703b2079c5e48cd302ae042c08381150232043c62b88ab235a3cc4017818503020cc419e8ca3057e133e257849f1996333c1e483f70c3219a215fc7b91dee3c9c77780a700621f12017cb3f061a335c0f3810b005e33440878119022a041c03784cf066205f419e8ca302a2089c3388fb71efe3d6401482be8e0322947528ebb073e1be637a84dc899f2cfc1868cd70a4e07645e4815703ce334c66c856d238622ac7988183005600bc085810f02320454083806f044e0504651834b099e19c63dc86dd0cd3086413c44cfa1063e5c7bb82bf84a21f8441682be8283149c0ab856d238622ac7988183005633440a088a5114e3d042be84c10b0e26e44da872110f61d3437a91e509ba14ac1cf8ccb1d4a01c41f38cd50ea2127c2a284bf199e070c09c80db079f21643f3402f8216043c08c8115167e07645e4815703ce334c1868cd70a4e01bc11385690b2a229c45488ab1e8245b48768f31005e060409781310cd2333402bccd30ad2335c66c86ff099a0e8466584af0f72224a017cb3f061a335c29381e719a615a42ca88ad11b622a487688a70976042c0ec8bc902ae161c0378227137226d4267817d231a134401787410df21c043a2875100ae0f8c665807b095e126425187d519aa333c66683cf114219c434686c2899f2cfc1868cd70a4e079c66985690b2a22ac45288a921da229c7a0810b023204540ec8bc90e7e328c105c06f0696334c2b48b3f19ae149c66c86ff0e9e13343a5861907da1c6438e827904f6332c66d821d041612bc3dc84ce8e7f33641e5c6ff10f5042e0f38cd3167e0c3466b852702160f2c39f8c57115222ac2d891ad0f9a1bd466c856d23a11f360a8857d03ce335c42184dd09f614ac1cf8ccb07e60fe41e487450c42333c79e90bd19aa040445b86a10f651cfe59f81d91792055c0f38cd3061a335c2938ea703090f2e0858b3f03b22f240ab858703ce334c1868cd70a4e01bc11389b7137601b439f817d02a2315c45388a910e60f2c38a870d19b215b47e287b90f661acc16786991f620b1c41591050f9a332c03a81ff05f63eba3e6c2cf0a56084c32091ed22d20e7c3728ccf199a19b485643cb82a2396c2be8cd71f86210c3a087450a561d447de8fc519960f2c66b8227137226d466c87b90dfa1bdc35982cf0dae1b3c7d88fbf1f820b1c32988bf105d1cfe45a8ebd00da042c2be84c1167e07645e481570b0e079c669830d19ae149c03789b71376054462b88ab114a1cfc37a87150e1a427c43d874f0f721ecc6518619059e1a6413d82790dca082410e821b0bb63bec878912e8e7f22ac8d68fb90afa1324421909d09ba14ac1cf8ccb0f9a13bc39f83f0916b2cfc0ec8bc902ae079c669830d19ae149c1988eeb030a22d40c14eeb967e335c2938ea79e623a9a774c29b05b53b9e27783f09d7718843a74ea791560b6a752d1ad114a18841f884ef0e9922d6085812d116a332c19884c9167e07645e481570b0e079c669830d19ae149c037834b19461c843e68c578a4e0b6a3e6c8a7115622943a6802b044e18841f38cd50ea20b3c25f8ea702720b1c3e6882c916b15f40f38cd3167e0c3466b85270a5645a44218ccd0dea15ac2ca88ab114a22d2628c41908c122d60378b3f069621ec651410b967e079c669830d19ae149c668810b0ad2165445488ab21da229445a8c5112221342628c06d19a215a459f852702fa314437a84cd073e315c66583ed0e9d315e20786190e9d3146668909d12231bfc66c48b5967e0c3466b852703ce334c66885690b2a22ac79888a5114e3d0425d810b03b22f240ab858700de0cc40c1834b19461c843a88057116a0f9c3a648b5967e055c0378227137226d445a819d038a0dd465b48ed812a190c20988af8a161d9a413d16d08c1054e40f884302a60f023edc3c70792333c077841b08d91ba620b866d08a518b610c832488770e7c1d083a719950f363488460874f190c207430d80de089c59f89b9136a07640f38bc919a6055c290843b020e045408c810f00e633441868569115e3b0c45388a911560cc47a0916d21da46b47988181025e04c43348ccd0e520e9c66583a11dd23bcc1e683f2874f333439e8227137226d41ef84af093214dc321841119aa333c28583c708321d9c47584610dea037406d868f099a1a1442c83a71dda23043164669937226d421384a30926332c66783c911d6037406d88590fb6209c06282bf1dcd0c3659f852100de26e44da8cd10ad222bc45388a9115643b479885bd199a1ca41868ccb00e201d41d0918d02fa04bc1ac8f930cd23dca186d16d1e8212ec59f81570b0e1cf40378227137226d41ef84af093214dc321841119aa333c1e3841911d61d44230805301b622d48c684d103060e9c1d486e906191ca603783590e5209ec32185f307791ca610582090d0d16f659f8569115e22b446d88ab1e6222a487688a722da3d0425d852102ae161c39e89b9136a109c2bf84a3092612a46658ccf19aa01c403a83c911d61d4406d8911231a13440c1839f07460fb437488ed061b1a3c348868d0b7a1ca444f830d0f96066c8dc491180de089c59f89b9136a05f4097885906b21f6c41380c5057e3daa21dc91100e6042e59f81e719a614840ec8bc902ae01bc4dc89b519a212ec2b488af114e22ac8d68f310302)))) (q (q (q (ReplayFast.packedGroup 6 0x198402b815509e213cc0ac815719462f2465b814119b60e0439b81d3039e03640778563199e05dc3d341418b02462202bcb3f022a334c290807118ae22ac798805703060604453802f0e7a334c2c08cd90f8a33440a88e511f561ee436e84af1f4e332c3a1841480af0454038802f00de2cfc4db89bb00ae01b403f8089012a040c0a68cd30a42315c45591ad025a3cc40c2833d1946332c39e89b7137643c416e860d19a20efc666867107421ee480b4057967e334c08a8c57114e19842c0802f00ae13cc0ab8f650b922f2202bc12d00e200bc4db89bb00ae33442be81411792039c0d091e3037e03fc06684cf880a09c60b480248283015c59f8cd300e2045462b88a722da3d04017806f0e52050459f8cd300e2045462b88ab235a1484017806f04e23bf4132833d059e133c651427180e200bc0378b3f02fa047480284af059e1b746658ffd04f60fb42ff8ff88283334c037802f00e22cfc08a8c57114e3d048b68729199a15ac1988ec319b20cc408a8cd300e201bc59f834b0282328a02bcb3f19a6045462b88ab114a229c330802f0e7e328c02b8bc903421fdc0b781cf19b633641b3820b8e3a05e63b7878c80af2cfc037802f19a604540388c57114e3d0445588a50e7e328c8b68729199a2cfc037834b19a601c408a8c571156229445490ed114e3d0439e8521005e015c0be820b059e04720a6c15502ae2f240d49139039904566698cd7022a05320bbc68b08cd053659f80710b7a22ac7988521005e0534036810302ee06020a6c179029a09c2394c4a30926034c6658ccf079223ac06c82c9023516f629082da829b2cfc2908071005e01bc2b487410b2a229c45488ab0cc243b479884d1231a1bd41cf814d19960e8466684930952333c66a87290302034c038802f00de0b242de811b01da2f22394c15509e6055c7b28bc919b61fe434883670f2105e6038802f00de26dc4dd817900fe022404a810d21e2332c0df860d0afa333466883bf07423e8a0bcc0810e8200bc77c8b3f0a4201c403785690b2a22a487684d1231a1bd41cf814d19960e84666860d01a606845e482c90b79053629b8643115e104208accd319ae020459f8cd7022a05e40be812d0a4201c4017806f044e26dc4dd84c90ad204c42ca88a711563d048d6867119aa053403f8089012a43c4665860d19b2333434283bf0cea0d1e1d09014829b0994213860d01a6053477283470196115c4204671895e3d1c6654265999a336466a86850cea3c1208ac08100e200bc59f85690e82045477e8ec3020605de0aa8157080a2f2208acb3f0a4215a42ca88a71e821d04264812d005e01bc4db89bb00da05dc1328199034205345e48ca3038a070c397836701b20454164811b01a243c2132c06d00e200bc037860d023a18fc25782cf1ffa332c39483ed1ff105360cc81a1196e2f241ba81c4823b333466a814d19b101c60178071049e33441328fa5023a335c1278cd105fa244480e411d8a6620d42d78cd9199a1ebc47e8cd480e301c40178fa5023a09c2038c11d19a22cfc038802f00de26dc4dd812d02fa3c0403f8089012a19c419e8ca305bb15f4878843b037e13fc066802502570b74095467180de00bc59f807102fa04b47808095011201fc08e8cd1136e26ec66b852d087715f487884d7108618341d3c5fd078104766698b3f0a42099408e87c519b10476669811d04ca15a459f85210b0200bc03789b713763c042ca8fa500fe022445388ab0cc23cc40c0815509e605640ab8ca3179206a465b8025025246240e7838119b5047666b8cd30ad22cfc290859500de01b413288a921da463421d8ccd114e45b47a0802f023a312c5e44265899201c4017806f167e26dc4dd812d02fa3c0403f8089012a43c4665860d0f8501c6017806f00e219c41d3826489ab456c26642f7873e0e8466680d309a9099666b824f1ff6099417b8fa48fab106c23547cd81b20f2423342f799ae334466c86ff05ee40721d3c3a7005e01c459f824f19a219c466b832119b11f0e66683bf227d0c8628d86ff0ae2134419090ed09e6453a338c53307c715e42d443a7805e01c41278cd100de2cfc0bb8e731ff615e41ac834b21f6335c6518ccb05823362163c77506ea1bba160c7210a3612ec37f857110f623bc478875121da0f8c2664071805e334c0388fa50f9a09c60a88cd080e301c43388cd7005e01bc132c2271ff63c04138826504d6025480c8fd11fd6332c30f80370c420b048614071805e01c41d38cd102a23e92038c06d0ce200bc03780711792407c3dc82cf234d01c61d38cd10ce201c2083c0d9038501c60158b3f02ee04b40368cd30a4200bc0378227137226d466c856d0b2a407c45387b91e821acc16781071fd6048c66582c701b201c441581c3033606743e147cd8ad22cfc290806f1ff616544558f31030605641a58ca28f8b15a437f859521de13421d3ccd30ad219c466b8b3f0a4200bc0378ffb0b2a22ac452834b0e7e328a08ec8a7115245b4876918d073e10ec1d38ccd199615fc0698afd089e1f6c08e8ccf082e0364231474186b201ba338c06f005e0d647fd46698f96227a20ac3e70ea10c3610c82b6857f0e0420a421b84320cb208ac21b2255042e7738746820f0b3c4548873114e45b4295864123da45a4209840f199e33341e3839f0832118c21a80d922e9) (ReplayFast.packedGroup 6 0x3bce0a28ee49ddf00bc0f18a9e80df22a4876802f0c7a0d6c037426599a633441328a9e9ddb0dd4775c19f119d165e0b2859680df01bc879426599aa00bc29c81e3012609947758cd70f8a3362474c16311d1099601781e3136e26ec24090e5090e333c66680eb01ca04ec13247c58dfe15a428a802f0b2a1f14455812d114a063c0c685030a12143419891710e953bae017809303c63b94773c145005d3b961ad818c9d87018c13a4ea78a1611ca752c381039d39ce62284d09cb70de48dc4e518182081262bc58502b21c9c43189190f1531362308f290f15312e05880d6967f12ac2bc85310b512a060d0816f06fa073a4dcc0d9136b05bc2024911a35a0fca47ec5470ef901be29b850d0a1e104403787668e83149437a84dd073e0fe43a083f28e73157c22a4617843a1ce430b48f781b20752163c19f058d22b63b7871d11591c4e38983590ec923d648a8159112923b626483a1010242da45ac52b02a245a2457c4f30e9522b6348878a91270d2c10d487d86fa086a262c73305be1312437c54b0f19210605980d6905f3d04330882d989a45ca34dc52911ed1086210869b08d51f8634d85da8fb700fc04d443f8be243542e5871682d710fc266412b82d604aa321c0cf0c851f0e400887f11d51d0e2de800910f5197628d84bb02ae161c390887b11de23c43a890ed078e432426644cf86f6133c32e402f805e2a7a3a0c4f10e8a061239fc71d0f191cb637a91b28e530cf48cb46c387aa11b2354c0cf004919c61d0830e80df1bd40374643883e113a2dec159067a06122c0c71d1e3110c61e4846285ef18a444e88c28103010c1df406f873e1332017c581199a00bc0378475086216f459f8081049e33442b78cd9059e093c66885c919ae1bfc28d857907ae43ec3d68ccb05ee336a2e4c5330f5e16ba2dec081005e10c42c08ccd19aa1214665857921f5167e0b888f48b030204017847500de15dc218824f0fea20d42d68cd11996144c2998cd70b020b3c3d68cd919b615c437f82f785ee1c743b7888721da0fa433088f1120e1e2c3a3877d0d16186433686e48b0320d427d87f51996335423f86a9199d133e48c829f03910bde37f857109a2133409682f68863079c040420981e211ba040c02f19a6133c6668483199611d403780950412190423c8ccf0102335c59f8521081e0e7c8f6852b08623342267c06f0412334c0178475136e26ec2678ccb08fa333c2c082dd859e034c092807f01120b722c0c02f19a6133c665847d199e08240408cd7167e11d42c0459d8d4a11ba2c0c41b0a4207642bf80d31792114c0ab866d19b215b48e188a711523d042d8858108da11bc27d86a11502336c3b7877c8b0303640e1854b0f05133e03782090102335c669802f08ea2cfc04a8641081e0e7c1d88cd10a4210c666c830f8ad21bfc86682d7a1de1332132c57f01a62bf40df83b321e1082666982d7005d020666c806f005e334c1048cd5059e11d44db89bb0102099403f8089012a332c23e8483199e333416ec41b0afe034c57e90f108a604840df867d01ca43ac1e142bf8afe034c8ae426580de00bc1048cd5059e18fc23a8125057e333c16e8ccb0906034c6664209891212046658ccf012a0822040ccd30ada2cfc290802f08ea01bc15f8ccf0102099466a863f05ba332c2418ccd08360c3c036810108de1a2c3508cdb0ede470c45388ab0cc23cc43c584f303010c3e66982bf199e00bc037826519aa18fc16e8ccb09060c3c66643f78d06470a187c06f059e00bc23a80d301e2047a132d0e50912040466582098a6e190c8f640818b1600bc23a806f136e26ec096826519aa18fc16e8ccb0906333420d857f01a62bf40408453020201fc044867d08da11bc87883c309f60f6c187870e8103106c037863f05ba0b3c01784750afe034c57e84530cfa020403784c9078608241ac827a85bb025429b91ec84cb00bc8728489020a099466542bf805e01bc23e848119963354167826580de025401784750c8614dc1ac88ed05f609ea094c3a1231a10cc08ec877111901c607380ff019a03442674057a31a43b44548594805f01c4017806f167e26dc4dd8057094e12b4258849d199a332c66a8ccf083214941e4811d19ae1884094806d00fe0224081810d07ee2194437916d0fa611843488cdb04ca06040aa815902ae328c15f8bc884cb26dc4dd812d022905ee2a6891882532cfc017807100ae047409484b119aa12b42538ccd19b21a1433a902b1f52167c66a8ccb19ae18848108cd9150240a42f890d50b9605de0a88716825312c4256849d199e129c666841904ca05f40968cd5199614946668cd90d0a19d4815859f0b3a04a20a6c3f1086210ca094ccd519b219d466b8ccb0c4240842b9872d150223c4814887321aa17c421985cb0e2e0e7c26b411d80e2015c24e8ccf096233542538ccd095a00bc0378b3f136e26ec66c86850cea05347d4817702aa05640ab8ca317920d4c0d4811d02f6099403f80890206009409481cc82ef335466c86750ae6332c1e4852508320b743d5817719b6060434888270fe10b7666a91c919b105de1e484190f56336c348846110fa45b443988d708660fb4361414d805e015c03884b1094e01bc59f89b7137604b43a0811d02fa099403f80890283043408ac57922b9015e0178b3f19a6045462b88a722da)) (q (ReplayFast.packedGroup 6 0x44ac3fc81a103a2053c0b6914ca18f1dbc3a590c70f1544be2959168808b011402484d68e6b1cd43d240e981c603a4012512b8afa1fe487381a109fe05b40e881bf09ae02c40248024a25306940d1911f811201fc01247a38f42447c3d1510f8a42470a472c1210246212e06888e4902318ac425881099a313fc2868410919f334446740eb87ba03ac236510981a2477a877c4af024943ae3a583270f0d439e0b487f888cb106423250e58abe1e8a138c16d04e10f36242841907920f32870c0ed03a1433e2bb90cea1b714642918b82a1a303b40e94fa79f4e1d32622c6ff18893f162bb8fc4a19f129c2d650cb8cea1dcc3c145af8a6212ac2d750178742405a622cc45099915362a6890a90c3057c43088ce854b0a1415287790f4d432688287dea18b1c8438e8d6ea17b13fc2d550ab8a3e42aa85bc15710c246e2856c53f238542ae28c8527173d429e2b784d0a13b1ac415950978e4e3ef67de8594a0db1c743908ac4a03f05640c1501b874246326fac5710ae637d2806c527114a3cc43a684f303053fe624d85ac9fd7150429f86ee911715e44454e738a321bfc2b88e729f8b12942d64fc38a6216aa7e0c3a1200d098e13188289f7f0dbc0af83b591aa0e2a176c32505da09ca109c3b5029e084a7ded1a3114d3ec679888ab21993ebe37f874a9ed714dc31e840a9dfb16c43ff4eef801e026a094c517025120be41788a69dcf12442374e5b873a15921e5c6a30f490a6e1e5829b2199336e2668cd9873e113a66bc5690b293356350846a99a31efc86647438dfe1d0a667c50f03a933368668375033e229c7a088ce999720f441d829f105b24544164cb78432037a625c19f06f21dd43de4a9f843209d23ddc3450c461d3a355c19f1cb51a9e11e90828b6f18fc3b1406f8d561a9c2ed402f805e16dc0a387bb0b6e01bc0178eef0aea14d426b88430bfa2a7c1e08bc9920a3dac0c64a9f8aea14d442184d7049e26ee20189b785e606323ddc9bb136e00bc0378eef0b6e15d429a8843049e135c22183b90a6a04540b282f3032116de777802f00de14d43dd85b6858f057c16347bb805e1eec5e48163153e3bbc0378535136e26ec2bc81a1080a16a44748145031e06fc01e8c4a8f773b9c3dd4ca392021df23ddc7bb19b104762b790e9023a13323ddccd1153e33342b784bb1dde00bc03785350af2202c3dd85a9194632dc28b85191996335c24a87ab199e336c20c8fb0996f3bbc017806f0a6a15e42d484751016328c2b78cb7199e125424d8ccb19aa0e847d784ef1dfa335c37f86211f7313348ad87469dfb3bbc03787ab19b64514489891521da46b477e4cb78832161c2b784bb005e01bc40587bb19463ec466d87ab19ae1bfc8e88cb712023ede3b9889a9f63161c3b7817b22893ebe037802f1016328c0af85870ade12ec7d78cd70dfe1c843a8890123a13ebe777806f005e1dac3d58ca31f4a336a7d3c86311f13e960af91451f471c9c44a8914953f01bc777802f0a6a20d454f4f998bfa0ef27bbc7ab22f510ee40288fa80df3bbc017806f136e26ec21d8f770a5e051c2be8f5909ae210c2fe8357031a0644046816107823e5e87880251f27033c0df4f7f94ee470a7bac357031910ee777802f00de14bc4db89bb028e15f47bb8f75031a0644482843b1ef3059404e443b828e14bc03e843a9ed715f47b54f7780de00bc0a38f751e662a7a7bac06f005e3dce2be852f028e3dae17988429ecb0f542354f5981063d1e0b2818e9e8b15ec38784d70dea0e7c0854f3d914a46b408548fd8cea23f42194f35921629dc2cc4265810605941324f3383c6024c0c64f0187423fe2151c4a905453bd627e850f031d3b9602483be99a7143c0c8478587923142037cee700dd015e2b4851509060e8402b43f9878617e422940f783aa03cc07b80248547034c229406f9dde0a8c0378ccb19a633442b4851519b20fe466684830742165445388a90cc243b478084cc87f33364777806f1996334c66885690a2a0fe423e8a9f199e1e1466b86ff19b22bf41cf84cd239647423c2c02f136e26ec7728afd0c1a010c88443f999b23bbc151806f1996334c66885690a2a00bc2ca88a71156198445291ad1e021e1466b8ef5031a0fe454f459d883616721fcc06f1996334c6688515005e024406f862707f13c0601789b713761bfc66b853b0ed60d6c0c88ca310d6058c66d91451791232645088c89deb00bc198874f0e96189c39080df06a2328a435c72b10d522de35288b685472a7c7738cd319a201bc6658cd51e02335c77a8569054622ac8d686211dde122428a802f07f2063277ac569054622ac452851506623ccc77a43f9805e26dc4dd806d010e01f41fc90f1074218346664f33869a00ba794c35d1e2302440c6413b82c606a4073813a9e131cac3cf4f0199a601bc6658cd509123bbc6688569054622a48768515115646b477e83a1199a1e163c28a9e9dfb00bc8c684cd025a1bd41ad87088f0b00bc4db89bb1dce18343c28ee49df313ec28681929def1c9c0bc4ef582861c8465142658a760d740c9406f805e334c132806f01262a7a3e2c163032901be0178cd119b23bbc0a2802f0a7215a428a8ef508ea1f1466b806f0b293bd60178539031e14342b48515082618f466b86ff005e14e40c6818f0662140c284850d22e210343a5839f09a9) (ReplayFast.packedGroup 6 0xcac3b2811f0c22192c25786468c53029c2c685890b1e18a473f8e1704ba06d418f83010dea078c5378ab1155216e455746cf9d663b1c11d8e8e8c53142427c82f904d2064a1d7d1a71d650a4e2ac80a705260ebc2ab85070b1a162427c87b30ece0bec75680de8c07067c8dc45578a0e16342c4858f09f21ecc3b382fb22b60e121d7c3af085b16342c487b30c7e1ed21d7c559014e163c2c680d905260e1c0da8269070a16243d987551d2639fc06f42698bea09a21c3c50909f20e1c0da8192870f16342c4858f03d6047c36e87b484d309a4020820c84bb09748c54293814e08068d982eb02a7141c2c685090b1e455a053c0a71c6a38c41c38e2f1c7e38c42c685890f661ed48d4919723661cf435986d50dbe38dc71d82fb1c7a38e471686030ca6116c2f182430c521a5c45188c0814f0a4c0538ed51d660e1c76340c586da2fba053c29304021b3c05385570a0e16342c485090a9e13e43d987b50ece1b7436b863f0c6a18f42298153077a06d48ba8bb306520b9c7448035085a03143ef910510ba0ebc1c38e851cae07b476043af9caa0ebc75846cf8a0e1424175832922e90806149858d0b121ecc36782fb05fa1d547438ecd0066432410046cf8b16155c283858d0b12153c27c87b30f6a1d9c36e86d70d9e3b2c2298ecf1da210bc22d8cec8fb3141c2c685890a12163c27c81eb18fa05d40c98e590f6601cc36c87671da617cc76484cb154d1b6601882eb05f61d5475a8ead1d0e049c099913b229d0a4e2ab85070a12153c3ec8c7d052646a48cb91b308a60bac19491751d963b3c2178aa28527036476a85070a1245d48cd832904320a1c14982e717663a3c76382431db21b6476f47d982261f6470e8ec70066389c12080531c4a01e43eb8809229d38960be81b51cb9387674785070a120b9c19491751da91f66089858d0b121f643da91b3059e1b7c17d8e7d01bd1f66089858d0b121f6436f87b48fb307f416480df1c4a38741228ebe80f701ec3ec880e9cfb38947424e798b1a163c17782f105c60bcc72f8e531cd239e401985eb0896049c375880710be0b64140830306d245ea2acc5590a0e16342c4854f09f206fc17c82f105fa397c7378e7d0f661ed48d987671cce18fc8dec23b01bd46ce283858d0b1213e43d987b50dbe1d9a8d4c58d0b121b8c3da51978b1a162436d87b48db31b641684edf9dbe3a747278ee11d1e465c72e50c9a192094273ac2271cbe08a411f8e61231639d274fcea11d6e091c70f4e179d3e385c74182411c35385e123823b1c2d3a7e74f8e85047a38728d3cec704923b628c1c5890b1a460a8bdc3851ce13af675e83191ce13af673082291cbd3ae62f58033014e3aa68b9844a9d4745ec73342238b9a088c0124e8b8c220892031c06300be0aca216ce8b1d4608ec754842d1c5d3a8e718842d1d793a2e716842d1d153a2628285070a1213e47448ea304763ae28bac58d0b1e45d48d383771afb35f460651a7a2ea16342c78bdf1a8246761bc8d22a337141c284832f05c60cb28cbc7fd104244140f64e93863e0c641804e7f9cfe3a7c741822b1d2139fe8cb8e7f04763a4a8cbc23104523a128cac75b05b1462e308918980c608928c1c7b31cf945fe0ab91bc818f031c225517b9cc208c47374e199c3208a41198e169c33386411e8e7e9d1b194c33c4e259c4a09341208e8c9c4b38941218e16858f1c9c1635169a22a45a28bac58f22ea2f761b9837106da2f728bac58d0b1e45d4699836b17d545d62c6858f06d20dbc5fe5173a192030a63ec5890b1e05140f54bc38f663b525dac56918952ece2c6858f176616342c78bc3176a0de463e4bc38b1a163c1b5836d178545c6283858d0a12163c1c282a706550dde1bd837717d935f61ba8d7ca2af0e14147832a905320a41614eaf815607c274ac58b0b1e02c407e91568b6716cc14a828f1c8916ce725829185223a52154d1711d5e0aa41568e910b66391a8b8c6590ffa07c47238005054e4574748516980b245725d9cc651766458e1b98c74a2bb182410a515b86962a7a66bc51519ad455e02f80faa29f00cc0ff511ba23607c2756cead1d7e3a7c11f8e84a29b14d42d54eada29a3ab41218e82a29b08ec1248e8c867732bc19d8d169023180c2f188110066430a8a4c5ff0782010c13d42638cb20b0c13181f0a25b016430382c3225a08528a2c0a903e1450629a81e91069287e1e4847d08c51a7e5108a1f00490f6e34f83db08d515ee2bd841b092219f41db844c8be7101c2f98043078523460f28b3e8c6f024c468818f0c6e1434343840ca27f147423e8594a273147489c4f178a3a0b6a786c5230c423cf22cbc1470afa14bc26b88430bfa478c0df860d019a0f040498597031d3c2e0a384d684973c3411f823504963c2a786cf0d048a08bc78b4f0da27e3c32881c0df2306440c68b4f57807e027a50aca390c4228527aac037007600cc7ab42018bc6112c1008037006608fc7aa4667817e199c05e8564a27f08e4818513d8aea14a42d5460f8c1e1cea7f5c4fd10393ba62b58594903f15f440f482f82be1c8428f837b1fd60f3e41791c2862700ac8dc81c90a8a06740cd8053112a04e41cb83ce82db2294798816c8287147c2448ee9028507ce0f781f3062544e62b68594a1cf1fb409c472d8a4e060a0b6c52710f61cb40c1414fa1ce))) (q (q (ReplayFast.packedGroup 6 0x21d42194e1b8af2386a713c5730dfe0e8434e91cb0999389624e8e1f09f616a270fc0f10d5e11c270ec84304d21bd41cf874f21fe0fc270dc52902a2210a70cc69108f61b1270bc49d0b5213ec27f846d0ac2073270ac56f20352cce311862116652fae1b4836d17d5165e0f185969c2708d489642a58e3a431a087c573219502ee05d82a480e3043c038413b83b204ea338c51d0ce11eee29387ba899f057c26748dd8f522372394c51d1d7506f60fc81bc844707dc111437786e20dda187c515061d1c4e2938728854715fc15145bd8a4e16f21e9c52d0e250e5e1cb83d29023163440842918af20a4266ac76f0cbd32de29390da8c8715fc3214c7d8a663dda5e1c16f1d49274e2bc89d284d314a4134420183ca0802073c1d901cd2ed63ba836d0e7d21263b783730f79166e1b18849108e0a7c489859a9767236c3644137898204da230c47d0792118250acf410b0e1dcc269819f09d6226a4e9c1e721f523ce20c857311e5243e0ee8163032a06a48ac48c1873215f4451c15109ad217620c8a1e9023130c1cd853b0e561442404c1d9034243823f7c5210a3628b23e4c7c913b91fae2e685c50c96092c323464981221922314c5d30b8a18a434087d987320e742bf80d30952113a3c3c5730f0d1f264e1867513a518a62bf86288eff05143b5475d922616c43be454f8afa153a36cc39d07361274078846c8d9f0e641ce8577094e113204ac399073617342e28531095a102c20680950c8d19ae37f90c08bbb17747898239048a40e232cc3990a9d18de3bd85648c530e641ce80d308a91846251844e8beb25ac31089588bbb3d0c838822d20b9125e50a8a36849712bc284423d8496125c3359037047a3c6a2d9c399073614e4208459b833e15661bc878d0aaf13cc0e243af8e6e0eba2a7c52f1e1514261cc839b012614e420645078a7218da282c39d0736335224bc24b1e4a411c116906488930e641cd8f6a885b14ec261839b0e5e0ebe0b38510870f05bc196431f945628741d08a3485530d0c39642938f523c22148c49d03ce16b2145c497121d09a62ba84d6842f1dfc29f8786840315e48a6418b8dfe32fa0a9c53f0a96448208cc2190655044e0f7859a820b049c01586eb0f9104060f7802d0bc6166c88a90c2814f07e414285d30049001e00380a7020a06ec080410582a6001c2c6858f0a9e13e4082811305ce0bac1748843036e39c41c2831f0606394c72f8e61006e04648618807226e084402a80591c2a3a5472041198bba17b42f585e71dae3b6c02484488227054c00381b71ce2142408280a70a0e16342c78385196e0caa082c007036e029c737833f000e06dc8c180730b1a16242c78b3d168e2c7c5a88bb51691040628484f9036e0642053c153066216342c780a7070a0d3c1a5834d01be16342c78101020a2f5c41f8cc4820b16342c7810517b620fc664410598aa45845e34101967a2d448b08b4c814f001c0db8e70800f044c0538153000e39047158e71052a04041538ea2820339bc15082ad054e398c73b8e610cb218248a28821220a44d48a787ef1cbe0c1c1738e68800f054c08980a70a0a141c2c485090b1e13e40808119020a07ac63e829505160a642d981751d6e38cc72c8e9b1da2182401880a90cb207c441091350fd604cc003915d0666085a08cc10102a6044c0538e4b0402393a080c1530226029c0808e4b1c92391c7278119070e09a4721842d237904667238e491c9a155c12480de8203162c28285070a12163c27c811900be040407d80a50176062c71987d91da9062e15682a722e20b9c73f80df04ea10b474e8e8f1c7e3b8401981ff0cb2446a08cc1190b1a163c1c29171063e0b9c73f827301bd046628285070b1a162428484f91d6e38cc74f8e1f01be3b5408c8e5902fa1ecc21686d90ecd046674f80df05f210b413d4113814e044c08c8e4b02a716342c7818a82330bbc089858d0b1e04641a581530317062c5ed836b1991062e1b9836d178d054e7388e8703160a4470f411985de044c08c818b22ea3a1c70f81530523037c11e822d05223a820a9c58d0b120d645e141199cf238aa089c2ef014e046408982951c85044e053811906ce054c72081131c260a4c06f822d0b650a4e2c4858f06ae0b240f54153814e0a5408cc58d0b1e054c7158e29023238ba0a9c2930066054c7338e470316386c154822d054e3a42154c1ff100e44dc1d682a105523a620a9c58d0b1e15641d7823f047a08a47268e1302a639122acc3670ab208f42fa8ebd1cea38522fac18b054e38622acc58d0b1e0ebe06f834b07090a4e2c6858f1cbe390c741811982320e120c5c5890b1e062c08081ea823316242c7831906960d3406f81eb02023862053c58d0b12163c2ac80a705261ecc3da835906b60d3c3ae81eb0d661414283858d0a12163c27c838522ea38cc76682ef1d0e0ebc750811302321b5470f8ecb1da209141f78810875f08fc06f41138b12163c0c5811303d50a4e71f80a705de0bcc7478eb91dc5054e18c825c814f1564149815301be054c05385070b1a14242c7838504320cac174830305ce0bac18f8e3f1cba3b8c7478e97006217ac8618059222a08420a9c0a7075e054c1478ec71d1e08ac74b415385ce054a1d7c227014e0364283858d0b1214242c784f9075e18a40f583850d9e0b9c17d85f504d2) (ReplayFast.packedGroup 6 0x2a1470e861905960bcc8a451718e7a45748b7c343107e2b644998182a2d71eb41e54ff981b21a2c87145a18f5a1a8424d8ff90b42169a8b3c6ff22a523f62428f0d084721d448388fc82e31cdc2bc858923ba0f5424a81710b3e169c87884230aca1e5423551658f5a20da86fc0d921bd45760f3914ea2af1274127514fa27a093c8a2c4b10f6144de3d683d6843b0874195405b80b6066c0ce800b80161fb40995135914a44b639083370e9544063108ea29ad32d6c19b8c4316d521ee8808b4890c31064413411386862294798883b0e2621ec154820306220c543758127225903261b9836f1ad1015685e8cc10686055c293819f1d123a742698cad1a1e20043908861057a229441d802b0e9a17bc18a811300aa0322896c2812226044a85ec36b217944560a890dca20300bc877c34321dd3ad675a838aa1ff1bfc3c050ef907e3302870c157025a054439687f11e82180c6d783211b41437638a8c52a1b704b40a8832121513a4e3d091650f4d060e1a181570a4e161c38e83730ede1e347498915123223bc3f8829f0e96080c0c186ff06253a4e7a086611d2505ee3ba817b1769435637a910aa19310648b6889b09ce3142863d0c71aea0dcc6d850c786d60de46ec50bd86de34b276fc6a11dbd3c4e16586a31e2542a66e6836b1b412dde5bb836b16d50f662cf83d8a14f0d0c41f509d8dfe40a2323c5c50b9a191a39dc5cd0bae1cec7374e7183ee39c231bc5d70ba60e7431b46458b8a1734322509b8b8e173c32350938b8e173c0fb81f50c8a09d2845c0cd22b1420e2c3819f0ee610a283ec09321dd41c63308790a037161c56b901b160d40e61d08b68a037067c3ba841902f61cfa7dbc71d0eea0de48d243dd87ba00922e1c74b11de3d04330886f23711026204864c8b8317042e1877a9f5305448854f778a52448c1d382688783100c48283c087b30f6409b443b90f610ec7764ed999822d2476c8d149907188c6414bb3976624227b5c21f065d3b4628c8bb09903274c24e8c8084e709cc768827a8ddb1bb43bd42858ede0a127a1cf391ffd17462e085d10e2d3ce67d4817d1e093c6e09587370b3e009410f832c8bef3c6c2fb4f258ee61dbc6da4ca38afa0bd4766475d8e6e1e9227cc7731c9a328a142c75d041502fe27c8564816b163405f80b50aca1de41424f1b8b86174433f4f138e6e1e9c3bc8e61043201ac1584e4d8b0e39326f4c5190a4637a2785c74b11e210a46824ee988f23ba2771d0ab17622e7a770c0b501ad3b7e24f846e9db715f4766d10b1d9917de2fb8716905b20044164ed98e3a3ae2104c49f0d4a08226c1c18507de3fea3f4cd830c4e31b21d4c6270ade0e8426a43978afa137202ec4bb214e13343a881270752017430581330fd20e5a761cec304f53b1e1bc8ec69d873b0c04d412b834604aa763c71d0e7e082c763877516dd208e09d882295c707645714ed781b211ca76aceed1aed10a62d890ed0ae6146437f84cd0852209a16bc48307420b5c2ca42ed84320bb2769c2211df53b4610e90d49d9f22a42d888a70b0e15cc0cf8773113610a6214877c9d9b17fc26e4ecb8a5e38f2764c527030a1d34036861904f13b1e0a9878c9d8315ac8874ebfa2ee3ce48874ebd828e39a4482818e9d770af454b4327864e1d22727c6ff1c9d3ae60ab87589d6f18843118a8897d70dbc1b58d3297bb2f745f58bfc9d6b311c10b4eb3988e0e32758c3731d3213948804ead833e0dac8c38e9c9d4b45ac06f4ea391b21d32750c8130f4d3a6e74d90929d1f3a3c7f44e959e82198474a4e9f86e6313c2a586149d3b067c1b582829d373fbc2d2908a9d0f3a1c7ff4e998e3a0dcc1c78283109a152c8d14e978cea085a74ac3731d271cfc2a591b89d230db413f8bb49d1f41f42d290829d130dac0ab860321ba080a743d0a90b4a426a742cf410cc2071c2a5873e914715e429488a29d07149c1a1874c9cff149c8bf4e3788320f2471b4e7d83f2045405a80249cf31a8c1bf82b69cef126c35285a909f611c273ac7210e3a350271fc1451c7d39c62e781f90baa4272737c39b0986144226ac51909a939a62a7852f074e38f2733c4f70a06063a731c4f70a060642669c4fd19a5088e11182249cc3154c2b181be9cbf07ec0fb832a9cbb13ec8b747eb81261fac2d94beb86d62faa72cc05f007a027272bc1450a9e15f42978e3d0bfa0f0448289b69cab068c0fd82e10bae43c2413c4bb0ade2262270c6911caa1b1c270882711ad395638e916682d7148c2b983a10dfe05ac1f84e53829639223a4c74909c61d3a727c56f0a32393a719c721066e1bfc7194e4f8c420e8426ac4d50e9d39360cf8fb69c97059c04883510329086e1bf873702ce0d4410d4e4586d63912724c3571e21391e06b81be81eb03d42634e45821e243442a838913070af406f49819302260c012454d8b0e2acc55c8abf1586432c3b9819f08321532721c36b06de2aca4cbc99713320092720c165010a063a0a0c5350af216a4043807d028138fe04b8f749c7b051c6294e3b828a0d5c0c84e3986da38d20e9c1d103a6155485e46c38e3a0dcc1e2449989321b0a71bc71d0eea1a446264e2988f6106433a86211c5138d638e856f0dfe0f12719c51921d538c629884950b5138be33a8bd49c5b15cc1d08c449c571bd470d4e298a4615cc37f83a11e7a)) (q (ReplayFast.packedGroup 6 0x1bc2978e3d09f21bd41458b0f16222c342b9867502390a2e2978e3d028a0bcc79940c980de05d42c384df0d12032467185390a0e2c3c49e893f16222c242b9871d0ede0a1428c86ff1226245448b8919023a43b421488a511020a7c26684d1033606743a3839f007210ac09986190fce0a2c42c8b0102ba0f4406e88ea8a0f051429c842703c6024c2578e5d0a0e1034024868c819301bc39e87b309be1a242978e3d0dea03245878b110ae61b0a064c1c103c646ec0648f2a8d1328345078ae11b76078c0498539028a3904344868d859a41f226fc06f07be137c27c8d130a4601bc2b98d150e3a0dcc1058913122a43b4452868d22ce2c22346c14503c6392468286ff0e960d0406f46779c723412339c5730d3913e621384f91cae078c56844f9884e13e40cf8e5703c62c3c5888f1f157913e6297857d1cd224140a384e782ce0d340c944df87be109c6eb8ae11bb215cc0f1871d028a395c7248dcd18ee1bfc1d08627084512fe31384d4884714647dc406f80de21ea0bdc587033e05ea03cc71d0cc23a147fc879080df01e40378b4e8217133444690ed21fa23c4085417186d61a74623838a80f301e44e9802f00de2494490817114c21bfc2118a5f09be12fc53244df93a615e48b28a6b06e638d2211c06f00f2274c0b88a610a6215cc0178579092a169c21185a114ca19d452b86ff097615cc0cf836b210613e43ff841721be071a211c6ff0a321cf43d88a6b0e3a0a14489891521da22942668747073e1864145417180f2274c017806f02e2297c20c8422897f295c25ec47b0cea10642b98587033e1dcc34e84f91202242c48384df09ce13a425e84bf22da432443c88a50e8e118c347868d086610dc30e80db01ba227c01a87ca8847274c2b98e4e82e301e410984c100de274c49389230a6200bc39e84950d36108c3d8817114aa0cdc6218a56884715e44e985730b422422191c721066e38b2142c373041505ae45288ae823b0dcc14240798ae601bc08e867502d60c8c03c842317062e0425d86ff083213e45b1442383ce32dc2118b691c522d9a211c6210cea15cc8658e2710da2e5a191ccb70ae6298452d83a10dfe18842428f3d084501e603c85790e7a079c1488e250f6105ae08e802f00de294c0b5832303ce19d42b98b6316ce38ac291862110da085a0b5c1e7049e11d419186750ae6432c48588790ce62e0420c816a8ce738ac31085230ae6432c30dc907114a24047a084578e8e13cc269432383ce455a08ec079005e01bc5328b8503ce04745d0824f08ea12745cd8b6d1c5610644b38965064619cc33b877306d6067c1e484190a4615cc2c3869d1202241c422916d1c9a4324452836508c613a425e87fd0e8e208430d88b886471dcc2b98783121621e40b5c433073e228a08ec5231c4e2db203cc573005e01bc1918aff196e360c5308a5b14be0e8437f8419079211dc08e84cd02d6221c446862722da43f423183f301b6037401480c308ae01e26c1c1e7226e12c42138d8316d22d8c5b383a10dfe11dc8098f992039360e1b58d831c6a2d1a57fc3230ae600bc0378aff226e297c20c8e4f94ae28544808e2b0d390c8e2b9802f00de15e42d08aff196e393c5308a6b14b60e8437f83730645393e2bc81e702d90c8e10583230999360e65b8b891c4e2e9257fc573005e01bc39e915d121329ac1b9820b122616c470d86f50d3a295a436c3c908321214480890b121245b443c886d11b6118c21b91810d920364060806d0576046a575caff15722c1c57587211c592a3e160874293f319d455747d78a52448a3ddca8f0dfe2a5a3c3c66d042d1c5629480451eed197638e8e9e88af115c3eb406f805e01bc8538cc68c3f055c46f8d2080df00bc1a1883f00de1c5430f865d0f0e1eec37f8ace8f770d0c41f89350cea27e43dd8343107e109c5428d831c863ad26c1c34b0d0a3a1a3ddc2bd0c4623643dd49f988f62b3249ac343107e2b4a3c3c61f068620fc0c5878690eb40647fd834b0c991e1e4e98343198632e433a86210e9223c42d887868cbb21d44e98531092a0d0c41f85730a4e2b3c37f86af1eca157c47e8ab30e8601b432e48fd8e6e0dfc3d348758c3e0d0c41f887511232b3c5648e4f15a521d62bc81e71c49187e2bc913722ca168430f43cb8e6e0dfc1e5461f868620fc2b981570a4e2b3c49b893315922b3437f8321074211dc71683c9083204bc09884cd09aa1c7c38d888d07d2187c43b87c30866036c06e86730cd11c5603785c3068620fc6d487151b6a393c448471590ea0d0c41f8d8b0e2a12c48b748919b1621d64e9916e80131d3c00482028e2b1bfc1a1883f0ae6055c29383a11c5a133426a87211122189c69987d318ea0d2c6c181e722dd170e1a1883f0306170c37f89f88b870d0c293871d06e6170a0b6c0f11ced01be8b888a3073e0e6470d870d0e2a1bd42948343107e15cc0ab85270af223f44e99165126a2b4c33a806f159a106423d843310ea21dc452816d12121d2c559877d0e320dfc3b68ea080df274c49a82130a5213041a181570af205c40378ab31c86438c0b680d91002072247ed17111460e7c70d86f5068620fc2b98427229245d456488fd15a545d670d842703ce0bcc3428fff0cea330a8a4c8a31c361c540a88529068620fc2938579226e1eb42d08ac90d362b348f084750792) (q (ReplayFast.packedGroup 6 0x1db418d468f8ada470a346c6a311f919de2bb87f50cee093c23a84a7091e14a452b8ac9159a149c8bb8621079204b470e46898f5a3f1233bc7f31e621f4c2d8885111f6085c1c886bd0e9119ce27288ae8a9b1d6c0f845478b220172283c5730f06151c219416b89ca05aa27cc3671d25138615e839089bf121422c44d18e420dbc08944cf866e0d0c5ae44bd86d60e2a1fec51f066e3efa191c5fd078226da037c02f00bb01bc02e85350af207942d48427028a0c8c2a791231376395a191c06f00ba07942bc880b028a0c8c29a85a908ea12f425684b11c92133c26887211a0e0ff44c184df1c8a342a26fcd811b4e148c33a8ea289a3358c6af8e451a55133e1a0833718bd12f6037805d0646202c25e8337157512f655d8c43159d12de1b78d2e885319d429186210851117e29191008087153c734814700860632214c86d21950ff63108c8287530cc4627432380de017429a857903ca16a4100873d064605ec40587b11cea12c424d83a9054a2b1c2c3819f0eea1e344899083104e10646e543a989622ba2152c37b233905ee191806f00ba14d42bc81e50b52080439e914507520c8c02e806f101607040f28579070a051429a85a904021cf40bd8331032205543d8856f0dba0cdc1b9871d20161d643a286c31a6105ee1d4817b06460174037880b03ca15e429a85a904021cf43d883730ade146426484bb0b0e126c1fe901b15d61bfc7d2876f054a117c26743fd86e61c742b7851909762adc716901a875305ec191805d00de202c0e081e5070a0514264842717d60ff41d4833106820cdc0c68d4b18c602341d083bf200d0ff60f285790a6a16a4100873d22890ea6191805d00de202c0bd8519158a1c841d48b1c82f701bc02e81e50af2202c29a85a908ea43ec59f8e3f1c620ff40bd8341066e2a0a0bdc56f0a3212ec21484b702f63edc20c8623151912de5668a8508320af431184e088532c0c569841902f50ff6191805d00de07942bc90fb15610fd61d083f4875338b457a4323805e017403781e508520c8c37f814507520cc41a08337031a31840488ac2875301bc02e81e50af214d42d482010f5a10a419181450dfe146425d858707520ff425b849d19661c840af8ce90c423e9c1e48d00896f0c8c37f8aae87fb1bfc28c84c909761cf42c38d6b162a37bc390815f093a39246fe8c930792189c7d343a980de01740f2857906461bfc87d8aae864710a402e806f04021eb429a857903ca16a423a83a908b205141918331066e06341fe89e513ce050455b43fd8ade12ec87d8e310a990c8e037805d03ca15e40a285350b5211d41d48459085215bc28c83fd096e19d419184bd1c9238cc55b44b787fa01bc02e81e50af214d42d484750752116467443fd80de01740f28579075210a410087ad0ade146425d90fb1c7e38c42a68e430e421d2c47888fb0b62215474b8ebb07110ea6214805d00de08043d681e5028a0ea41988337031a2afc4f889ef02810ea6037805d03ca15e40a2842904021eb42b785190a6a16a425b84d109be39241fe83a91c4e31ba1fecd45190e36141b783fc89bf14642648aef1c4e2242268c1e50af243ec71f8abf1c862b4c54983fd82be0ff225bcb15095a392425b44bd80de017429a857903ca16a4544899d133e319c25e8c8086470af43118322896f37bc1d48c9c88b315bc1d08621021510a602e880b00dd104663386231b090fd628c856f09990c8e46c874e826f051409b854e85173d040af819f06ea39340e584171dad03262be852f1cd224140c9405d85162b8402e8a9106822c3c2148b090dfe15cc1fa405d85162c3c2148b090dfe146425d857300de0c8c29c83df15c203240ba8587084e025c10d8abd0e420cdc1b7815f0e96311447788f1073e20e43a890ed062a0c441e3840d0822190425b845900b910a61458b0f0ae601bc191853915c203242a781471c7a1bd42148a91026e2af41b7815f15a20ff639083410d3a2404483890d1072229442a83150e9208d41c441378b1a059c39b834d026e0ff4879442980de0c8c29c8e3d0dea051c1458b0f0ae62b841e88abd066e0fd60b88ad08217148c085432385162bb4570806f161e0c8c54883410c4e0fd458484238dfe0ea21facaed0a4614bc71e86f507ea1d3a191c28b161e2bb42918ae1019201bc2118b0904360c8c55e442385162bb42918ae100de109c2be852f028e38f473486f5120a0d4455e8721066e1d2c1fac8f10b6219cc568435182ce0d440c9411d8a72078c0a382131c82153c1cc811c851701bc1fa828b06620514799428b80de0514037828b1a0a344c37f856f0a3201bc29c81e30126063c0b38e5d195a1c84622874b073e23c420685b1210612bc74b8daa87eb0fd403781e30852108c1988341097e051478844bf9bd232446428c971c4e31b2211c06f028a108c68286ff1a2510ae6238388884737a4682806f03c639242158deb084636ba215cce30ade0e8471387e909a910a62138e56884715bc71383a1097e325a1fac06f03c6161c6eb81451c9231dc1fa85391e66451c1988d3b0e420bcc71e8d751b9a067c3b985190dfe3c2a1fac1450ae6109c6dd8e571bd2189c6e686ff0742133421184d5111a13bc19890fd07ea01b40c643d182ce025c1a890f2823b43c42cb40c9805e032468a8d130cee3302064c02f0192) (ReplayFast.packedGroup 6 0x15cc03781510a3e1a3c45588a51e622d2c1a18157107e080c802834b194631bc7ec8651048a361486a87488307044c45540038b22000c0ba853506460a1448990ed0306042c1ca857104d23b4402d812d001209ca1cac53507c6202c2c884ab00de395c6a682c71b190c8e001853502ea16440c1832300b609a440582730d1234ca191c183000614d41f184a50645060e001853502ea16440c1805b101609a41399141156509a637f85710d3a05c4480890b06623d0444784d30ffa3b420c1c0031016060c134883d153509a6001880b03062b3c19180030a6a15dc2d4880b0306052c134844315360cdc1b7815f037e06646274323800614d41f1800310161644191819f06d620f41ca806f1a990e5629a8575029609a442185fd0782063c0c6815507510c8e2c88395000614d42ba814b04d20c8c421427380ba349a0c1c53507c645042c884ad030620f4139839580ba3632139d1411cad060e2569141030609cc2b98d4c858b1dcc34e8a1509a60d940e383630f061bdc32a815b0156153416c4273895a12740c18d2b1a9a357c6a184291aa5060e29a857502962f247bb410b8aee12942d4405b8dfe15c428c84bb0b0e1c8419b836f02be44b46228e7311de0e5401c8f4110721d4443481c903e6016a063c5e3018d00261a682c480071cf400187890012231c2e18183229e24ca004c003001215c437f86c28013000c3b783730e3a1e2439e80090aee24840858b6909aa12940cf91610eb2166c2d483310682055416984fd02322cda004c0030f12164439e8009229e04d60378a5c82171cf43c489210f62433c530400980ba2e2a001c2730fea000c2528fc5049e1eb465b810b0686055c41f8da91412282c6c586ff064200240968c7522de034c167860d22520492085ccb712e625c45d28b8916e215c437f819f06d61a74480890b1e82285444784d3038e02b476884cd02b605741d2800a80130d0c03b86270011000e139873d00061ec4867916f14d5000e3fa8135196e0fac21f8343107e24d456786ff0ae2055c3fa810b00062b22085c343064204bc09886ff0ae212ec41f81570b0e11d424784570c42042c3a78933126e2b341d188f111f222941e485b110c61f0c38f871b01ba036c33487710cde1df222bc7f5159110fe1f5813514c21fd465b85710dfe29943fa8a570d3a24044838a5b1e822294310845687d71fd409a8cb70b0e129c1f5834302ae20fc21f850b0ae21bfc2a380030fd234922a3cd2f151e3612285c3431b4634ac6c080d30e420dbc31085ef1cfe23ec0368855024a0aec1c7443f868620fc0ab84a70aee1fd439e843f0ae21bfc190812d0a8e000c06988af0c1a10442b0850a8a8f1bfc39e8d8501a622bc30686270ac231bc285c44f08a60d2c2fc90030ba21a0221fc4a70aee1fd439e8da31b02188443a847f1c4a36621f5c4a70fea04d465b857707d610fc26a86ff01a623645b18b530c420cdc45744d596b220f45b4443f8aee04d43fa8cb7094e0fac39e84d50dfe034c46c8b630c4210fc23f8e2516cd13562bb87f5196e129c1f5883516d2034c0cf836b0ee613541988341166e142c0e380d905920482285c4ff09fa1ffc423836305a6239a26ac7f5094e15dc2858e250a8d0fae5b68ba101a61bfc46c400386861cf431084d50e9e23e4001820307d610fa2a3cb8308fe2e5a285c73d10ea3fec1a58b32887f407421f9018888315dc7124135826a0d0c41f8e1b0dea19dc6614135849e129c09a833106820cdc2858a54826b093c26488a31c36054422082f305d60bec7f98fa11ffe3f340938135227607b2285c52914a20dfc10c832505d60ba4891427384e6151c5ca8343107e365a139c54704e61eb42d7913d226e186c2ff8cb70b0e142c0ab883f1a4e36345478d7e8c37186c1a18b650d430dac42c461b8a1620fc56542738a8e09cc35085ff866e0d0c5ab42738a8e1e7c198834106862cd45c78b6506d61dcc4488b7f0a4618841398b8b0ae21bfc30d42738af2228c70d824f0a52054486e83c108ea1bd41cf8b8f0e7a2dfc2ff8f0d04e6214415d838c8f3f151c350c50b0b4320fc65d450b96ca067c1b584bd189e214445286730dea1bfc70d8b8a893738840e2446b8b421a8424d85510aa611ac285879e92cb1db43c1478588ee1e12196c2190e6e0dfc196493f8a3e0dcc38e81571d2a054c453875b0ddd24f628f868e922315dc4884925888606fa491c3b10a9d24468a689110b512486127913d122312943d849098e420cdc7d348d98ae212ec34e890112163934447841719b522be06986ff0ae21d2426a88f1073e43b42278ed10ac23b122cbc5970a5e051c2a781a503460ee401291591e8d190e87c874884270ec489786430425227e2b8869c910f221c6f28627191922464e98a5c910f188c3108c7e90f7106c76f486d868642da42cc37f202120f619b8c4290431dcc75987808c37186c3c047fd82aa46c23e8c48f0b510b761ef851f10a2214c46a88a514ee13cc0ab8f1702861d344b7896d08ea11f45d58627173a29a416e8b3887b32444455421384260f643e847cb8e42057c3e547f387fa0e2c6b188d51d96055c5ae47cb862220f453b829f0f951fa61b79117225905ae1c5885102d623523e9d12d11de23e47a08a770f9721a43adc54123850a7638c87371a5a147c14e868e8d7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2004455875b237104be001836f1a61002e001873d00160d3409787b3200a0d0464f81451c922c720c1c37f03e609dc3b682d306c504be0a2800303060d0416a836b0e7a002429c834d02ce1cdc72f91bb04360dfc0f989a9192a3224730812f1dca3f0464742d5843631ca0c1c34d00061cf40c1834d02ce1cdc72f91bb028a451c29c81ff1b12369c503873709f239840978d951dca3c02005c00300160b165d790a71b6d0b0610c8e78853b20641c542819f6245da005c00b000606745a7836b0c063d0413ec8a7219a342a0cec003198d002e0a8800a83070dac0ff405b8ac607ca005c0030e7a002c1a0834316de2ce41b588590f720dfc789400b8006331c28f8003033e0dac41f816b07161bd440c910b0ad62e1c16e8b9280071cf40e0800300161e241b987b320220e1402d814506e60a1448985b1123229dc49e805b23760d348028341030608640b38cd306560b4c3b782eb205e1bfc6d0819f0b35060e6368c9102f715c40b8c6ff0d39016e142891914ee24f43c48ed88017060c0bd800b0006016c19b8cac80b705d40ce827d0ae21bfc02d81711a5909f66ae883d1b41067685e8cc1033e12f462788511d96229437a8672830705ec00580030e7a0d340c187b3200a0d0464c8a3f147a0d340a2806f025606346fc808d010606720c1c00b028a002c0bd800303060d0413e419d804a43c40ce427d801214e41a681670e6e397c8dd873d043607cc25f89a5025e322a0c1c00b069a059c39b8e5f237605ec001873d200a1ee413e85710dfe05c402e89fd0306363a13ed0a903ff0dfc7fb417b801605ec056805903fe34ca02cc0ad0a3e1a3c45988551156229445388391e821c8419b836f02be1f2c3e98869062a1d341c781c90dee066c02c8607046a0a04889821483ff02b40ff42738a3e1a3c45485b10ada1e043b688b310aa1cf41c5829d09f102b641e80ac83ff05140ff8337194107fe00181ff0a3e1a3c4598855115216c42b680030e7a0ff41c58d2b06ce1bfc3ee829d1d2507fe29781ff06620d0419b818d0322316c4f189e1012e05840b2808d0afa3e5c02141ff8a5e147c34788b310aa22a42d8856d07fa0e2c4f189e106ce3b2c86e86f50e1a204c3ee829d0f4d05ee18180ad00160d348dd856d0a3e000c39e817b0f6628245058da9200a05148a3812b0dfe0d040c6853918ea02340418d8b21e2009416b8d97033b15fc7c9417b833a0d0418180ad0a3e1a3c45485b10ada000c39e817b0dfe1f740f9c73706fe3a4a0bdd1bb02f5067618180ad0a3e1a3c4598855069a46ec1c5836704ee0bac0c5900282f7086c635400b8016000c0158d69000643ba015c02b02730ff40568b5280ab1ecc795402b868620fc28f868f115632840ab84d0801701540058343107e05ec664852706861a3c4558f3122ee04b44598855038200ac34685630ab60dfc35180071cc218340de80cf07220aec15882b503ee087c0c180fb09221412015c3430a4e1a3c4558f3122ee04b4346855b06fe1a8c0ab8185005622cc42a88a90b62229c7a0856d107e001c73087dd037a1bd437f86fd07220aec15a80d90386066c0ce81390fce1fb41d6880d197e112c13e8edb1f9105ee1a1883f000601744fd89fd1b62363c0bd8183825e1a320bdd0db21c104be1bf87370256398406780d51e36167c01282e31ed5002e18180550006002c0568b3c8017002c5d440ad8a3e1a3c45485b1114e21147a0856d033e0dac162400b96d625844af8b77033e04bc8558b9f0ae21bfc34e890112163d0450a888f09a6071c77184cd02b605740568039001504be0378b8d02a21a342b1860d14c5031e254812080ab000c39e85870f7205ec21380c704e60d0c0ab8527107e40141af822700aa15c437f8321205e04c409782e505ea3fd47ec81ff100e203c42f911905820b5202ac00303060d0c41f852702ae161c02a868f114e22ac7a088391e621cb4101812d0afe0c8c390836f03e60c4a191cd2b225e0c8c6924183868620fc29381571a5e060c6d54273967a20f459d40c78e7a000c3dc830304e6132437f902f072a0d0c41f8321200a04c41a582e505ea47a47fa8fd9204a031c16a427382f61cf400187b9072a0d0c0ab8527107e40141a582730afe0e9434788ab11663cc442a872d025a0ea42708c6a87531cf489783230c9a104481243a58e7a368463681510c4644bc78e4273868620fc1398dab18de0544897856d0ca236121cac73d00061ee459e836b20220dfc5a842c185021c843a185b5188a0b041d541838e420dbc0c1868e864712243804269825a40320bdc73d00061ee413484c90a321bfc81785f720560c8c0bd83a5068620fc6c787d31a4d05ee37f85191cf619d40bd868f061e1f4c7678d2e86470c8c1ca83a386861682191c6ff0a3239ec33a817b0d1e0c3c7678cc284d3000c13483a306460e941a18527107e349c6c68d8f02a21c843e981430dea442c6bf43a596ae20f45b243a38e7a000c3dc91cf0b0e09cc03781510a3e1a3c7d588a711563d047988b4b0686055c41f81851a5e27fc390836f062509a639e80030f7209a419183950686149c41f90051b1e0d2c2b6868f18d222ac3288623114a35fc3a486f51f5236321cacb650d422e52191cb8f214e3642134c73d00061ee413491cf04e7368c8538ba084d31cf400187b9239e) (ReplayFast.packedGroup 6 0x12a4069815702a244bc0b590a704063494036918518b60b3c08f80d9038615240788a1f1a5105ae897851f0d1e22ac79891ad114a22a42d888a71e8215b439084e90952034c0ab857f1cea34d46919185033e1dcc7268c5d0386105c16780d90546047c76f866d00da34dc3be847d0e81041e0ba851f020e0eac0b585479a7e374c6668d7a8757041c0ba851f02a244bc1d5816b899e05ac7df8d3089bf0b6c1f78ce88757147c69f8d7b1b7a3bb44008f41114a3cc445387130b7a0fbc16d410782ae1acc213851f0b0e1a3c1d588a71e82041c2a284df0a8d151685380591a55041e28f868f11563cc445288a71e8212a406981570b0e0544897802f214e016474182031a4a01b41f382cd0ea2047c2a281068b430884158440b8a56102a2cfc6410815123620d8ee68757147c34788ab114a22a487688a70dfe1d1c3a5834507550ec620d848d076109a628f8621087e122445582690e01156e5d78ec716dd06ce2bf812d036633648c643ab8ada147c25d8bb1061e1d4401c85e10c0a0f8431583ab10b6230a095c13f0255153605d82b0876315fc1d8912f0366113a2a3c6031ae50f6623e83d9227d08b679b9059045a41ba0a4c357029114f6281816522a1142e0a2818c8a0b188c8cc413d82c204f40c744f99daa34f21d4c0c10751137e6b983751a7113568bb8f31115612f48668dbe89a30cdc1a18b5a897f01b413c44bd9d8201ba256d00d10a1115e40c838c887f122416d442986d6458a1d3c4d7074e210a208c89d10510fe67bf885287d71c748d24133824e179c099913b08950f9681c8b6487ab07ec0fb832e8753046c09280d908ea118a1d2c37317d50e561b583731b150d7e7a084d286730f5470f432d852a1e9a191c1451c910c6607888b685bb03c443d42d7879211dc1f942d58bf21a02146c527067a1c847d342839df61592133c57f0ac20ce487842118ada44820cec56d1d7d057669a8eed1ae104be1a5832c8227000c01740e382420494071805f004901e628c8fae80bb1bfc26f40558a4638b2005c6a90229000e02a8591022601e4005878900061cf40e08385025e0d5c0ce826700b904be089812e80ab002c02a81138226202c0ae419d8a6a24420aec73d00161e243d9807906e608647f0811302ce0d2c18182270006331c0cf88df0eea056c0ae859b04220b4c40a832b2222334c16c82fd0dd640ba089c2dd00f20d2c00587890e7a40143d8819d02260b2c7f4419d8e7a002c3c4807906960672089c2bb0e7a002c3c48079069640143d886b30f661c7400182191fba044c5b788bb14d21e2439e914f174614647098fb682271c740ab8e9511de1fc476440798006044c1d481130016000c03c8c61058e31ca03cc2830226002c1b9871d00060a341c78e991d6221340af86270c4619847428d6b1a921e4425580791ab2116c47f8ac2851b0a0c001800b06e6044c62a828d0a6a16443c4873d03820e1480887b102160b54163805d80ba354216ac71d0f121cf46988ad702be20b46658315229e229411a83951b4d0a3638e87890e7a2d74534815f105a332c18a914f114a08d41ca8ba28507044c00580558f1207041b9873d00a9044e001811306820d0c59c880b0006044c1a08343167246ec64a800b0506325a089c11300161e24001873d1d223a640ab8b6f069a0676802880b0f65044e0018113033a0d041a1880b16710676089880b0226002c001819d11be13940ab81ff1f6e2ce459f8627170d0676005800316de315463941138016000c0898341192e06748dd8c95050715a445e8c728227002c1b9873d0f121ecc8088003200a0d3418c8fe1033a315411a8113174e147c7db419d992e24fc59c411398aa2dba005c0030382002c0ce819f06d6044c1468d6f218a0e1419b815f10d2099c14182d510020d5c452883b193e0b5c18a428d822606740058003051a0c8c1d2835f0a6a3a740aa8e3a874b044c00183a507530d0419b8c60874b0c8c089819d033e002c0018ead0506318431186271ad635243d685ae8647044c001832306bf0cdc6594323851a044c0ce836b033e002c001832306ae40147fb87ad0f3a0d7c80043958a321d321afc38b189e214427284f302be229435d8d6a8647002c146800304021eb40ff428d822604be0ce836b0006133c146812e86270fe422741138016202c08982dd8686000c5a74113833a002c001811310160b5630f8bae822706741b58113033a0dac005800305ba3ab474e81570e6e0dfc7fb916b06960b5216ec737033a0dac005800306fe3fdc8b5834b03fd0526046814903190b5e39e823523322c7428c914f1c150a0e1b7815f05050b565d58623167109de253824e8437228447041ff93063462005c0030016344a089c34d03fd002e0058113033a000c10d833106820cdc63081451e222b0a10dc36b0a3e000c2c3821b0e42057c77687cb0fa63a744008f410dd6229441d88a70e9a0c5486682db2386177c11a86070e0e1b0429e85fb112a23141f2862a8437000c659416b86d6067c28f838b02d6206437a85690fe5044e28f80030b0e133c089836b025e20047a08805114a20ec42688a7071e433416d91c30a7a32cc390815f0f961f4c3a68315112e1bac2ef86c1046a182c1f2870711c618aa097c36b033e21a43018b5c822704bc001851f1a622dbc390815f0226)) (q (ReplayFast.packedGroup 6 0x54c1f08b6880b71cf42c8805a81771f6425480d30e6e1cf42c8836701e2433445488ab020e3cc45b78a0502ae07cc16686a30406157c03682a3023e19f405d85a11df503c628f80f1032704b40a88b69033a369a078c73d0b2203c40b5c2a30287157c0f940f18afe1cdc1b380f10fb2163428f873d0cda0b740a186f502d6242c53b868f05b6369c6ce847d225e36220b5c66d0b2205ac6d3856d12ca07ca0b5c67d0cf61cdc2c684c10e1e137422384fb09fe1ddc1ea86990bb61e9436b859282871f64254851f02861a3c16d8da7140a367423e82131b11050e3ec84a901a6229c45488ab1e8245b42d888a51e62085c5b78da7140a36740ab83430406084c166874900da36241f3811f08fa036447540f18ac2158c15187a70d961e82075c1670e6e0d3472f8145025616342bf84c11d9614bc2a7892321ba19640c983b9120602748788025083e1594175821d1df50396075802f01ca078c0788b1d015a2b62078c51f0e3a0dcc78c80f1114e19845da8ad681e3433458540eb81ca078c01780eb1d961bd4491851f01e2050c0b5868f087e38420b5c9231d961bd42a7839f01e222ac0b58e11015a36d20b5c4891e19050e4918ecb0dea2bd4078c51f0e3a0dcc78c80f115e610fc58a40f18a3e1c741b98f19114e22ac33088a5176a1d1c6c48621162903ae07281e3005e041428f80eb01e21a3c58e40f1805e03940f189231d9604140758af5098215fc078814302d6162c20d849108a619ec37690088287153c1cf8147028503c645591ad005e03940f189231d96153c1cc810501d62bd41dc851f0356033c22180f102d6162c139812b0e1a1dec2ea83dd084105ae6cf80ad1c01050e45591ad0a5e147c23e83c903860fcc313806d06a22a62078c54f073e051c297816708fa0f241f9834d02d503ae2a7839f07323b2c2fe86f5028e14bc0b3851f0e3a0dcc78c80eb01e2470c16d85410a7e11d423e878d12922c1c48c841b07b60a7c0e380d9091a1c343f040f18a3e1c7478c88a711563d043308e85114a46b439f879101b21d2c2a5868b06620714246819309e201b41f9847d160d03ae28f871d06e63c644918af281cb00bc2c881c103d6039414d80d30afe03c416280eb175e2e940a18b7081d70b1445588a5114e3d040788157068603ac26984511b5236d437f8728858b147c34790cd058903ae0ab80f101a6229c4548f4109a603ac2518d8a81e3147c49f871d06e63c641628bab219a03c483888a6853700bc14d8311175e02b45b8431185360394017857f0a3e0d0c19c868f05b6384424082691c020ec41884339805e0d0c0ab829b01ca15fc45388ab1e823cc426982a9025a44bc6da82691b150a6e07281c10b2207ac017851f127e1c741b98f19175603c43c8891914ee0b6c21f848106220ec45ce40f18d161a440788b9c81cb00bc28f80e50d1e433414d82c5974624fc705429b8a3e039416d868f038216440f5802f058a12a449f871d16de22ec06c8151225e0c4423e859d1739039607288a7115207042c881eb0952034c01780eb8cc21144142810701d6429c6d440eb850a041c5d240e5914e00bc2288339114e198445581c10b2207ac0178105050a22d414d847d1e6222943ec84a901a604ac0568b711b3e28240ab8203230a2bf420d80eb00da31d41dc8025059e039408f43398e7a16443d988a7005e22d419c83c708a319847a0855b02ae24fc2698db6878f07042c881eb095200bc1e3810487c3130433684470df2085a1e3c8a70cc20a14459885511563cc445280ad16e20d0c8c2909f07160d2c214433985360c466f9893f170d0a6e4538661050a2e248538d8a85031154228841b0971070e8d688a50a5e3d120aec1e3158d050e3b9856d115216c445384bb0dfe0c3c726877d073e388a078c0f10926106c23741078b621bfc187839f0f0e1142082c1c307fa070c083810503c6050c0ae8281219a2b7a140c14302ba1c840af851f0b0e229c4558f41114a3bb42828c651ae612ec3a88ae7078e147c37f830f0e8e0e7c1f086191ae214e4869415d828a147c897815d0d1e10fc6de415d9d961bd40a2912f0e42229c4558f41114a3bb43a386211ae1050e28f8ddd0d1e229c7a084f8820b070c0838591038207ac082812d02a2057414d882f0e42147c19e917702863cc445590cd05b637546dc847509020ce46e3415d8a3e2de46e7833d050104162bf84cf020a057414dcb75199a2d820aec51f02ba1a3c2a3415d914e3d047768d730536151a082c51f225e04145b08b731dda1efc21f410589921c840af833d04d235c40ae819f08760dd4787880104222294798883b0e2616f4188861d0209133e390815f0a3e13e45bc8d7710023d0419e819f08760dd44528f311076229c787874d0bbe08442de8311219a0412154c157055106761a1819c8757055c7d882a88387070c0f183ab005d10f61a18b5287572cec8538ca083872ad409ccac3015a2aca083c1070386078c09c8b5d07fa2dea09cc1390a3e1a3c4538f4116aa3bb45b041c383862b9c1fe8ac284e715fc260843d0a9d070e0178059815a0164559416b80da064a083c591038205d40f5815702ea147c083872102d634c469f836b099e0ed20b5c1070e421c742c8816b005e0d0c85385451a661bfc139416b8a3e1a3c4558f31114a229c8b68f410e42) (ReplayFast.packedGroup 6 0x3e022c3c00314dd1606327857ba2063fb21a4c53503d2392a10ac349223a08522bbd16d0cc23144277878a8ab715e40f385a88ab319d4683455782ce0ca22aac5770fa1152e083890a8a8f1dd40cf83790b35151628f858087f30fe41c6454189c63dfa10dc21b0e0903264538f41033e0dac2698155019114fe19f883e8a0b14cc27cc57903b616aa149c3050eee0a4a1e8c56d0a420fe41e844f186ba449a26ac7ab0401133e1c1888887c714d41f144bd82c612a60a2835b0f81128e0158002893304e477b43f78a3e0fdc5da4493909a04dc40c866109c621ba248c16f05b9122619a8f2288a31c741a1861485470a8c0c588a6888f05bc097443f999e1e9a21ac373028646ba210c67d0bb50f6628e83c907b10e9e48283a6875b15d44828f768513195c75741f183da195c40383ad051207c40558f8280d3005c11280690a210ff68b490c287db0054007809c87cf0054007809887c3179c2258807075a195c45843dd8d6e3a3216cd0e71019085637582d8800b206c4128215000a07c21edd0b1201e1694859428382de0a0c2b181d487a30cd416243cf866a407a1e3c1e922990f0e0ec8404878306840ea41cd893a07321dcc1911ef206321dbcecb0a9e17f40a3857d0a5e07940c683c1049d0ed61be8888861f2f045de867517710bb6176830e87630e8410e8e510869031e06980c68757079c89e43a583c6165a1cfc58f034202ea1bdc3510d062ed2064c8a71166211442a836307160b4c06443518a3e0b6a0cbc3730ede1e3c0cb91b8868b149c1a1874a867314cc2bc85a6862314ec3b240319eaa00c47a980391ec500c601880351f5908d68209051046a40ca187cfcb1f9a09247e941d183420742176c2ed047e08ec7fe42ed9fda090c7f442838e6e1e9a0e6c0ef050607842a8855508da14340e642dd83b61fe216ac855058b0da41c541a789621722070c35b01c2069c48742c18a661eac2d541c7833e0dac0e3416b86e605aa154c6390c623bea151c19f0eea467c16d416b8cc23d040b5429b874a2f72141c1e11c2d09ce28f8de8843b145c70a421381fa39620f5c5391c8107161ef88ec838715b442441b38b0a3e920cec2d5089d064e75387a48317067c3308f410eea15620c1c3730d22050a0b5c1c70392152c27641538c7e1da20a1cf410cc21e3c3c8854b0aad04e633086be826f0dcc426885311aa198453b90ad09d904c63b78782820f29dc34740f18a420cd47df40eb8fe23cc47a088ab221e15048dc40e58a42055c1bd8727079e054c2a086ee80eb01d4098818081b7055c0e440ad86860d0459a405ba1320fb4851405981b61a54334402b81ca0164015812d00b6147c39e85910b0e07040a2815103d602b445388a911560ff47a0845121da3cc41548b9316de2e8c5ae819f06d638540e38b8701b207cc3b6855f104e126420c8b9c81cb01646bd851f00b603944538f411dda34fc4558f31033e00ac0968591038205140a881eb16f613540ab91b906620d140c0836718f601b416482ec815b470c866856b1bed0166015802f015a04b40a28151020d00ae02c802b03c62d3c017802b00b6055c07584bd114e3d042698cc681d7429c6ca402b80b2078c01780ad167a164402c81e3005e02b4075873d005607cc3b6851f0d1e22ac79888a501e20c6c37a8c53221613fc65c8105a30a04bc06f40eb8a3e1a3c05688a70cc20a1466440c986620ca202cc1c10b2207ac02d851f0e7a01640cf802f06d60324075856b2386229c42281830a3e15ac8e188a71e823bb409c40eb815a2bea064c0ad15f615ac6258b1c80b307042c881eb00b62b5c01780eb0e7a164402c81f301921db4078c18b063503261a68167026e0322075cad70a3e1a3c4538661050a2b62072c68f238615ac6e1404d809a0f0a05dc4c31cb5016e072802f020a1cf42c880bb03c603ac02d819f06d602b4078405b8176078c56b873d020a039405d81e301d6051402d85910f721cdc017857f0a3e1a3c45488b30b6221540db8cbf0dfe0c3c18d8217073e1db433687a105020d9c1e88ea5071902ee02d8591020a039401781c103d602ec05690a7169d047e0ab83431d3902ee05d812d02a2041c5b783ab1b4d041e28f856d0d1e22a445590ed1e622ec41548b688177331c39e85910f72147c2b6868f115222cc2d8885501760e2c1a18b3c8177034c39b857f06ce1e843d2876d0abe1e043c186290dea1bfc3368455197e1ab439b870f076e13fc1ea8efa80b7039401781050e7a164405d819f06d602b402d81e301d603c658590cd114e21140c1405b805e02ec056836b033e0394082851f0b2207040f5805b025a054407890cd10da2e8a078c1c10b2207ac254802f06d60394082851f0e7a229c4548f4121da180c5d18569028606ca02dc7d9095202b42bf851f00b603c416d90a7219a25b42c68ba3020e130420d857b07b60a0a083cba3173a44bc23e8b8681e30dac0cf88a711663d0442a8603038e0e2c1c680d906820aec1608b3881770394082873d0b2202ec0f180eb15ae2b3c37f86bd03e502ee072802f020a147c2c881c103d6034c25480bb023e03c486688a9020e2dbc1a1838a81e3147c0c980bb0e7a1644078816a823f214c46a8a7702ae1a3c5b740f18b1a15fc28f805b01e22dbc0ab8343076903c6336856d0d1e22a42d887830eda))) (q (q (ReplayFast.packedGroup 6 0xe846c340859bf6383c61b8e051b6607c420c85730976393479d4083828a063a035c163078501a671f82d0809f1934136826f031901262b985170742133444683e910ee241c28340279a2e000c5ea400f804e08043d6853503ca15e426a8145001e06fc0d0802f009e01241ab8e3f02923d6484990f100a32764001897e809f051440581e52282274c7248e5703fe260c027833b00a1013e64d80031779003e0a2802704021eb429a81e509aa0f8c00781eb1eb205940c7810d04261014017804983ca01240278a6c801f079410083e30f5a009c0a284d5001e45044e98e49021a0344734818d066200bc0ff898300a3341c68b80df19e6108c672400f8a6a079410083e30af21eb4013800f028a202c26a858d003a0d5c71f8e3b029200c4731909302c20214012854f0b8a175c2e9839d0e2e0b8403583010362094c2b287970f2a0ac2027c1e51306000c64d4049857a2c4c0018a78801f03340078e3f003b3a94017400f8162033406781a50042007c00e800f028a163425a804f098e1e5405c853d0092399a027c1450a1a3974024ce3b07d9009e10087ad0a6a07942bc84d507c6009c024814506ae392471f8e3b02923d64731850d02c2013c24781b10172391c05884c6809f0d5c849858d096a013c06780a7004a06c40f680ba809f02c407f84cf01f5012601382010f5a1354024804f012e023404182270af207940ba880b028a0d5c0df90930ac2395408a85c50bae174c1cc86450e2e1a04180845504a61f2483390911f6a423483c9081024e1d141838214809f025c046808303ca14d44608147022a0d5c8494049804e0794018c1451ee9009e10087ad03ca13541f18051028a06341798ecb004e12848a0864d1fe23fb401887bb1d6e189c57740319626035c54a402780a207940a2818d00920bcc76582ef0af206fc0d282e3066214d40c7816302ca05547338ef5027a202c10087ad09aa05d42c8858d0d0a02cc4e9864d0062009c02783bd0b7e01a411e8133176e02f40c440b380a207940a2818d00920bcc76582ef0af206fc0d282e31cc20cc429a818f02c605940aa8e671dea04f440582010f5a13540ba85910b1a02cc05a859719a216cc34385c721e102d6028804903ca14d40a2818f02c615e40df81a502ca0f8c2c6859102ea135410087ad101604f477a8e6702aa063419882e305de0bcc76580b3009e10047f680b501aa01bc545862315ed0356536862314f102d626a8aac81671a143268031009e0ef42df8069047a068c15b40318c9a0efc0188133176e02f40c482230479012602881e5028a0634177858d03ca01440a28e67037a16340f28051028a399c2bc8201016a1e5c059880b0a6a063c0b1879d02ca04f43d684d507c60ad406a80490c9a3a2c24a822481ab0ad406a848f0446089607d82b2809307941f1880b00a214d409e8145031e059410080b50f3a15e40b1858d1cce1e5c05982b5031a0cc40aa87ad09aa05d411284b501f633442d98049055d0ad607f80d104460aca112c591092a1a1415a81a3047a089411185cb004e0b8409980bd176d068e0d180bd1fd90ad615a82b783122efa15ac23d044a088c2e5802705c2440c099418998f23a7463840b5805e01440f281450b1a399c0de81b10a6a063c0b2880b0af208043d684d507c602d43268e8b0fea02e415840b580a207940a2858d1cce06f41f18535040206c40c7816302ca15e405a9141091e033c21c80fb0312159205ac05103ca05140c682e305de163473381bd07c614d410087ad088a06c40c7816302ca04f4405857909aa05d405c82b1056a02c407f80fb0446125401380df02662edc05a81f11e42091482141f186d612da05ac0b50c4618941b78d4682673ecc823908d026641da0d1cbb7061e423205cc58d0f2a02cc2348564816b421484486b5210d02763128fec811f16341d7405183ca0f8c05a812d0172023c04e87f504021eb4342805081af189457840bd80de221a05cc1e5040213541f187ad0b0102de1c187f8813b040c02f8579013a1fd424a80b7037e02c472340b78172068407d40b583ca05147cf405183ca0f8c26a82010f5a14d42bc859d028a163405e81bf021a014405a83ff0fea035c77080b70346398c42081ed8f2e06263ca82b4816b04341f683b9013a035c0c482ef00ca10e405a41a383120bbc05ace81110501460f281450af202f40df83e309aa08043d684090b1601447558fb3211a02d483980ab0cae446c0f64051817a15e40f28145037e14d410083e309aa1eb42c5880b0c320142042c4430806395c1df405183fa16347328f9f1fde02d401b8fe307c2160406f8fdb010a0bb4112818900a102f60f2820109aa1eb4405859d028a16342b181a50346164c05e82b70af6021472a8fcb1f3e3fbc7f181f11fcd0ade3ce82b300c6088a05ec5630aba051440585790b1a199c05e82b70ba60aba2c9c14503ca14d40fa82ef041a06442e285928b43179c754459d811e15ee326857a856f14d4100859d03ca0f8c2c681f902820adc3cd851107fe200a15bc7a7056e184c8c4459d8b1a006c2e68e6f044a1e6c3cc82b6855f08042c682af0b261e740fc45978c8e426c2c942af82c205940f285931cfa07dc15745938af207940b28593022907e60fb81f90565111622286848b27058429e44698cc611a4212458b83ca) (ReplayFast.packedGroup 6 0xdcc09b838a84bf0cc419a833f1966037c12f82af17b103be07783c284bf276c4ee8331066a32cc19f80df04be34840d38d1300e6342c2b48c4b198d097e31f87a910d616dc27d870b0e2209bc34c8616834f04040f38aae82a714cc3d7815282032abc0608533034e20d468c8cf70af2156c01782c1093a348468081010d220f3444089170f1e1dd4663410186da331a060c0c10202003c4e98ab1020203044e988d10fea097c4e988d1001e08043d884bd14dd097e5518aab153a062c480810f155d053e0a78a6e84af013c553418388f619d43b781310d2215dc480414f85662a8a041c1630105046e46880b8818300bc0608ce70202003c67585790a6a164408d8ce502163374674806f1796058c75e8ce11c7232e208dc10101821acc05c40c19542040410087af19ca33a426a8ceb0ede084c23a802f137a26fc29a914111d2127466e8bcb19be15cc33a837308321a443c78577122e21c446b8881086e1b1423280c10576260c06c811a820304040a7818319cd053e080814f19ca095c3d6868919ba16442bc806f0b563fac5e54257820233ac01781011682060c673834322c232e20c1c101029e33942bc90f4829f0404550810119d20404017814f19ba20d42998ce702262f2c13b8ce10a26433c35986ff0f6232e43fb889f194a44d4483414f8202060c5e5814f19d22d0401781ed19723294087833505aa24320c1c14f020233a433a85730d66109c342802f0226339c81587ab19d6095c24e818319bd095e080811319ce14cc2ad414f9542040608089d314a5040615a85310af216a423a8e311f86274c35987f50d0a2a8c55289f9125a24bc55786b3005e0404752825715022a6c19a8fff04be1eac1c18aad029e0bcc84e8aa684bf0d643d84257955e15cc4fc85790b0e29bc55682c11562060e0c18901026104064fc86b3005e3a6c168825715621eac0808aad1502161a12bc6911c32409c46b8299052e060c0e88a6e820300bc0808e8706860cd46584101844e09b412f825704d640847ea8fdf02023c1215bc16f194d0ad659f89d315550ace0378aac83270b5c0368192856307840d342af82de1cbc43e41f987021d7207dc3a11545007e00c801f01f607e2145c01b004605cc737423fa0d208fc831426f8e221c2c77d86991e1109862908185155e01dc16686e719d109660398d0a8097012c1df425383d2069a0a4c16303ae10140d08149031d08f60368e88845b1bb43bd86f1060108960be8efe84470be47664189812206220f6c1e103d904f617980d109fe04f20a1c3730285084e0f283e283fb13ac27486ee83f7244c3ff877509da134a0f8c7db013600f40df41ed81da26d20f5c2710a2106960f1811283470dcc0c591ae832b067c24d41898a7606220c9c3c908320ea4874411b8122046a0c4c35d0329052610981be828f058c0eb813d81da101209dc337058904ce87281928223234c34b40e18a760382084c02b022503d607683c281af075c25e40d582ae0d0c74c40d182a2314a067c665084902f60f183228177067c1b58210808b06842be8151037e44ac260913d0a52228c12787b1008a110c0388797108102e6100800f0f6102d67658757076d02ce069857f034204ec0df40b18a6e104a053c1fb03ee0c92042c085206a08e4116408583fa0914116408383ae1012034c02b00dd01561c180f90f4e157c2b184730a1a0752027c5710dfe455201bc3371e45003e01b82010f5a003c02a853503ca029a01bc4d5006e133c5eb84d504021eb40078055006e07941f1804f1016143456a8b1916262be45608069021e15cc25a8e5712021abc14584bb154d013e0a281e50a6a0b4471d81491eb205844a28947001500de01b8055005e003c10087ad03ca135426780031016079415d80850106309472b804f0dfe307a041c14503ca14d41688e3b02923d640b0805112f6002a027cbef18422f8c6078369066e18843214037884e00dc7b983b6806f02cc0f283e301061254100859100de109c02a802f001e11d43d685350af213544058145009e133c0588337016a089c71d81490062096413083570a1a143c3428e2f0d5e414c8358fbb2142429407a85e3006e0ff47238f950ac60cb205ac055001e08043d682d0816716440378055099e29f2053ce3b05a1025e0d08bc28107079410087ad001e01542138082810b0794034408387c601a425a4055805e003c15d81e507c611d410087ad0a6a042408b914113a61274035808302aa059c04b80850226029c05883370e420152058cbe517c22fa45f386ff08b1015608980b1182a30bc02a8c388163044c0588c33182619d422f40b1822614642b780b1183219d437f90ea816315bc28c8113074231145ec40a7981e307460f8c2117c6148c31083c90b0612ec484408589aa14d40f282010f5a025c2bc83e308ea003c01781172282274c24e810900d6020c0888cf5010a0cc4285409793a645040f28e56810b059c0a282bb037e066404280971bfe37c47048c3d1ada106428b83a1079215bc1b78389109a213c428916d10e646b43c284330d6a0fc204bc2bb0162025c6188d61014e3692058cc291aae366c053c36f0856043a04bc4bb0ae6160c20c80971136029c3b98bf8814f106425d85730cea39346c3851707420f24164814d0c4a31c204bc5730cea21c44808433021e)) (q (ReplayFast.packedGroup 6 0x14cc02b817d0732068c157898b035e135a157c83f032e0cfc34882af00e628ba157c04d058a26820b9c0130046008400d817313021c6475c41a38ae20abc4c3883f03460cfc512804d13410abe2b8853304d60abc162c5330f5e450a157c9290346250a135c1e7106905f63b9899b06d620cc0cf883f04221ffc19a833f147e16c403989f7135628d40268571148e1e0c087866d14561b3c4a640578bae011c2e982610ef627141cf85670af215f42bf82af147e28d451583d113ee09ac29b82c5143a0c7c3a9805702fa0f62157c9c5008e175c2e982610ef60e7c2bc8773055e12244f681b915010abe1b685d70ba61dec1cf857d0af21fbc2b3877307261a3c1e88f1907f6229c45488b30e4a1c8c33085b110aa1e3c14b878307160e3434985e5067e0abc48f8410855f22cc42a838b067e22cc42a838b06620df41578809125509864e280470ba6175c13082d70eea0db44cc877b03420e7c2b385790afa15fc3f78a3b146628a486684790832229c84b8fbd22da27d4277837d04bf118c0b788f6830b0f2423e825f030a0fcc2f0833f05ed05660ac8fa323410b5e0238a4c85ab0d4c15742c586ce20244a642978eea1a443c7426190663d04453807304c228ec8668a3284c327140238a4d1066201448d836b0eea1e3c3488533148a1ebc1304047852e011c1b58833033e20fc3ff8211066216c44e585330f56222c63e86f5113e01cc5534047808e25fa136c88b125105ce0ba80130046008400d817304da0b144c083d1131d0b161b5819f107e084419a89ec8567067c4674297808e26640ab84d31e82229c0398a33219a28ec29987ab04c3222c4a540478566011c4fa87f71295011e1598297058a0b544e280470ae21dcc86688a90b621e0c33688b310aa0acc14b872b07160d9c40482b51262098429b84b905ae0b864a1810f12750b5e1cc839d0afe113215ac72b05690b56198833f0706202449882af12550b164f687f712810ace14b82b307a2272a15ac7a910390ace1b48335052e2714023875314750a5e29987ab09f1011e159850505660a5c5198a2d0fde1cac1e8868f13d6229c0b78261008e0e048b685370ac61d7450981d50d1611f43e642b3852e1cac3d487ab146628bc51687ef07a21a3c4f588b304c221543af82af13460a6619f84e0852f14b446042938dea227a146c72f04d9068e0c581a3033e24040cb827d8d7204c213cc0790dfe23c4137c5b1113d001e003842c81c314bc070426d8b1214cc737426b8e5e09862c7816f1cdd097e28e91b68117022c092425986d636d2119c5330f561d82115c3c9074223ca0ffcee5009606fa0f7c3c90742106416b918f08c5052e0a58c58834f1a3c27181788327160c0c4c477079212ec2b783a10f8e1d4427a887310ca22040c941538d2240b209ec1ef0c1222fa09bc1630311047619a83371699016e115907e809b1cbc1a98152808b016c5a7811d1a42013468981a71a3a1c746638eb917b201141358cb2823b0134689804519660dfc0d38d1d09222f6455780eb83ce044a026c045196609ac026811d1a390136017805b169e03ac06f833f009a07fc09b8bd902ae3a74663413781d600bc02d8b4f008a32cc06f833f026e1fdc557411d82122f62075c045196603ac68e810904d903ae663802f008a32cc02d8b4f06a60abc5ec88331e8201cc13e4045808a2f6408e8d1301d6347409e80731a16233c0cf8cc6827b01145ec8375198d03ae02d8b4f023a344c290804517b20cf4663819f1dda0dd421d8f0f10023d0407588cf0dea04b445288a70b7a342c88584df0e25047608e804517b2069c0898d1c823b2abc0f3804517b2344c08e802b1a390476663804517b2067c1ba88cf04b104060ac87210e2610542de4045955e040408e8d0b008a00ba08ec1d9027901166638369008a344c08083310ea5011608e8d21155e07642c7805b169e05644ee89db034e073406091371a3a340468c80450b060f243108d0b029312ec146411d998e040419887751e4600ba080caaf03b2040408e805b169e347419e90050f6600bc42b8cc6823b040468e8721005e2abc0ec805b169e0cf47358e6d0a4e05640e680c11a02331c1e483690ea216ea080caaf034e076402d8b4f005e0cd402690050f6a03be1c1880881cb1eb4235405b80b62aba070c14b09b5016e02d802e80870e9402140b39c76052202dc9dd13b6078c0728d0b0202344c02d8bd902c6208c03580ef016602f40708ce901b2340467b80df23223472080c1e30202084c25880b880b70474659814500b50476663819f06d627744ed88cf1a1603960f180a3823a0e9472b405b83c606943b58d1c809b069c68980e50e561ea4051804d219a0962026c8b310aa22ac79880e50f521cac12f81a71a2614841c782bb041e32cc0ac818500b6013406f405b82b203943d4825f034e344c4ee89db0d460a4c130404d80da18fc1ac85b707a609ec3698711009a016c674420f8f520f2a072c25f034e344c2908d21026e32cc0ac872706e2039416d88a7115622cc41c8f3110aa0c540c2838f041e08cc03682bb01be18fc1ac827881cb34840d38d1304be04dc65980e517b2069c689826f1a02205c35280f919d212342418cf684df11e45578cf703b20b3407680c6826f348409b826d97b209ae54081d9155d04de0d38d130a42) (ReplayFast.packedGroup 6 0x279a028c02f00d2001c080814903ce01420a4c579073e03b40be4101938a0f2400780070b0604040ed8a8103fa0e0c16e8155124e251c4a18aa7126218840a4417d83b610140e884ff0f2e13e2080c00f000e068a034c02f000e27140348101031205f400781a3924e251c853892882fb1eb40be41898af2001c2e985d703fa1dec1cf81a3128e06242bc85d70ba61dec1cf85910026008c010801b035628a40378996835715e42eb85d30ef60e7c0d58987133638e44c541ab8b2201bc00181e512b5068e2bc85d70ba61dec1cf84c30b1218dc1cc839d094a113c0d580508313429c4cc899b011e262a0afc0d90809040689b84b10b12160c2618101083215e40f38637049e068c0cc81a10312292c518815f13290626089898b133238e44cd41018b12130c2bc87d903ce18dc51381130342261a064c7d912b5023e1b6804e80d7130c31b4069937e023c0c489c50a3a3ba4453916d10ba03647a0856b083200bc00380c900d204044f9836900d63bac4ca406b80d625ac1e88a48820304044ca816f0785040650a8a4880d3147477488a722da217406c88ab1e62229445485b10ad6160c2eb85c500d20f0c03584ff02de230438b81010ee61e0437f825f07a22572080c51d12de27d408084bb146501a628e8ee9114e19845da916d0f0a1a2c42e80d91166215445485b100d2044c108406980d208464cd89990ad61dcc3c0867102761bd410840c9811e06244e280070a3a3ba445485b10ad6252c3b98781128e1bd44a583990dfe032455342118732097c10880c91315097e1cc80c913d506264e28007011e24bc23e87d914521dcc2b69139115216c43c086f50732289c37f8a21019305441cb408f811e0324511408f800e271401789410b9a171412f864b134a28e431384770a460f24261839b031221fc44088a5235a3cc448b919907e246145da89ed0742258c51f808f1459062651c862708ee10641e4846301b201bc4c781d90786409480c86e30311023e297808e84bf0b3c51c806f131e076407a81899472148c2c184ff02aa05bc4f6872103122304516409981321032115c52b118108461c0828283fb14a4460419587320e6c29884ab0b3d05f67f584f8800f001c017417387320e742bf861080af078441a40478d2208aa003c04700ae25bc0b98057000e162421689f482e7015c003817d02e6011c0ca800f058e29320cac3030a661624145872b058e25d202bc0070a6616240be8173033e011c4e281fd00ae255c145872b1e3e25d202bc53300ae256c135892680af174c2e28427083215cc02b89690cfe060c087867512ea24043d58edd1c99015e493836b033e0a340aa801300361ebc02b804d096225644a8809f08ee065462782471e7d07f600389c503fa162421683990402153c00787af13d632bc4fb8571030624c48a089e883fb001c0be8173138a07f44979141138507f63b9819f0b0610640fe88270ffe21a20fec39904021eac3d7854f0ae628d40c18a2e835f10640cf858302bf15bc0d740c98fb22502003c0c9008e258c0be8173000e27b40af819f06d6313c19989a5017a25020d1c7750ee629320bec0c9008e035c4b185330b1e130c2bc81a109f21eac31b413783ba04da0b9c9c50192263c023894f020e264400d80210026008c2c4842d13020da42e985cd0426003c23a899b0d620e1434883da820f1ebc10040c9938a05cc064817d020e26620c2c36d052d041e4e28173019205f40838a4d102205542698f41114e43341cc854f1465041e1b589c502e603240be82a30902041c522417d8e7a1dcc2b681a3030a0dac0cf87bd02fa057c00389f6830b068c00980230042006c0c2899b114e19848d080071301068e40881550736130c29d808f0e5615b43b9873d0b060e6400980230042006c0be898106d2061445388a9116621148b685b110aa1e0c34e838d07161bd41988333062225dc3d480e109e226444c589850d7212ec28a83c908c21d442a4830906c506162b6913f0b32261423a8509125105f62b6877306d6067c26987ff1e82211c2d888a70d7e0d8c1b287830d3a43342cc86eb0cae179423c8705119619e2064c173008e27144a7819f02fa1dcc2b681c312ea1cac0c288a701923d044348956830b44fc0c2859881930dfc064417d808e25ba0b9c04702fa05cc4aa418592b211d4240844912d105f602389c50ba6175c0be87730ada1dec06b897506da06841cf857d0afe25744ad851508f2106477490971f7a229c4ab84ef06fa45b412f417d8b1e011c2e985d7149a25bc3bd842d13ea468448c8a7702fa159c1cf417d938a44fc50d859908ea12040838509162905ce0b18810820f271423e84750892286a02bc4ab0891011e02389c504c2015c0be836d0ee612240b9872f0346041c198833f030a067c2cd818b032e084416989010d22269410c832b146e01cc27f863f145a0a4c3b34185820e0cfc1988773091205cc1b6873d072624744c789770a421a3c78c83fb114e22ac45984f30e4a1c8c37a8661235a3cc442a86f30f1e0a5c1c689850d26264415d8185043218fc25f410786da1dcc41f838b0c2a263c42984e3020d068e2618261008e16244e285790c6e0664299805702fa1dcc2c181a3083215cc0c181af13221ebc13641af86da07ec0fe88988347130c13080470b1227142bc86370332)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac1818333001e041c0a6801d05a207f20a6c21308ea3b2c083800f01f6037c0f280c1008a450424e81b319f2346c6818d0d0cea15cc31283c90832145c1d0814c8367084c24e810702523b2c0d580fb01be079406080450a760dc477b891b10aa45f44e78d0719fa23a425d8517079206cc108422986e23bdc48b88db01be08a44c18cc28453330c31286c70d921a4433a8cec842303ec06f81e501820114537914104a62f345ea8485130618940ee8bc683fb035c1ad829b070a41ea0eec6751766043a0d5c1450fae011e02281e5001e041c109876b018232d46578cab1536450424e8ca7008e32a207dc35d028a077407d8a9b03ca1daa07dc35d028a07740d58a6f06de0d740ee82650fae31f4022892d156224bc5538ef703ca084c48a87c10182063423a91ad02c2145c0468709001603ea0eec1e91e2107165e2834914dd06ae0ef84bc83471dd41b6838b0c2a150442941958686047459d405784ea015c06f40bf89ee02fa0c4c51722a505f62bf831282ef1ccc41841738dfe0fd20b8c045155619d4551415386e6124a0a4c0330b4103862b880e0828314a41d641338e5608ca094c6d9000d01663498058824f0764472410983d20502070c5191889032621381c480eb146c03a40998ade04a204ac5750e2901e61b982a480b7067c2b6845680af016c02b8235046208dc823405b80b608fc11d824320c9016e8199031049240da02bc229045e016a02ac45309720ecc22a40518d5e015201cc3830d5e03e409980550f2610fa010c5d30b8a0082018c6ff237e01e2011c16300a1008634086ce802714cc02b400793660264010801301c200e40178007138a174c2e68031004602544c789410fee07643588a3f0f6e054a04ac095063a24a2011c399073601bc0118531012a24ec3fa84a103ca103411e89268133008400980e1007200bc003809900de008c04a883d1261008e4a080231445026601080130072001c04c89ed012a24c204cc007005e00e40708013004200c404c898f012a24a204cc13b109e16c404c894103b61fd4170894a813302540118a23021e28ea018c943012a28da010c01301c200e40178007138a147c01080310192026429c812705b6229c4948f411dda24c204cc0c90a3e026416d40318042038428f802f002600e400389c5004600c404c83511dd212045124099821208ac04c4109915216c42b4817112de27d41a183690ea502664f5895d07a228ca018c09303c600c43f5402181320082064c48112850086010894a813300840708109013207644cc4099938a00bc01c80e100460324084802101321fdc4cc40999502266a011c0d302e50086070802f0072128c2b6877307320c6c1fb86f50dfe00844c58a350fee2a9a009c9c5005e00e40708013004602641cc894b0ee60c6c37a86ff00422a9a04cc7d90496032404c87f70212261c28f856b1dd222a42d8899902e208ac4c540998fb2147c04c8cf91dd2229c7a0883309b2266a064c51f06da1c741bd8f1908f228a204cc0c912ea11e41bd40238026038401c80990046258c0a487d9144605dc51f87f700de263a0bbc71d1d7213644c74149813200e401189408133052401c401381c200e4017801301320526468824b1281049e2c7816311120e0c39d4099804627b44b184d10a4e28ec390839902762144452912d00f21bd40108a2c8047274c04c401381c200e401789c50a3e004c01182db115216c44fa87730ada05c43c086f504bd008e23c89310fb227a2010c52b103d004e009822b024d004e19b87210a3e0e6400980230736008400d87d9095e04ec4288853114a29dc3a690cd1dd21864205869e824f04ec4298a77219a2a9a04cc39900260e6c00d8531032a12ac04c40e1800e2762034c369056501460ee90d08073001c4ec85d70b8a0144003802f00d21ee401c87170c8a038424b8a3b0cd628b2070c5d70b8a01444e28007005e01a43dc803901c21c5c32283990902049c50d8a330c42335c85a90c11156132c7e3814512de0d0c8064127938a001c017806900a21ee401c80e1090209cc2b68595115216c434e86ff138d038650b8a43146e2914517847d19ae1bfc13788a88073001c4e283990072285c5218a37148a11f42b69139114e22a433085b1176a1a7452386f501c225a485383d10ca226446578447134d00e600389d90afa00e40038645138a19644b189590bea11f485d84b30c5212e201cc4c9000e19141cc83430afa049c3b9815109ba1bd40a480392145052618d8496824f0d0c51d8269143500e60a48399216a175c2e2817705ca0bd47e3909520be00e409382d9089505261cc90b50bd217b486082f520bd040637f8327113d01462c484c30af2014408081a10c6d0406028859100d200bc00381011322290c5238bb500de2464512829f0d5625a48a08942820301440178007138a040450c8a4b132a061448b891911020a7c1e686ab144e25ac8a089468203174c03485cd00a21ac40038645138a04044c2899b08fe18843488e372172261c2538928820300bc2e980690b9a014435880070c8a0404291862101d605241a18fb7129905264e289270c4207948118691129904062c8806f143a28445da8919053e1aac4ac914112710146017800700a2003c4ac8a190a4e07f450d8a13214e1bfc44f8985120e076c04b88a5225a) (ReplayFast.packedGroup 6 0x5c5358a7f023e2b6200bc0fb002e09ea048cb1d14fa2a5c62a8a6880030b2c00040298ae243fa00bc0d506e603ec53440018dc61b7c36a87ad0f5e005c01780df059a0004556802903b60b3415d83410722214479888a50426024453a9185149d02461a0839110a23cc442686610121000601481db04260b3487180a90576000453d8d1f06e610d41c6884d1e822c14533845b01b502a601481db04260b3415d83410722213442886611e620d041578091812229ac0ab8202812331541428a68805315e41098b3f005216a427f84050152024406f40a980023c1c778845b19fd02460008f071e063bc422d86271bce2e0462a8c10810b29fc0188a7c805300a4238407795ce2ba45398a59118e2b1a029c1130c4e2c9460d8c190062304a014c46f09f615442d440178dc61b7c00b82cd01be441c2078213030d005e01786e30dbe1b6c36a87ad002e0b3406f8053036e076c0148085051e42bc558802d86e629ba014c2130d6616440c3802d0bba00a41439074805b01dc7c58f9b1e9e00b42f3842f019501ee09a8a4e80ef438c16a405384262cfc0c3401781be1b8c36f86db0daa1acc2c88245059a005c1f7807b0bba0a1c81e8029154206dc59f4017859a091412686e30dbe1eb40428053209e0a3c82b801700ee09147e840178dc60a3c82b86df0a62104c00b8317209a0d8454e407b859a091411c86df0db61b541f7807b154101de10981db00ed01ee359859121c60b547c382871f122cfc0db80c31e95014e81d8287010900a605480ab0052416c85c82d11ef500a602980291ece3df4016824507de01ec0484029815600a412887e30f9e221416d90bf20ba179c21786570cf10b6e1f782d1091610bc83040a99f3a3d447c780a905a1030e01480a901861f7c3f191050f9e221416d8f9b1f16179c21783dc85b702441f78f8d085e122a00ac0151ddd0b662a9873883d7163c0f5427184e2101216bc1e7219d087e299888a83c3087c0f0403b80760ff216ac45b15490b46016917301210b3e0348cae83c304ac01240cb819623341ee41938a2e064a0e9c1e101da0e0c0e942c9866a20fa159c15700de0d0c32e8cf884cb067c13242af94fe4584538423f984608fc6184135826a299a151c10f1dfa20ca14ec29d186909ee1b68a7080ef01dc13d8a7106da29fa13dc2a3164501de1578429072a0dcc03b827a855f0a8c5be837916c103160628c2684b30acc15782591bbd0ace6038c3b06da2fda157c37306f235da129c2530742030214ec29d187d088e17d8222835337840898c0a832b1dd40ca891303510a966b98d790dfe35ea0b9d1cb02e50a8e543807715b50a7e16a80de835714943938691079206aa14ecc411876309c02e8c1a852704bc54d423782de0e0439b8236851b11745cc428b866e10f211dc41f062508de11d823685070cdc13c405b86d6016a0c1c57303050246016809080470df401140478f56011a06ec56f0761016606e8058810b01b404241fb86f207ea13fc003149d052e62482f3029509ee5b8836b165d09d61a18623095a0a62139c2e905d61f5a137c2f105e61f5a058c419016109b61b8876f0931023604687a284cb0dac24d41398eea04e48d0426186da2fd2058c4770861024e049863d1df202c212fc37f11fa029c11742538ab201120f7c51708ee07ba125c36d06e62fe2058c093095e02c2124c72f0aad091e16a801c848721148994241867e037a11fc3a1182d08f624787fa84770b8c19742378e6e0e041c34235869e1ea43b1862f0c6a0c1477d84c484670c2c347422f8d5e001c409422b89ca0d7a114c335221a0f3a0fcc7b903f1086e42884f3236908461aa872f062107f6049864883db19ec21041e98a1e13fc1ac863f0ecd077e2bc81db0b5907163b784510ada14841fd868f1e32229c45487230e4a19842d8878f02621794329821a824f03b409341b382c204c20d5cc4d0a86315a0d4c379052d063e29a81df02c6063a0c8c39d0321069e0d390552096091c78a41a7834e3cb411d8f26834f0904353419d87ca2d8a0c8c39b0322001a0cac58310c1064624f846c8133106404c418983b2068407381a9166206fa0b8c5a90b5a14cc3d841618bca23220a6c56d021e121c79a413786e2425a018c5710ede0d0c38e8030823b0e344268853020f198453b81a681f7457c10540f7832a047465840b5833e0dac14e409d82de0df407b40918bc60914861408d8eee1de4409873480931ae479740478e5614cc63e85f10ed1010e0ce8684804705bc07681d48017003c024802301f6002c12981e9018245040228213040211d424e87550eae02d402382291e520bfc0214047828a011a024c0231991010e04882c904f5008e07d800b0252010c37a8045011a2084024836706da008c5ed404383d203041ef9141008a159c2b88573078e2704677875700850236022800b04a603ec37a869d1202198404691a1031602744c18caf03da2f5204ec13703890236022869d1216223c8a081e9018233e468d81891306394c686404986d62082005c00f156203ec37a80450a76027406f835d03ca041c1098201018211d4496892f028a09940c8818d02c2023400580b502e22a8c0248aa6813b041c11382d1003a03ec0a681e5040203043aa880b013a32ba0a6c045044e0074199837104fe3bda07dc0fb01be)) (q (ReplayFast.packedGroup 6 0x9cc13788a30ede00dc38e873d0f1215e40008185041603ec30a8451078a244c15d85730b62085c33680ad0142026c0a08ec300320184229860f083a05da056c8b5080e02b48ad8b56830b0d9c14d83250c5a029c1f381e080cb1dbc032804f039101961b9811e80c3018403290f682b31cf400dc789016500560d08015003607c2059c1a103b615e400085890f6201ac59f818f002a14d40b18145016500560d081f1002a003400c805f04e104068d58100824b14a4127810b0aea088c2948001120a12ac37186dd028202841788ec282030e2c10d861480131cbc004409183a2040c048401d833e0652004c00902ce007204ac58502b101e6769832480df01bc6f140719b8203ac6004029805235f46a0402980f200a2000c001005d00a61bb8bde803b0bc4174832880030114000801d03ce00a43d880b900e2030408784a701a609dc0778125044a08e415d809501d60d0c310810117a1043e05c868501de079c060815f044a08e40c2810f01d62f340c3c05d17a1043e5eb82a319e9037624281dc80e3000401487b1003a079c0778026805300740f38579008a00043d585331de604a40b8826b093a1a1401480c100e208745a8407181861dcc23a8073030e06840388675021e06bc480890b0cc221e444781ab1a06343420c80dc8357060c32f8ca880e311d467c89c119da01c40d582b70311061e0c382a303522f6a0c3ccf9179a061c67640c3999232ec0c18cbc8053079c7798b4b0af2079c0b8849d0a6609ac09480730052346c4e780c11a0e030c67e41af869e05bc3978f431cbe06ec0c440c38a4a0f2403884bb018606240b78cae80533c9468d8bd519e6330c68381af19f90076000801d017200a452981db049b2ab411ec24d1539025666280cb17ad00a6000801d0172294c0228001003a02e43d8823d03422f0c0608aad153a2a6c07b83df0e4209e45538029012908f600e823d155a09368538a6e847b2b540018a7084732f1c0018cc4830b054470d82f31e85057e33a8bcd01c3000c67a404397aa345c8538cc2805315e40a888a3124a093a00ec579008a00043d5801d0052057c2d281e5036e076c0d6824d0b12106c11e80430cb60384898415f8a661554128827f0af205c423a8ef300e62d442c28b3d01822d1c5a28517079212ec3488185122a245c11c88810e4e119c0af889484ff15e40b88475156209ee3b78a9d04f6245c44080c1154a0f2434881ab08ce26e454d427b86da1dbc32f8297063a2ae2128cef3049b294c120cab1153a29bc5528187833e1a440cb4029803a1eac0228001030e16940f28b4b030e346c0ed80730af22f546618d07097615c40144187884e01cc2998ef30aaa2d2c792808f063a32bc2448d1a811f346c4e889cd17aa330c6838cfd1d72067c0cb818b0ae21a4c34a87231202023a00ec7ab008a0004120801d03ca076c0c38aa3048b2a741518a6e803b3bcc00e8a5284730c7459d418794d6295c0c38a4e803b2a8c33a857902e211d403980c10d0a0f7c55383a1202a08e4025884f1e720072120c001155500767ff839106b2007204ccd4b1aca02646ad423990e616c42834225969a000c58f421d968a060c5a141b38cea2d0a0d4cbcd03062f3a0c3c1fb0b62043c52e415f82aa057a091cb1d15ae1dd4244818681c314043ea40db94fa20fc56b40cb82ae0992014c19f06f216143b781b72372062c3ff890111321ba40984017822606a45ff8c0318021dbc0144001805e1eb43d780171a3e005c3d7800101b6084a000c001002e1ebc5a680450ede005c3d78489063a32c2061c5850e4e23d466a40018186005c00087af0196093c06dc4b11559032e5568b3f0962049409180d31dca03645a68bd706e6036c3ff8f4121da21341c58d09018233d41d082250439030e00b87af03ce2ab2047c1b304b5005e06180cb002e032c0d080c3167e1eb4022808f01c202545a88343047212c40ce423996a202441b3823881c31294085824f0122144c1b380e104730d0c1c5884f0b6234340bd8cc8833b2a9c56c8279063a41b2070c24f16e22e940bd86ff120e2294896831d16bd023e02280cb0342030c59f8239094a025404783430062458465f40958af20252047c0e1011e2d1c0278e3906ce1244145408f99de023c5b240e1968e1c741208e39033a0382120ccef04f22d9211cc24f01220d9c027876f039311445a3418f8962156c27f80f4812b054404a81be830f0c7456140cb81862cfc3d680cb042614d48a384a50536395c022800317a2013c5ed40cb81862cfc00087ad008a000c06584b1024a093c069811f18362ff461a8cf902e71dcc014c173005104d60278bd08197030c3d6800317b6030c0658044823f1dbc08f836d009e1144593411f964200c45f940cb8e3a000c13f8a7100622ed455389150a52034445286f50689030e2d2821303b601143d680c301962f6c06ad0a71991032e0f3876f005a1142061c1e714a502ae1a18a7d163a055c32e40a984ae2b9a037cc0d00de3712000c001005d005e29a818f05e21f12000c0010dc61eb43d7801701520a5404840a98426036415d82cb059a347c58c876f015209040548391109a3d0412580db14f502a65958373071a21347a0866109da072200bc7ad05761b8c00082cb052a02441668016812315e40ed82dd09fe16a200bc2130122) (ReplayFast.packedGroup 6 0x440228aad07ae0a440f383ab0d0a004c0378dc91bb630246e08d79003a3742009d02b02be345a008c5790b12077c27c81db034213fc294853100d6101400880ff13aa0622008c1a103fe2be4553901715e1002e009800f00021644022820100160eac008807b06860acc157400b800208040078591002a274c1eb81e702260a7408f800a802b0004100800f0b22004400c807a802700040098045000213e427f80f503b613e427f87f906ce08045538011009e0054535401383b644f2007c0010402000416b800f005d00465728ae900ee13e40ed81a109fe14a40e783670151003e5298011002600042998339091e13e40038a6f153a20fc1988335008e2a6c496800e80270004008853309f20ce424782c5084e01cc0228241011d0046529824d0022004c000801700321a6c252848f048200ca00cc017154e006455690a700622b6200cc08514f5005e0558b18802700040ef84a5002613e4294848f08ea048c0ed827b163600561a1819c8027000427c8529154e2c5c58980311629004600084f903b6068427f9192801f0dfc046400d8e5614cc000813305e61da2005c06f002e3022000c02f001a003c005800100221eac0948b51028a277c0844011801e00340f380190172089400c87b101de003a006c001001e00640f38045001a1eac2998835002600544e9800b00e61a140408bdb19f20a8c33a8da9068e362a006c04500321ec40098015001e274c2bc800100220034342801b0a5205441d3401b83ce057c4e98081202a08fc67a82a3198900364e981e70af201b413580d3094e008413b84410a260034096803f027e08ec00d815703021fc47988f4110a220cc14c8a03223e31c200dcc17132630a488f847f0c9a2edc80c401180260054022800f03ce006400080eb06860044342815f1ffe0bcc13790290dfe2f42008c34313a6079c2bc80d3094e008413b800d025a00fc09f832104ea08ec5dd8989223d0036069860d00221584006817c8027003c0778001001e079c0e681a10032002c2bc87b102e2004c086810319f206fc1e1816f025a005402286750032003c0f3857902e211d43d889d3001601cc178868501320cd474340158032002c00a87ab1a350056007801900021ec402189d303ce15e40d08091039a00543fb8367000e29046f68caf109614941028228802b0d0c0f3857900da0684048836707162144798817f040604b40aa81bf01fa1012007c01b001e294c00d87ab155a005411e403394ca29e449a8b12802b076c00d85790002003c00a402d8456240200dc00b156100663d687af001600640f280b31a3e000c5ed401980161ebc3d680b317b6347c3d680d516a1002e3c4800b003204a40f3857900021ec40b88117003605141ad81090b8e173c0fb81f503fa015a00dc01b0032002c3c4857903ce05c424e84a7005a0004081810d022e04a403680450ede39c401980c1006a14940ab8101067e037c03f8089022a04b40c087f10316030c661403596862d140c18b4a806706a45ea402d8f120dcc1b68259018a2fc40c18bfa8033002c166800b03ce15e40b68789003600b41c280190f5e092c00584b10ab613dc0f38213008a1dbc12789d30af200042c4803301fa06f401a824b224a1e3a019c00704961dbc036812101b200cc032865f006b03dc30040338242017c008803f1eae04fc4ea823b223d00b600c801b0f5e002c258855b03ce084c022824f13a615e4000858902da04ac12584ff09fa13dc3b78789000e00b401e81bb0362034c06681bd00661a2c06786630f1e02fc30085c10ef60cc42ec822d223e0832019c0351cbe018c012402d800e04ac125806d0242036402f802d002206fc6fa8053033200cc426890104b61bd41c583311cbe03a4020830105a6151c5eb40358696018c04f40338ede16147a0866102f213cc27481cb113630a420c8c22802318342b08267002205f2016cf5705d20bc408c401b8342002c0f38579000200b400d8789056205c408681bf02060f0c0b782e913a6039c7ab82270a1e1434281803f022e11d40098533039a001c2c4868500e60bc417c82fd1ce2012c3b381eb04ba18cc05290d7006600ec8148fd5202a3f7c7c290271ebe17ac01a83fc807700ec7e780611fad00ee2f381491ec23d6c7a4803b1eb9018612986b919e500ce3428e8f00660184818903f208a0c1c1298ca680c3179c0a48f4d1ee23db401d8f6880673dbc8248f91211e424483380330bd60ff2016c2130206020a005c789005a018400587b080cb35846a78d4703de355a029cda51b0e364c0f78d9a805b294c022876f0f1201843d880530b0a00040368073005a2a9c08084bb0ae20cfc54e8a6f033e032c0c581fb032e226448088470f060d9435c80af04c501863d780191559014e000857903b6005600a83df0181006600c81e50a6a056439e878910161ec408d829b0216395c02280030269006600c80eb03ce056439e87890f6212c4127811f00321e2439e87b10962156c28984ff09fa079c12780eb13a605642bc8bfb165a30cc60c8bb50eea0db41a184bb12360fac42a861900a60e245e082bb02da30ac1e4809517d20d2c8ad82e70231006600c87890e7a1ec40ac8125008a000c08f40198f1215e42c481ad00d606d40db85a30b4a0564000804500ca4454482815900ca386c38682fb0dea))) (q (q (ReplayFast.packedGroup 6 0x330c1368ca0806b0024006c00319910026001802f0ada0024625800d195e0f448d0891914ee00d40398037219a30ba01bc07301ae43345d040358ee632bc01b8d16801b00bc001800906da15b46258773006a00e40068bc501ae2cea01cc56d0a421a3c1fc86bf115219842d8827d0f1d00d62b68c4b006a00345e2403586da003401a8b3b02c6075c00880f504ae2b0201ac36d0ee61144658400d86da04e2004c00d001232bc1e88073175a381c06b806918750026004803507a232d201ac73d006300f45ed400981ae002465a400d801a00765ed84a31a3d003665a800902c6075c00880f5163641b41418aa680130f445a84003808a000c00f8009000600bc006801d000200c45a489c913962372018c001041e003a00ec009056a00360048003005e003400e80010062343a019c983169227244e580df15520d6c0a284a91de63ccc043816519c60afc31280dd19e100c63b98033130600c41a7872b06fe00541b5819f04ca0e340aa8243109900ce000802c806300046568369071a21347a08eed002900b655480bd169100760068009000600bc000801d1a1e260c010c0cb00290076016801d00022724010402d8002272a00ec001001f2f4c1648cac801b000c00e400b80022aa2004c003001a001e0008d10800700bc0078007000601143d480730e560024005835b06221b4c37a87e50eda00d428a851d1b01002e5e38b3d01e2083c65040098ada1ea4039872b0012002c05a833100620c4437a869d005a006a018cb4700d2083c59d400b801225ec58f897f11b900262b6852107a2470c00d88a70dea3d04419897b12fe08d45e24003808a001c007802f001615b40398bc7198632fc4d989af0a2a4334459885500060fe41c8836706de328401080df067e2cf429d8009004f078c54e400393661cac15d898306b22a7405e8b3d01e23284019837f0006224c01390d90c5a1e5431d82df04bd002e0178007001e003401f805b00161dcc2b680730e56000458f8bd512fe2f4429d835b028a053428a90cd179a00e41fc88a90afe0da42d88bc50f06451c27380310cda078c0db85f3050100fe0058073004a14ec01f8167228e078c0978ea4807f009401f80bd13062f5465780691a0d00fe5538a6f007a0b3a012cb1f007a2d2a005c56d0a420f448e188a711663d0442a883300160e4419f897b12fe2f1406f8021804e18cc31d8efb0041002e2b685212386229c7a0883307a20aec4bd8bd5178a0dfc4c1834f004e18b4001863b0015001e00782b5008a00bc00780d7007e001c3fb8aaa800f00bc007807301ae00fc11b81a1070205bc0ea8067012e06dc0dc834f014e1fdc095856d0e5600040288447055603cc00387a7004a037c3b6855f154e433445488b30b6221543c182990cda01540d9403f81de294c54e83d1153500f62b680b500b6067c1b587730d7e0af47a0884509a6219c1b184e502b6085400d400f805e0034000803d008a33142b684cf17ae02d455680bd03c6037c199800f196100f6017800d169a0114662852107a21a3c65888a71e8220cc5eb87f7155900ee00d8044807314ec3b386f5003500d62b68232803715b400d4033869e0dfc053871105d601e40104031869e0dfc0538639055200861a78020804f0d2c39b812f06fe18b427f82eb0ecd008612f870b0989006e2a5869c801b003400d8044803f0004660400d801a00761c1800110122aa2006c0450706222449e88a90b620e0c006801d070605ec4048aa6801b0e0c006801d90122a72006c93d116621544558f31114a22a42d888a722da15b4017869d02761bd40a88c53221613fc1c183c101b2068401c88090e7a2a845528a5315360a4c8c280b1001a2a2a00dc02f0036007400f8bc70ee60c6c37a86ff1d962f4200fc02f0946006a00ec02f0036128c58f8bc70ee60f4449e831b178a22ac37a86ff114a3cc45e8815101a2442c27f81051795006e0008015002600660d28aa8802b00045e94013800233048538b48801b0e040b783c1046e000400682ab03f1003e0a2834d031a451c27d81670e6e397c0f9800f1cc2001c0868e1e802315f40a5400f828a07cc095834d1cc2422c0c6400d834200e400383830e6e05bc1ea81a1000207cc0958097046e02743bb81b7044207b477d83bb05b1000e1bf800280170b7c11740038e6e08642a6830c8003002c0078001002200340f383ab043e0f5c3428045005e03040018d171a1219d4064810e8007079c060804507ae087c1d5800303a6061c013400d8af20004100801100160034022802f1556294c12281db227a0b040608aa700ba2ab2006c57900020044005800d227a0b040608045155a2a9c0b98a9c801b002c07280070002076c0098533001a0ce400a80188027076c0078591029d0046005800f000200442bc82c10036070400980e100e1004e2bc82c104022b7400180131721006e000800b001e15e42d584ff016e2f32008c1e700210066435830505e60b8c3984013805e0e8c67a400b801614cc000888b0025005637086d1003d004e00980010402294a009c0110002002c299857909f20ce45588013005e01141228aaa8027000441b802f02ea002c00980150ede005e2448a9a802b2b0c19a80da802714cc000872f069e01343b4876501421b8417d81a701bd00460078aa28017002c00780010b22) (ReplayFast.packedGroup 5 0x229c45582bb06620cfc38c84ef0e461c9409887030cc246b406f82070cda1e3c31f8bcb0d16194c372816105ee11d48bc4017805e000c00b8b5107a232d400184d91561005e017856d002e00cc1fb8aac8067000c00080170f6600bc1b6877303b200cc228848920220df4658403383b2005c017836d0ada2a0459d8b4d01ea0ae402784ff0dea03445a34017805e1dcc2b6803303b2068c00b8a53067e0a7a019c02f0ee600cc5408017802e294a019c02f0ada002401985210076068c37a833f01be07a407a403380e600bc1b687730ada00244a98955168e145454080f51676468415c813712361bd423a885503d2037c19983890576049a018c6ff003500a6001838500021ecc0149010805b18fc8ad402380120b2c1a5872f0045009648081071215008e10c863f153e07a4173832a802712bc0454009808a000c00080091a2a00240008d0f0012004c00f4019800235d2009c009004600040098015004a00646884025801200040098175005e2aa401681e30065004e0048013003d00860008b6a802700040118009004200546888013005d0086004802300021dbc00a819f00e62d240178d05032e07ec01085710091008e00480010046058c01280d703ae22240088e0d06ce013c70140258046058c004800101ae075c041888900220d9c0188a8101f200946824031800236840278dac804b15c43b780010062244c2d88024806346846b388ad1aa9009687f8d10804700043b78009005e008c5a484891959008e0d0800100462aa2004c045000600042b68009006200943da8035006e00fc444802f06ce00e42a28db2806b000400187b5001200940188035007900fe12c85451b66312c61b403d805e330c01cc56d07ee345a01ac76f0ada1cbc039834f006a096401c83fb0dea1d9428985370d1e3c6445388a9115613cc39187250cc216c4798878f0262194c2f2803d16da2fdc4ff8a011b4636140e1816b117201d40cd8059022100f66258bd48073301c6258d76806b00d401c836d198500e608e8a8103b2091a01acae3150100960188009000600043da8025006a00bc01b83b5178e128c6624037869a084437a82eb07f60d9c1244035805e0db408e83fb13061bd405e82111d96095c55640258ede00940178b3d00720d9c1b98bc702de095454e40258ede15b4017836d07ee00e401284d914a500c60018d1b0012000c0178035199201cc39e803702ea035c018403796a2343486688a711663d0442a883305320a7c5ed40359992053401a8cf90afe00dc1a6801d1a1a075c8a54037806a347c5a88d0d068622d41348cea806b145400d86ff1a3d00260178009006a)) (q (ReplayFast.packedGroup 4 0x431c1b68c04801b00045a44005801a00740028017178e16e437a83730a8a006c6628ecb197e1b3465080270efd007600d876f002e00145f6801d1af200ac18d802923760a9200ec0731ae61b34691815d0efd006e0028017005e15b400486b3178e0dcc0a985b9023a00941c581310bca2cf4290910f067e3c6445387230e4a050c32982c3105626c44d688b8801b00140064017800a000c6648017000a2a7200bc147005e1dbc00281d915022cf42448ca0800b000c002801b005e007400b81630062075c0084031803600140018d1f1a1a147c018401b800a000c019802f00e62f6c686836b033e1dcc2b68515219a233c00d88a711521bec7a088450b62134c0e3836506c61e0c0ad9195051100162b6802f000a00d462583f717ad00d601a80050ada312c5374035802e0d6c002856d005e312c3b98009006a05140f180731de625fc4bd8bd1178a024c043807d0a2a2f2c15f813709062f3201ac01702ce078c2544005805e0db400b856d000600040b180330f66075c041888900220a8415682a71fc215140d1811d004a0fec7f2902d046218244eb8d0902621c0c37d8657027a0012019c0d7002f0024001802f002e00cc5a880bb17b500ce3b9856d0d660db46258b1f12f225f4290845100761a3c1fc81a31e3200940e28bd70dea) (q (ReplayFast.packedGroup 3 0x2d22004c005003e00340048005000200540cf8f1f19590026004877f03c60014005400d81ae0026002800b0ede0014000800d0012006401084891a590026004800d000a00040398013005e003c5ad82c71651004e166800101ea076407380ed02aa14340b48191018e0c644e48cad1a0a33c467d91090e4e064c0098ce2801b00140008cc1001a0bec00482cd005a0024002807309b2003437a80010006005c00d801c802712bc166801301c500763b7858500022ca45cf889f033e12ec2b8890111360f147a08661082e13cc0e5878f04120a32006c0050002330400284d900460034000801b805e2f4c29f80de802f) (ReplayFast.packedGroup 2 0x8a001c0018001000a3452003c005000600040048007001600bc0068d11009e2aa40d281e3131e26340518c2c801b431c13040078002001400581631112075c0088367000e013c6824007800a0024003400b800a002401780070ede007c1b6800108a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31601 : (runProg 6 (evenMask 217) (s31601,get4 s31601 0) p31601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h78 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z7359 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4539 u93 93),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1875,(R Z5269 u96 96),Z1875,Z1875⟩,⟨Z2575,(R Z5852 u126 126),Z2575,Z2575⟩⟩,⟨⟨Z174,Z3684,Z7648,Z174⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z4784 u8 8) u22 22) u86 86),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2057,Z5383,Z2057,Z2057⟩,⟨(R (R Z2782 u86 86) u126 126),Z6302,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z384,Z3873,Z384,Z384⟩,⟨(R u90 Z1357 90),(R Z4884 u8 8),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2232 107),(R (R (R Z5492 u22 22) u86 86) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R Z6773 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z587 u16 16),Z4206,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1617,Z5022,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5719 u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7056 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,(R Z7388 u16 16),(R u65 Z30 65)⟩,⟨(R u87 Z980 87),Z4628,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1930 109),Z5288,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z6006,Z2645,Z2645⟩⟩,⟨⟨Z192,Z3735,Z7759,Z192⟩,⟨(R u87 Z1188 87),(R (R (R Z4804 u8 8) u22 22) u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2086,(R (R (R Z5443 u22 22) u86 86) u93 93),Z2086,Z2086⟩,⟨Z2821,Z6464,Z2821,Z2821⟩⟩,⟨⟨Z403,(R Z3973 u8 8),Z403,Z403⟩,⟨Z1400,(R Z4926 u93 93),Z1400,Z1400⟩,⟨(R u43 Z2249 43),(R (R (R Z5508 u22 22) u86 86) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),Z6821,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4284,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,Z5043,Z1742,Z1742⟩,⟨Z2479,(R Z5738 u93 93),Z2479,Z2479⟩,⟨Z3260,(R Z7178 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,Z7424,(R u65 Z64 65)⟩,⟨Z1003,Z4710,Z1003,Z1003⟩,⟨Z1981,(R Z5312 u126 126),Z1981,Z1981⟩,⟨Z2673,(R Z6108 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z247,Z3793,(R Z7848 u64 64),Z247⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4846 u8 8),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5459 u22 22) u86 86) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z492 78),(R Z4032 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1431,(R (R Z4957 u22 22) u86 86),Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R Z5671 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3056,Z6874,Z3056,Z3056⟩⟩,⟨⟨Z724,(R (R Z4338 u22 22) u86 86),Z724,Z724⟩,⟨Z1780,(R Z5206 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z5765 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7280,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7483,(R u65 Z116 65)⟩,⟨Z1027,(R Z4745 u8 8),Z1027,Z1027⟩,⟨Z2017,(R Z5361 u126 126),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z6240 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,Z3842,Z328,Z328⟩,⟨(R Z1306 u93 93),(R (R Z4863 u8 8) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2212 43),(R (R Z5475 u22 22) u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,(R Z6708 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),Z4103,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R (R Z5002 u93 93) u96 96),Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z5695,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3099,(R Z6929 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z812,(R Z4470 u93 93),Z812,Z812⟩,⟨Z1840,Z5249,Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R (R Z5786 u96 96) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,(R (R Z7319 u16 16) u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R Z7371 u16 16),(R u1 Z14 1)⟩,⟨(R u90 Z923 90),(R Z4550 u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1882,(R Z5274 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R Z5860 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z3708,Z7664,Z179⟩,⟨(R u87 Z1176 87),(R Z4790 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2066,(R Z5388 u126 126),Z2066,Z2066⟩,⟨(R (R Z2786 u86 86) u126 126),Z6324,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z389,Z3877,Z389,Z389⟩,⟨Z1364,(R Z4889 u8 8),Z1364,Z1364⟩,⟨(R u107 Z2237 107),(R (R Z5496 u22 22) u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2975,(R (R Z6778 u16 16) u64 64),Z2975,Z2975⟩⟩,⟨⟨Z599,Z4230,Z599,Z599⟩,⟨(R (R Z1647 u30 30) u64 64),Z5028,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5723 u93 93) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3211,Z7069,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R Z7393 u16 16),(R u1 Z36 1)⟩,⟨Z990,(R Z4644 u126 126),Z990,Z990⟩,⟨Z1949,Z5295,Z1949,Z1949⟩,⟨Z2650,Z6032,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7765 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1192 87),(R (R (R Z4808 u8 8) u22 22) u86 86),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2091,(R (R Z5447 u22 22) u86 86),Z2091,Z2091⟩,⟨(R u87 Z2828 87),Z6472,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z4932,Z1409,Z1409⟩,⟨(R u107 Z2269 107),(R Z5656 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3021,Z6833,Z3021,Z3021⟩⟩,⟨⟨(R u109 Z659 109),(R Z4308 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1749,Z5050,Z1749,Z1749⟩,⟨Z2483,(R Z5742 u93 93),Z2483,Z2483⟩,⟨Z3295,(R Z7184 u16 16),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7430,(R u65 Z68 65)⟩,⟨Z1007,(R Z4724 u126 126),Z1007,Z1007⟩,⟨Z1988,(R (R Z5318 u22 22) u86 86),Z1988,Z1988⟩,⟨Z2677,Z6132,Z2677,Z2677⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3810,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1233 87),(R (R Z4850 u8 8) u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2155,(R (R (R Z5463 u22 22) u86 86) u93 93),Z2155,Z2155⟩,⟨(R Z2866 u64 64),Z6604,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4042 u8 8) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1437 u26 26),(R (R Z4961 u22 22) u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2310 45),(R Z5678 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R Z6885 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4350 u22 22) u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R (R (R Z5212 u22 22) u86 86) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z5771 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,(R Z7294 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7526,(R u65 Z128 65)⟩,⟨Z1031,(R (R Z4749 u8 8) u126 126),Z1031,Z1031⟩,⟨Z2025,(R Z5365 u93 93),Z2025,Z2025⟩,⟨(R u113 Z2725 113),(R Z6252 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3848,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z4867 u8 8) u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2217 43),(R (R (R Z5479 u22 22) u86 86) u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2895 49),Z6724,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4108,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1573,(R Z5006 u93 93),Z1573,Z1573⟩,⟨(R u45 Z2330 45),Z5701,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3103,Z6947,Z3103,Z3103⟩⟩,⟨⟨Z821,Z4484,Z821,Z821⟩,⟨Z1849,(R Z5256 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z5802,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3413,(R Z7333 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7376 u16 16) u64 64),(R u65 Z22 65)⟩,⟨(R Z957 u23 23),Z4592,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1887,Z5278,Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z5871 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z184,Z3715,Z7683,Z184⟩,⟨(R u87 Z1180 87),(R Z4794 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2078,Z5403,Z2078,Z2078⟩,⟨Z2795,Z6356,Z2795,Z2795⟩⟩,⟨⟨Z395,Z3881,Z395,Z395⟩,⟨Z1383,(R Z4897 u8 8),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R (R Z5500 u22 22) u86 86),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),Z6788,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z614,Z4240,Z614,Z614⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5033,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R Z5728 u93 93),Z2435,Z2435⟩,⟨(R Z3236 u64 64),Z7114,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,Z7399,(R u1 Z40 1)⟩,⟨Z994,Z4684,Z994,Z994⟩,⟨Z1962,Z5300,Z1962,Z1962⟩,⟨Z2662,Z6064,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7805,(R u65 Z221 65)⟩,⟨(R u87 Z1196 87),(R (R (R Z4812 u8 8) u22 22) u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2095,(R (R Z5451 u22 22) u86 86),Z2095,Z2095⟩,⟨Z2834,Z6488,Z2834,Z2834⟩⟩,⟨⟨Z474,(R Z4004 u8 8),Z474,Z474⟩,⟨Z1413,(R (R Z4937 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R (R Z5661 u93 93) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),Z6863,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R (R Z4327 u22 22) u86 86) u93 93),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1768,(R (R Z5193 u22 22) u86 86),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z5746 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7232,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7448,Z88⟩,⟨Z1017,(R Z4735 u8 8),Z1017,Z1017⟩,⟨Z1992,(R (R Z5322 u22 22) u86 86),Z1992,Z1992⟩,⟨Z2681,(R Z6169 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z284 78),Z3818,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R Z4854 u8 8) u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2178,(R (R (R Z5467 u22 22) u86 86) u96 96),Z2178,Z2178⟩,⟨Z2872,Z6620,Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4060,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1447,(R (R Z4965 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R Z5685 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3079,Z6898,Z3079,Z3079⟩⟩,⟨⟨Z774,(R (R Z4355 u22 22) u86 86),Z774,Z774⟩,⟨(R u43 Z1802 43),(R (R Z5216 u22 22) u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),(R Z5776 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z7301 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z150,Z3671,Z7558,Z150⟩,⟨Z1035,(R (R Z4773 u8 8) u93 93),Z1035,Z1035⟩,⟨Z2047,(R Z5370 u93 93),Z2047,Z2047⟩,⟨Z2737,(R Z6264 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u87 Z336 87),Z3859,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4873 u8 8),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u43 Z2223 43),(R (R Z5483 u22 22) u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z6732 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4117,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,(R Z5011 u93 93),Z1579,Z1579⟩,⟨(R u45 Z2335 45),(R (R Z5708 u93 93) u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3113 45),Z6979,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4500,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R Z5261 u93 93),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z5814 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R Z7341 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7383 u16 16),(R u65 Z26 65)⟩,⟨(R u87 Z967 87),Z4612,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1892 45),(R Z5283 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z5976,Z2628,Z2628⟩⟩,⟨⟨Z188,Z3721,(R Z7753 u64 64),Z188⟩,⟨(R u87 Z1184 87),(R Z4798 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2082,Z5411,Z2082,Z2082⟩,⟨Z2815,Z6404,Z2815,Z2815⟩⟩,⟨⟨Z399,Z3885,Z399,Z399⟩,⟨Z1391,(R (R Z4901 u8 8) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2245 43),(R (R (R Z5504 u22 22) u86 86) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,Z6800,Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4248 u126 126),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5037,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5732 u93 93),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,Z7152,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7408,(R u1 Z44 1)⟩,⟨Z999,Z4700,Z999,Z999⟩,⟨Z1973,(R Z5308 u126 126),Z1973,Z1973⟩,⟨Z2668,Z6084,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z231 65),Z3769,Z7834,(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),(R Z4842 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2100,(R (R (R Z5455 u22 22) u86 86) u93 93),Z2100,Z2100⟩,⟨Z2844,Z6544,Z2844,Z2844⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4016 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1421,(R Z4950 u126 126),Z1421,Z1421⟩,⟨(R u107 Z2277 107),(R Z5666 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),Z6870,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R (R Z4331 u22 22) u86 86) u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1775,Z5200,Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R Z5755 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7251,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7474,(R u1 Z100 1)⟩,⟨Z1021,(R (R Z4741 u8 8) u96 96),Z1021,Z1021⟩,⟨Z1996,(R (R Z5326 u22 22) u86 86),Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z6204,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R Z1278 u26 26),(R (R Z4858 u8 8) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2204,(R (R (R (R Z5471 u22 22) u86 86) u96 96) u126 126),Z2204,Z2204⟩,⟨Z2879,(R Z6688 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),Z4088,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1454 90),Z4996,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2321 109),(R Z5691 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,(R Z6916 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4360 u22 22) u86 86),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u107 Z1819 107),(R (R (R Z5220 u22 22) u86 86) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R Z5782 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R (R Z7306 u16 16) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3677,Z7639,(R Z162 u8 8)⟩,⟨Z1040,(R Z4780 u8 8),Z1040,Z1040⟩,⟨Z2051,(R Z5379 u96 96),Z2051,Z2051⟩,⟨(R Z2757 u22 22),(R Z6288 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3863,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z4880 u8 8),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2227 107),(R (R Z5487 u22 22) u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z6748 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z568,(R (R Z4193 u22 22) u86 86),Z568,Z568⟩,⟨Z1588,(R Z5017 u96 96),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5714 u93 93) u96 96),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z7016,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4529 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,(R Z5265 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z5831,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,(R Z7355 u16 16),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7360 u16 16),(R u1 Z5 1)⟩,⟨(R Z906 u22 22),(R Z4542 u93 93),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1876,(R Z5271 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z5853,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z175,Z3686,(R Z7651 u64 64),Z175⟩,⟨(R Z1068 u23 23),(R Z4787 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2060,Z5384,Z2060,Z2060⟩,⟨(R Z2783 u86 86),Z6304,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1360,(R Z4885 u8 8),Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R (R Z5493 u22 22) u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R Z6774 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z588 u16 16),Z4208,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1618 87),Z5023,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5720 u93 93),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7060 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R Z7389 u16 16),(R u65 Z32 65)⟩,⟨(R u87 Z981 87),Z4632,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),Z5289,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,Z6008,Z2646,Z2646⟩⟩,⟨⟨Z193,Z3739,(R Z7762 u64 64),Z193⟩,⟨(R u87 Z1189 87),(R (R (R Z4805 u8 8) u22 22) u86 86),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2088,(R (R (R Z5444 u22 22) u86 86) u96 96),Z2088,Z2088⟩,⟨(R u87 Z2822 87),Z6466,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z404,(R Z3974 u8 8),Z404,Z404⟩,⟨Z1401,(R Z4927 u96 96),Z1401,Z1401⟩,⟨(R u43 Z2250 43),(R (R Z5653 u93 93) u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),Z6823,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4292,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1745,(R Z5045 u126 126),Z1745,Z1745⟩,⟨Z2480,(R Z5739 u93 93),Z2480,Z2480⟩,⟨Z3261,(R Z7181 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7426,(R u65 Z65 65)⟩,⟨Z1004,Z4712,Z1004,Z1004⟩,⟨Z1982,(R (R Z5315 u22 22) u86 86),Z1982,Z1982⟩,⟨Z2674,Z6112,Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3794,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z4847 u8 8) u126 126),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5460 u22 22) u86 86) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R Z6565 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4036 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1432,(R (R Z4958 u22 22) u86 86),Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z5674,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z6875,Z3061,Z3061⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4340 u22 22) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,Z5207,Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R (R Z5766 u96 96) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7281,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7502,(R u65 Z117 65)⟩,⟨Z1028,(R Z4746 u8 8),Z1028,Z1028⟩,⟨Z2018,Z5362,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z6244 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3843,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4864 u8 8) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2213 43),(R (R Z5476 u22 22) u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2886,(R Z6712 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z545 107),Z4104,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),(R Z5003 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2327 109),(R Z5696 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3100,Z6939,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z814 78),(R Z4472 u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1841,Z5250,Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R Z5787 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,(R Z7320 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7372 u16 16),(R u1 Z18 1)⟩,⟨(R u90 Z924 90),(R Z4552 u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1884,(R (R Z5275 u96 96) u126 126),Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R Z5862 u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z180,Z3710,Z7674,Z180⟩,⟨(R u87 Z1177 87),(R Z4791 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2075 u8 8),Z5392,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,Z6328,Z2787,Z2787⟩⟩,⟨⟨Z390,Z3878,Z390,Z390⟩,⟨Z1365,(R (R Z4892 u8 8) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2238 107),(R (R (R Z5497 u22 22) u86 86) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),Z6779,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z608,Z4232,Z608,Z608⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5030,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5724 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),Z7077,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R (R Z7394 u16 16) u64 64),(R u1 Z37 1)⟩,⟨Z991,Z4648,Z991,Z991⟩,⟨Z1955,(R Z5296 u126 126),Z1955,Z1955⟩,⟨Z2651,(R Z6040 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R Z7767 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1193 87),(R (R (R Z4809 u8 8) u22 22) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2092,(R (R Z5448 u22 22) u86 86),Z2092,Z2092⟩,⟨Z2830,Z6474,Z2830,Z2830⟩⟩,⟨⟨Z455,(R Z3988 u8 8),Z455,Z455⟩,⟨Z1410,Z4934,Z1410,Z1410⟩,⟨(R u107 Z2270 107),(R Z5657 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3031 107),Z6842,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4312,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1754,(R Z5052 u126 126),Z1754,Z1754⟩,⟨Z2484,(R Z5743 u93 93),Z2484,Z2484⟩,⟨Z3296,(R (R Z7187 u16 16) u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7433 u64 64),(R u65 Z70 65)⟩,⟨Z1008,Z4728,Z1008,Z1008⟩,⟨Z1989,(R (R Z5319 u22 22) u86 86),Z1989,Z1989⟩,⟨Z2678,Z6140,Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3813,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1234 87),(R (R Z4851 u8 8) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2175,(R (R (R Z5464 u22 22) u86 86) u96 96),Z2175,Z2175⟩,⟨Z2868,Z6608,Z2868,Z2868⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4044 u8 8) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1441 90),(R (R Z4962 u22 22) u86 86),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2311 45),Z5679,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z6886,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4352 u22 22) u86 86),Z750,Z750⟩,⟨(R u43 Z1792 43),(R (R Z5213 u22 22) u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),(R (R Z5772 u96 96) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z7295 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7527,(R u65 Z130 65)⟩,⟨Z1032,(R Z4750 u8 8),Z1032,Z1032⟩,⟨Z2043,(R Z5367 u93 93),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z6253 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z4869 u8 8),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2218 43),(R (R Z5480 u22 22) u86 86),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),Z6725,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4112,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,(R Z5007 u93 93),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z5703 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3104,Z6972,Z3104,Z3104⟩⟩,⟨⟨(R Z828 u96 96),Z4492,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1850,Z5257,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z5809 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3415,(R Z7337 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7377 u16 16),(R u65 Z23 65)⟩,⟨(R Z958 u23 23),Z4600,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1888,Z5279,Z1888,Z1888⟩,⟨(R u113 Z2616 113),Z5960,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z185,Z3716,(R Z7684 u64 64),Z185⟩,⟨(R u87 Z1181 87),(R Z4795 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2079,Z5404,Z2079,Z2079⟩,⟨Z2801,Z6364,Z2801,Z2801⟩⟩,⟨⟨Z396,Z3882,Z396,Z396⟩,⟨Z1384,(R Z4898 u8 8),Z1384,Z1384⟩,⟨Z2242,(R (R (R Z5501 u22 22) u86 86) u126 126),Z2242,Z2242⟩,⟨(R u90 Z2988 90),Z6790,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z615,Z4242,Z615,Z615⟩,⟨Z1678,(R Z5034 u126 126),Z1678,Z1678⟩,⟨(R Z2456 u64 64),(R Z5729 u93 93),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3238,Z7130,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,Z7401,(R u1 Z41 1)⟩,⟨Z995,(R Z4688 u126 126),Z995,Z995⟩,⟨Z1964,(R Z5301 u126 126),Z1964,Z1964⟩,⟨Z2663,Z6070,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R Z7816 u64 64),(R u65 Z225 65)⟩,⟨(R u87 Z1197 87),(R (R Z4838 u8 8) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2096,(R (R (R Z5452 u22 22) u86 86) u126 126),Z2096,Z2096⟩,⟨Z2840,(R Z6492 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4005 u8 8) u93 93),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1418,Z4943,Z1418,Z1418⟩,⟨(R u107 Z2274 107),(R Z5662 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3041 107),Z6864,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z708 78),(R (R (R Z4328 u22 22) u86 86) u93 93),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1770,(R Z5197 u93 93),Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R Z5747 u93 93),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3313 u96 96) u126 126),Z7233,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7449,(R u1 Z89 1)⟩,⟨Z1018,(R (R (R Z4736 u8 8) u22 22) u86 86),Z1018,Z1018⟩,⟨Z1993,(R (R Z5323 u22 22) u86 86),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z6172 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3821,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1254,(R (R Z4855 u8 8) u93 93),Z1254,Z1254⟩,⟨Z2201,(R (R (R Z5468 u22 22) u86 86) u96 96),Z2201,Z2201⟩,⟨Z2873,Z6624,Z2873,Z2873⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4062 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1448,(R Z4991 u93 93),Z1448,Z1448⟩,⟨(R u109 Z2316 109),Z5687,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,Z6902,Z3083,Z3083⟩⟩,⟨⟨Z775,(R (R Z4356 u22 22) u86 86),Z775,Z775⟩,⟨Z1807,(R (R Z5217 u22 22) u86 86),Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R (R Z5777 u96 96) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z7302 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z155,Z3672,Z7573,Z155⟩,⟨Z1036,(R (R Z4774 u8 8) u96 96),Z1036,Z1036⟩,⟨Z2048,(R (R Z5371 u93 93) u126 126),Z2048,Z2048⟩,⟨Z2742,(R Z6271 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z340 87),Z3860,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z4874 u8 8) u126 126),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u43 Z2224 43),(R (R Z5484 u22 22) u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z6741,Z2942,Z2942⟩⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,⟨Z1582,(R Z5012 u96 96),Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R (R Z5711 u93 93) u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3115 45),Z6994,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4504,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R Z5262 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z5816 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,(R Z7343 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7384 u16 16),(R u65 Z27 65)⟩,⟨Z970,(R Z4616 u126 126),Z970,Z970⟩,⟨(R u109 Z1918 109),Z5284,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,Z5984,Z2636,Z2636⟩⟩,⟨⟨Z189,Z3722,Z7755,Z189⟩,⟨(R u87 Z1185 87),(R (R (R Z4801 u8 8) u22 22) u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2083,Z5412,Z2083,Z2083⟩,⟨Z2816,Z6420,Z2816,Z2816⟩⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,⟨Z1394,(R Z4902 u8 8),Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R (R Z5505 u22 22) u86 86),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3002 43),Z6801,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z631 45),Z4252,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5038,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5735 u93 93),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3244,Z7163,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7417,(R u1 Z45 1)⟩,⟨Z1000,(R Z4704 u126 126),Z1000,Z1000⟩,⟨Z1975,Z5309,Z1975,Z1975⟩,⟨Z2669,Z6088,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R Z7836 u64 64),(R u65 Z232 65)⟩,⟨Z1201,(R Z4843 u8 8),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5456 u22 22) u86 86) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6546,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),(R Z4020 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1422,(R (R Z4954 u22 22) u86 86),Z1422,Z1422⟩,⟨(R u107 Z2278 107),(R Z5667 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3047,Z6871,Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R (R Z4332 u22 22) u86 86) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1776,Z5202,Z1776,Z1776⟩,⟨(R u49 Z2500 49),(R Z5756 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,Z7253,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7476,(R u1 Z101 1)⟩,⟨Z1022,(R Z4742 u8 8),Z1022,Z1022⟩,⟨Z2006,(R Z5352 u93 93),Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z6209,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z3829,Z315,Z315⟩,⟨(R Z1279 u26 26),(R (R Z4859 u8 8) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2205,(R (R (R Z5472 u22 22) u86 86) u96 96),Z2205,Z2205⟩,⟨Z2881,Z6696,Z2881,Z2881⟩⟩,⟨⟨(R u43 Z525 43),Z4092,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1455 90),Z4997,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2323 109),Z5692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3095,(R Z6918 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4362 u22 22) u86 86) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1827 107),(R (R Z5221 u22 22) u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z5783 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R Z7308 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3680,Z7644,(R Z164 u8 8)⟩,⟨Z1041,(R Z4781 u8 8),Z1041,Z1041⟩,⟨Z2052,(R (R Z5380 u96 96) u126 126),Z2052,Z2052⟩,⟨Z2763,(R (R Z6289 u16 16) u64 64),Z2763,Z2763⟩⟩,⟨⟨Z348,Z3864,Z348,Z348⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z4881 u8 8) u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2228 107),(R (R Z5489 u22 22) u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,Z6758,Z2952,Z2952⟩⟩,⟨⟨Z573,(R (R Z4194 u22 22) u86 86),Z573,Z573⟩,⟨Z1591,(R (R Z5019 u96 96) u126 126),Z1591,Z1591⟩,⟨(R u109 Z2360 109),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7024,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4534 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,(R (R Z5266 u93 93) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z5847,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,(R Z7356 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R Z7361 u16 16) u64 64),(R u1 Z8 1)⟩,⟨(R Z907 u26 26),(R (R Z4546 u93 93) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1877,(R Z5272 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z5857,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z176,Z3696,Z7662,Z176⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z4788 u8 8) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2061,Z5385,Z2061,Z2061⟩,⟨(R (R Z2784 u86 86) u126 126),Z6312,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨Z1361,(R Z4886 u8 8),Z1361,Z1361⟩,⟨(R u107 Z2235 107),(R (R Z5494 u22 22) u86 86),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2970 u26 26),(R Z6775 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),Z4220,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5025,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5721 u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3183 u30 30),(R Z7064 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R (R Z7391 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z986,Z4636,Z986,Z986⟩,⟨Z1939,(R Z5290 u126 126),Z1939,Z1939⟩,⟨Z2647,Z6012,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3756,Z7763,Z194⟩,⟨(R u87 Z1190 87),(R (R (R Z4806 u8 8) u22 22) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2089,(R (R Z5445 u22 22) u86 86),Z2089,Z2089⟩,⟨(R u87 Z2823 87),Z6468,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z405,(R Z3975 u8 8),Z405,Z405⟩,⟨Z1407,Z4928,Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R Z5654 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3016 43),Z6824,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4296,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1746,Z5046,Z1746,Z1746⟩,⟨Z2481,(R Z5740 u93 93),Z2481,Z2481⟩,⟨Z3262,(R Z7182 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7427,(R u65 Z66 65)⟩,⟨Z1005,(R Z4716 u126 126),Z1005,Z1005⟩,⟨Z1985,(R (R (R Z5316 u22 22) u86 86) u93 93),Z1985,Z1985⟩,⟨Z2675,Z6116,Z2675,Z2675⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3797,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z4848 u8 8),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5461 u22 22) u86 86) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6566 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4038 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1433,(R (R Z4959 u22 22) u86 86),Z1433,Z1433⟩,⟨(R u45 Z2308 45),Z5676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,(R Z6877 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4344 u22 22) u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R (R Z5210 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z5767 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R Z7282 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,Z7507,(R u65 Z118 65)⟩,⟨Z1029,(R Z4747 u8 8),Z1029,Z1029⟩,⟨Z2020,(R (R Z5363 u93 93) u96 96),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z6246 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z330,Z3845,Z330,Z330⟩,⟨(R u90 Z1337 90),(R (R Z4865 u8 8) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),(R (R Z5477 u22 22) u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R Z6715 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z547 107),Z4105,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),(R Z5004 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2328 109),Z5697,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3101,Z6940,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z816 78),Z4478,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1843,Z5252,Z1843,Z1843⟩,⟨(R u49 Z2527 49),Z5792,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R (R Z7331 u16 16) u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7373 u16 16),(R u65 Z19 65)⟩,⟨(R Z932 u86 86),(R Z4570 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1885,(R Z5276 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z5863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z181,Z3712,Z7678,Z181⟩,⟨(R u87 Z1178 87),(R Z4792 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2076,Z5393,Z2076,Z2076⟩,⟨Z2790,Z6332,Z2790,Z2790⟩⟩,⟨⟨Z392,Z3879,Z392,Z392⟩,⟨Z1367,(R Z4894 u8 8),Z1367,Z1367⟩,⟨(R u107 Z2239 107),(R (R Z5498 u22 22) u86 86),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2982 90),Z6781,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z612,Z4234,Z612,Z612⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5031,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5726 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),Z7078,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R (R Z7396 u16 16) u64 64),(R u1 Z38 1)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1956,Z5298,Z1956,Z1956⟩,⟨Z2652,Z6044,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z207 1),Z3761,(R Z7768 u64 64),(R u1 Z207 1)⟩,⟨(R u87 Z1194 87),(R (R (R Z4810 u8 8) u22 22) u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2093,(R (R Z5449 u22 22) u86 86),Z2093,Z2093⟩,⟨(R u87 Z2831 87),Z6476,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z459,(R (R (R Z3990 u8 8) u22 22) u86 86),Z459,Z459⟩,⟨Z1411,(R Z4935 u126 126),Z1411,Z1411⟩,⟨(R u107 Z2271 107),(R Z5658 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3033 107),(R Z6847 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R (R Z4325 u22 22) u86 86) u93 93),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1755,Z5053,Z1755,Z1755⟩,⟨Z2485,(R Z5744 u93 93),Z2485,Z2485⟩,⟨Z3298,Z7195,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7438,(R u65 Z71 65)⟩,⟨Z1009,(R Z4732 u126 126),Z1009,Z1009⟩,⟨Z1990,(R (R Z5320 u22 22) u86 86),Z1990,Z1990⟩,⟨Z2679,Z6152,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z275 78),Z3816,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1237 87),(R (R Z4852 u8 8) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2176,(R (R (R Z5465 u22 22) u86 86) u96 96),Z2176,Z2176⟩,⟨Z2870,Z6612,Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4048 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1442 90),(R (R Z4963 u22 22) u86 86),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),Z5681,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),Z6889,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4353 u22 22) u86 86),Z772,Z772⟩,⟨(R u43 Z1793 43),(R (R Z5214 u22 22) u86 86),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2513 113),(R Z5774 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7297 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7530 u64 64),Z141⟩,⟨Z1033,(R Z4768 u8 8),Z1033,Z1033⟩,⟨Z2044,(R Z5368 u93 93),Z2044,Z2044⟩,⟨Z2734,(R Z6255 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z334 87),Z3855,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1341 90),(R Z4871 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),(R (R Z5481 u22 22) u86 86),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),Z6726,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4114 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,(R Z5008 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R Z5705 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z6975,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R (R Z5258 u93 93) u96 96),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z5811,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,(R Z7338 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7379 u16 16),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),Z4604,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,Z5281,Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z5968 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,Z3718,(R Z7726 u64 64),Z186⟩,⟨(R u87 Z1182 87),(R Z4796 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2080,(R Z5406 u126 126),Z2080,Z2080⟩,⟨Z2804,Z6372,Z2804,Z2804⟩⟩,⟨⟨Z397,Z3883,Z397,Z397⟩,⟨Z1385,(R (R Z4899 u8 8) u126 126),Z1385,Z1385⟩,⟨(R u43 Z2243 43),(R (R Z5502 u22 22) u86 86),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2992 90),(R Z6792 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z616,Z4244,Z616,Z616⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5035,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z5730 u93 93) u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3239,Z7133,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,Z7405,(R u1 Z42 1)⟩,⟨Z996,Z4692,Z996,Z996⟩,⟨Z1965,Z5302,Z1965,Z1965⟩,⟨Z2665,Z6072,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7826 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1198 87),(R (R Z4839 u8 8) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2098,(R (R Z5453 u22 22) u86 86),Z2098,Z2098⟩,⟨Z2841,Z6504,Z2841,Z2841⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4006 u8 8) u93 93),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1419,Z4944,Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R Z5663 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3042 107),Z6867,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R (R Z4329 u22 22) u86 86) u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1772,(R Z5198 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R Z5749 u93 93),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7234,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7452 u64 64),(R u1 Z91 1)⟩,⟨Z1019,(R Z4739 u8 8),Z1019,Z1019⟩,⟨Z1994,(R (R Z5324 u22 22) u86 86),Z1994,Z1994⟩,⟨(R u49 Z2687 49),Z6188,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3823,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1275 u26 26),(R (R Z4856 u8 8) u93 93),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2202,(R (R (R Z5469 u22 22) u86 86) u96 96),Z2202,Z2202⟩,⟨Z2875,(R Z6628 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z512,(R (R Z4064 u22 22) u86 86),Z512,Z512⟩,⟨Z1449,(R Z4992 u96 96),Z1449,Z1449⟩,⟨(R u109 Z2317 109),Z5688,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,Z6905,Z3089,Z3089⟩⟩,⟨⟨Z776,(R (R Z4358 u22 22) u86 86),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z5218 u22 22) u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R Z5778 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R Z7303 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z156,Z3674,Z7624,Z156⟩,⟨Z1037,(R Z4775 u8 8),Z1037,Z1037⟩,⟨Z2049,(R Z5372 u93 93),Z2049,Z2049⟩,⟨Z2748,(R Z6276 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z342 87),Z3861,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1348 90),(R Z4875 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2225 43),(R (R Z5485 u22 22) u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨Z1584,(R Z5015 u96 96),Z1584,Z1584⟩,⟨(R u109 Z2356 109),(R (R Z5712 u93 93) u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),Z6995,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,(R Z5263 u93 93),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z5825,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,(R (R Z7352 u16 16) u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R Z7386 u16 16),(R u65 Z28 65)⟩,⟨Z971,Z4620,Z971,Z971⟩,⟨(R u109 Z1924 109),Z5285,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,Z5992,Z2639,Z2639⟩⟩,⟨⟨Z190,Z3724,Z7757,Z190⟩,⟨(R u87 Z1186 87),(R (R (R (R Z4802 u8 8) u22 22) u86 86) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,(R Z5413 u126 126),Z2084,Z2084⟩,⟨Z2818,(R Z6448 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z401,Z3906,Z401,Z401⟩,⟨Z1395,(R (R Z4903 u8 8) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2247 43),(R (R (R Z5506 u22 22) u86 86) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z6803,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4277,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5040 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2475,(R (R Z5736 u93 93) u126 126),Z2475,Z2475⟩,⟨Z3246,Z7164,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,Z7420,(R u65 Z62 65)⟩,⟨Z1001,Z4706,Z1001,Z1001⟩,⟨Z1976,(R Z5310 u126 126),Z1976,Z1976⟩,⟨Z2671,Z6092,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R Z7842 u64 64),(R u65 Z237 65)⟩,⟨Z1219,(R Z4844 u8 8),Z1219,Z1219⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5457 u22 22) u86 86) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,Z6548,Z2853,Z2853⟩⟩,⟨⟨(R u90 Z488 90),(R Z4029 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1423,(R (R (R Z4955 u22 22) u86 86) u93 93),Z1423,Z1423⟩,⟨(R u45 Z2298 45),(R Z5668 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,Z6872,Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (R Z4334 u22 22) u86 86),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1778,Z5204,Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R (R Z5759 u96 96) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z7480,(R u1 Z104 1)⟩,⟨Z1025,(R Z4743 u8 8),Z1025,Z1025⟩,⟨Z2012,(R Z5353 u96 96),Z2012,Z2012⟩,⟨(R u113 Z2712 113),(R Z6232 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z3830,Z318,Z318⟩,⟨(R u90 Z1283 90),(R (R Z4860 u8 8) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2206,(R (R Z5473 u22 22) u86 86),Z2206,Z2206⟩,⟨Z2883,(R Z6697 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u43 Z530 43),Z4100,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1459,(R Z5000 u126 126),Z1459,Z1459⟩,⟨(R u109 Z2324 109),Z5693,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3096,(R Z6925 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z808,(R (R (R Z4364 u22 22) u86 86) u126 126),Z808,Z808⟩,⟨(R u107 Z1828 107),(R Z5247 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R Z5784 u96 96) u126 126),Z2522,Z2522⟩,⟨Z3373,(R Z7310 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z172,Z3682,Z7646,Z172⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4782 u8 8) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2054,(R Z5381 u96 96),Z2054,Z2054⟩,⟨Z2772,(R (R Z6292 u16 16) u64 64),Z2772,Z2772⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z4882 u8 8),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2229 107),(R (R Z5490 u22 22) u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2957,(R Z6769 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z579,(R (R Z4195 u22 22) u86 86),Z579,Z579⟩,⟨(R u87 Z1615 87),(R Z5020 u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5716 u93 93) u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3179 u64 64),Z7028,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,(R Z4536 u93 93),Z883,Z883⟩,⟨Z1867,(R Z5267 u93 93),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z5848 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,(R Z7357 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z7370 u16 16),(R u1 Z9 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z4548 u93 93) u126 126),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1879,(R Z5273 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z5859,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z3707,Z7663,Z178⟩,⟨(R u87 Z1175 87),(R (R Z4789 u8 8) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2063,Z5386,Z2063,Z2063⟩,⟨(R (R Z2785 u86 86) u126 126),Z6320,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z388,Z3876,Z388,Z388⟩,⟨Z1362,(R (R Z4887 u8 8) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2236 107),(R (R Z5495 u22 22) u86 86),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2971 u26 26),(R Z6776 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),Z4224,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(R Z5027 u126 126),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5722 u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7068,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3545,(R Z7392 u16 16),Z35⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z1943,Z5291,Z1943,Z1943⟩,⟨Z2648,(R Z6028 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7764,(R u1 Z195 1)⟩,⟨(R u87 Z1191 87),(R (R (R Z4807 u8 8) u22 22) u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2090,(R (R Z5446 u22 22) u86 86),Z2090,Z2090⟩,⟨Z2827,Z6469,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z4931,Z1408,Z1408⟩,⟨(R u43 Z2252 43),(R Z5655 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3018 43),(R Z6828 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4300,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1748,(R Z5049 u126 126),Z1748,Z1748⟩,⟨Z2482,(R (R Z5741 u93 93) u126 126),Z2482,Z2482⟩,⟨Z3263,(R Z7183 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7429,(R u65 Z67 65)⟩,⟨Z1006,Z4720,Z1006,Z1006⟩,⟨Z1986,(R (R (R Z5317 u22 22) u86 86) u96 96),Z1986,Z1986⟩,⟨Z2676,Z6124,Z2676,Z2676⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3800,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4849 u8 8) u93 93) u96 96),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R (R Z5462 u22 22) u86 86) u93 93) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z6568 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4040 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1435 u26 26),(R (R Z4960 u22 22) u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2309 45),Z5677,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),(R Z6880 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4348 u22 22) u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R (R (R Z5211 u22 22) u86 86) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z5768 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z7286 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,Z7508,(R u65 Z126 65)⟩,⟨Z1030,(R Z4748 u8 8),Z1030,Z1030⟩,⟨Z2021,(R Z5364 u93 93),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z6248 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,Z3847,Z331,Z331⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R (R Z4866 u8 8) u96 96) u126 126),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2216 43),(R (R Z5478 u22 22) u86 86),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2891,Z6719,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),Z4107,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,(R Z5005 u93 93),Z1572,Z1572⟩,⟨Z2329,Z5699,Z2329,Z2329⟩,⟨Z3102,Z6943,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z818 78),Z4480,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1847,Z5254,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z5801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3412,(R Z7332 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7374 u16 16),(R u65 Z20 65)⟩,⟨Z936,(R Z4572 u96 96),Z936,Z936⟩,⟨Z1886,Z5277,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z5869 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z3713,Z7682,Z182⟩,⟨(R u87 Z1179 87),(R Z4793 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2077,(R Z5395 u126 126),Z2077,Z2077⟩,⟨Z2793,(R Z6348 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z394,Z3880,Z394,Z394⟩,⟨Z1371,(R (R Z4896 u8 8) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R (R Z5499 u22 22) u86 86),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,Z6787,Z2986,Z2986⟩⟩,⟨⟨Z613,Z4236,Z613,Z613⟩,⟨(R (R Z1650 u16 16) u64 64),Z5032,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5727 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),Z7079,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R (R Z7397 u16 16) u64 64),(R u1 Z39 1)⟩,⟨Z993,Z4680,Z993,Z993⟩,⟨Z1959,Z5299,Z1959,Z1959⟩,⟨Z2659,Z6056,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7803,(R u1 Z213 1)⟩,⟨(R u87 Z1195 87),(R (R (R (R Z4811 u8 8) u22 22) u86 86) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2094,(R (R Z5450 u22 22) u86 86),Z2094,Z2094⟩,⟨(R u87 Z2833 87),Z6484,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z463,(R (R (R Z3992 u8 8) u22 22) u86 86),Z463,Z463⟩,⟨Z1412,Z4936,Z1412,Z1412⟩,⟨(R u107 Z2272 107),(R Z5659 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3035 107),Z6857,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R (R Z4326 u22 22) u86 86) u93 93),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1756,(R Z5056 u126 126),Z1756,Z1756⟩,⟨Z2486,(R (R Z5745 u93 93) u126 126),Z2486,Z2486⟩,⟨Z3307,Z7196,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7447,Z87⟩,⟨Z1016,(R Z4734 u8 8),Z1016,Z1016⟩,⟨Z1991,(R (R Z5321 u22 22) u86 86),Z1991,Z1991⟩,⟨Z2680,(R Z6168 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z282 78),Z3817,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1246,(R (R Z4853 u8 8) u93 93),Z1246,Z1246⟩,⟨Z2177,(R (R (R Z5466 u22 22) u86 86) u96 96),Z2177,Z2177⟩,⟨Z2871,Z6616,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z4056,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1443 90),(R (R (R Z4964 u22 22) u86 86) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2313 109),Z5684,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3078 u64 64),Z6896,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4354 u22 22) u86 86),Z773,Z773⟩,⟨(R u43 Z1801 43),(R (R Z5215 u22 22) u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),(R Z5775 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z7300 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z149,Z3660,Z7552,Z149⟩,⟨Z1034,(R (R (R Z4769 u8 8) u22 22) u86 86),Z1034,Z1034⟩,⟨Z2046,(R Z5369 u93 93),Z2046,Z2046⟩,⟨Z2736,(R Z6256 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z335,Z3858,Z335,Z335⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z4872 u8 8),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2222 43),(R (R Z5482 u22 22) u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z6730 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4116 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R (R Z5010 u93 93) u126 126),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z5707 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),Z6978,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4498,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z5260 u93 93),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z5812 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3418,(R Z7339 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R Z7382 u16 16) u64 64),(R u65 Z25 65)⟩,⟨(R Z962 u23 23),Z4608,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1890,Z5282,Z1890,Z1890⟩,⟨Z2626,Z5972,Z2626,Z2626⟩⟩,⟨⟨Z187,Z3719,Z7748,Z187⟩,⟨(R u87 Z1183 87),(R (R Z4797 u8 8) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2081,(R Z5410 u126 126),Z2081,Z2081⟩,⟨(R Z2810 u23 23),(R Z6400 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z398,Z3884,Z398,Z398⟩,⟨Z1388,(R Z4900 u8 8),Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R (R Z5503 u22 22) u86 86),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2993 u126 126),Z6794,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z617,(R Z4246 u126 126),Z617,Z617⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5036,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5731 u93 93),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3241,(R Z7136 u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7406,(R u1 Z43 1)⟩,⟨Z998,Z4696,Z998,Z998⟩,⟨Z1967,Z5307,Z1967,Z1967⟩,⟨Z2666,Z6080,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7829 u64 64),(R u65 Z227 65)⟩,⟨(R u87 Z1199 87),(R Z4840 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2099,(R (R (R (R Z5454 u22 22) u86 86) u93 93) u96 96),Z2099,Z2099⟩,⟨Z2843,Z6540,Z2843,Z2843⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4007 u8 8) u93 93),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1420,Z4946,Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R Z5665 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),Z6869,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R (R Z4330 u22 22) u86 86) u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1774,Z5199,Z1774,Z1774⟩,⟨(R u49 Z2495 49),(R (R Z5752 u93 93) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u96 96),(R Z7237 u64 64),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7462,(R u1 Z92 1)⟩,⟨Z1020,(R (R Z4740 u8 8) u93 93),Z1020,Z1020⟩,⟨Z1995,(R (R (R Z5325 u22 22) u86 86) u126 126),Z1995,Z1995⟩,⟨(R u49 Z2688 49),Z6196,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3826,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1276 u26 26),(R (R (R Z4857 u8 8) u93 93) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2203,(R (R (R Z5470 u22 22) u86 86) u96 96),Z2203,Z2203⟩,⟨Z2877,Z6648,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z519 43),Z4076,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1453 90),Z4994,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2319 109),Z5690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3091,Z6910,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4359 u22 22) u86 86),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1818 107),(R (R Z5219 u22 22) u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z5781 u96 96) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7304 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z7638,Z161⟩,⟨Z1039,(R Z4776 u8 8),Z1039,Z1039⟩,⟨Z2050,(R Z5377 u96 96),Z2050,Z2050⟩,⟨Z2751,(R Z6284 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z343 87),Z3862,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1349 90),(R Z4879 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2226 107),(R (R (R Z5486 u22 22) u86 86) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,(R Z6747 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z567,Z4192,Z567,Z567⟩,⟨Z1585,(R Z5016 u96 96),Z1585,Z1585⟩,⟨(R u109 Z2357 109),(R (R Z5713 u93 93) u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),(R Z7000 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R Z5264 u93 93),Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z5826 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3436,(R Z7354 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,(R (R Z7387 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z979 87),Z4626,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1925 109),Z5286,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2642,Z6000,Z2642,Z2642⟩⟩,⟨⟨Z191,Z3733,(R Z7758 u64 64),Z191⟩,⟨(R u87 Z1187 87),(R (R (R (R Z4803 u8 8) u22 22) u86 86) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2085,(R Z5417 u126 126),Z2085,Z2085⟩,⟨Z2819,Z6456,Z2819,Z2819⟩⟩,⟨⟨Z402,Z3926,Z402,Z402⟩,⟨Z1397,(R (R Z4922 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R (R Z5507 u22 22) u86 86),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),Z6812,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4279,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z5042,Z1731,Z1731⟩,⟨Z2478,(R Z5737 u93 93),Z2478,Z2478⟩,⟨Z3258,(R Z7176 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,Z7423,(R u65 Z63 65)⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨Z1979,Z5311,Z1979,Z1979⟩,⟨Z2672,(R Z6100 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7843,(R u65 Z239 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z4845 u8 8),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5458 u22 22) u86 86) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2856,Z6552,Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4031 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1430,(R (R (R Z4956 u22 22) u86 86) u96 96),Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R (R Z5670 u96 96) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,(R Z6873 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4336 u22 22) u86 86),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1779,Z5205,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z5762 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z7482 u64 64),(R u65 Z115 65)⟩,⟨Z1026,(R Z4744 u8 8),Z1026,Z1026⟩,⟨Z2015,Z5357,Z2015,Z2015⟩,⟨(R u113 Z2713 113),(R Z6236 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3831,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1284 90),(R (R Z4862 u8 8) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2210 43),(R (R Z5474 u22 22) u86 86),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2884,(R Z6700 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u43 Z531 43),Z4101,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1464 u96 96),Z5001,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2325 109),Z5694,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3097,(R Z6928 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z810,(R (R Z4366 u22 22) u86 86),Z810,Z810⟩,⟨Z1837,(R Z5248 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z5785 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7316 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z173,Z3683,Z7647,Z173⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4783 u8 8),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2055,Z5382,Z2055,Z2055⟩,⟨(R Z2781 u126 126),Z6296,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨(R u90 Z1353 90),(R Z4883 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R (R Z5491 u22 22) u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,(R Z6772 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4196 u22 22) u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1616 87),Z5021,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5717 u93 93),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7052 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4537 u93 93),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1870,(R Z5268 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R Z5850 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R Z7358 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31601 ok31601)
