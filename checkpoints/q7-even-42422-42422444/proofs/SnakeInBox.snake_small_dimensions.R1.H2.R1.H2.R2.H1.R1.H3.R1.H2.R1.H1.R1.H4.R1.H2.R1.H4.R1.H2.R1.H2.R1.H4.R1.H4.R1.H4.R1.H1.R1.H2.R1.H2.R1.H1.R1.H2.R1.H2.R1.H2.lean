import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s36774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 6375596059) (lf 92369446043676) (lf 6375596059) (lf 6375596059)) (node (lf 12550758555) (lf 131956025983066) (lf 12550758555) (lf 12550758555)) (node (lf 17114587343) (lf 7231979445490303877146) (lf 17114587343) (lf 17114587343))) (node (node (lf 6198790635083801870468) (lf 3391851) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 92367030386728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 9371900864724097204300) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9076870067985174806694)) (node (node (lf 14026940557) (lf 94567328710700) (lf 14026940557) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 100067638165556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968211596) (lf 936825696159399948) (lf 114362968211596) (lf 114362968211596)) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 6862963498122637312024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187619) (lf 1008906380142968886) (lf 3557187619) (lf 3557187619)) (node (lf 14295908548) (lf 6493920523659648335884) (lf 14295908548) (lf 14295908548)) (lf 14093884496544902398014))) (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705567) (lf 15436021862) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 7231916400593078714404) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218610196643) (lf 7822239236948668891180) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 109412288176133265261609034)) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (lf 132507124760752)) (node (node (lf 88520954929301) (lf 8412535036313332006936) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170917) (lf 1008908577555415098) (lf 12148170917) (lf 12148170917)) (node (lf 135254830006422) (lf 7010483400919983849484) (lf 135254830006422) (lf 135254830006422)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1008892086491807772) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 1053958868151468104) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604257418382426148) (lf 7674701312056231444522) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 1080980466855444564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584194661)) (node (node (lf 117110136283283) (lf 15704612970) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 1008905280631341108) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 7231862342004387381256) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023603)) (node (node (lf 85232590957989897410068490) (lf 139648178307096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8855491099955487916090) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 7010456383720266088468) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162391))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 1053968763756265544) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7674737355146901635140) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 1008889885857349639) (lf 1695903) (lf 1695903)) (node (lf 11879653541) (lf 954857687056285740) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 8855491123045232099428) (lf 44535388921869) (lf 44535388921869)) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 112159515148364) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 126456051843126) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 7674638242969750470664) (lf 6107586579) (lf 6107586579)) (lf 17114783975)) (node (node (lf 1279038238836817932) (lf 954846691940007960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120623129) (lf 123158993305676) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451407) (lf 8191075027137100775446) (lf 69825364451407) (lf 69825364451407)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3506485) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 774704905868115996) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338129) (lf 6493992592248802672672) (lf 6510338129) (lf 6510338129))) (node (node (lf 756688309946753158) (lf 3260783) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8412490009117514285188) (lf 1026913082071089192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 8634103159368411021388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175112361)) (node (node (lf 11879587985) (lf 12080734260) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 102266661453876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 855777395541000234) (lf 6376005711) (lf 6376005711)) (lf 9372026984762365821102)) (node (node (lf 2214797335) (lf 8043555118842196099096) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 1053942376416755766) (lf 12550840499) (lf 12550840499)) (node (lf 14295793812) (lf 7453151215494289850380) (lf 14295793812) (lf 14295793812)) (lf 140203773386943))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 88521357631641) (lf 128653330300956) (lf 88521357631641) (lf 88521357631641)) (node (lf 11732696719070564040734) (lf 139653681234026) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 6494019617145101828134) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005338443943) (lf 102266124582956) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 9371954912317672259668) (lf 5436416071) (lf 5436416071)) (lf 131407411962027)) (node (node (lf 14161240211) (lf 1138760) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 1026919677798449204) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 6272559592575707807752) (lf 16040714439) (lf 16040714439)) (lf 1007735)) (node (node (lf 720660063086346376) (lf 8264979098121896673304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517749035156) (lf 9371864826031473524794) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510256153) (lf 7453250294686092181516) (lf 6510256153) (lf 6510256153)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 1144000075715772444) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1035947767908483144) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7305766433879904206896) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187979) (lf 9060286475) (lf 1187979) (lf 1187979)) (node (lf 2751782921) (lf 1053936877918814252) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 1026940569861783642) (lf 120410282221763) (lf 120410282221763)) (lf 7315693613)) (node (node (lf 99516071190661) (lf 983051) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 8634112153373526245428) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 6494001586253917896712) (lf 132506252353741) (lf 132506252353741)) (lf 135255098540210)) (node (node (lf 120409073868947) (lf 1053925882802536472) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 1144016568390189114) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 7010483405318030360596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1080992560946430024) (lf 55530505183301) (lf 55530505183301)) (lf 16040911047)) (node (node (lf 1140957193) (lf 1143997877564981272) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 1008900882584829996) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1144039658134372452) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735787)) (node (node (lf 10256632912558071889926) (lf 125353654681700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 7674701293364533772296) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 10537361557) (lf 8412724187497681911832) (lf 10537361557) (lf 10537361557)) (node (lf 8120508441) (lf 13691191372) (lf 8120508441) (lf 8120508441)) (node (lf 12913288357382577569822) (lf 6272640665065582018582) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 1482925) (lf 139653010145376) (lf 1482925) (lf 1482925)) (node (lf 123710025113761) (lf 8781505950983259668512) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 56628003282983) (lf 98967589650476) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027628456416746422278) (lf 1035940072535146572) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16108011688)) (node (node (lf 1204243) (lf 12214255627) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 936853183950094398) (lf 7449731147) (lf 7449731147)) (lf 62129856716849)) (node (node (lf 204823) (lf 98966247473176) (lf 204823) (lf 204823)) (node (lf 12282388643) (lf 112162668904506) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 6051207673089068548108) (lf 16577716423) (lf 16577716423)) (lf 140203706269886))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 1008892084880998428) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551866551) (lf 981896874993221704) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007331) (lf 7231979452087373643814) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9371972926716181774420) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139946)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 8412634130898297126964) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 5903651732698609958920) (lf 62128917192783) (lf 62128917192783)) (lf 1007699)) (node (node (lf 87971199107208) (lf 116558433779736) (lf 87971199107208) (lf 87971199107208)) (node (lf 4228309015) (lf 954865383637680186) (lf 4228309015) (lf 4228309015)) (node (lf 8120967241) (lf 7305766414088694906892) (lf 8120967241) (lf 8120967241)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 8633850937998068514856) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1053965465221333064) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 7305793463174249873470) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695889) (lf 819738704393715736) (lf 1695889) (lf 1695889)) (node (lf 3288670217) (lf 7822338316140471222316) (lf 3288670217) (lf 3288670217)) (node (lf 129207314768067) (lf 1144034160576233562) (lf 129207314768067) (lf 129207314768067)) (lf 69826572574827)) (node (node (lf 117110136348821) (lf 112155286896647) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 1144013269855305780) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 7453232278088559411208) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 958517)) (node (node (lf 8043618171440365453450) (lf 8265060162915189489688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107986125593821334) (lf 15033172040) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489244874) (lf 7010555462912068419604) (lf 122060489244874) (lf 122060489244874)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3424613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681079912863791333380) (lf 1144046255204073544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267569981440010) (lf 9371972904725949218860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1080992561483350122) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735759)) (node (node (lf 10268893331) (lf 6346382606463792283672) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026328744) (lf 100063611781174) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569923) (lf 7674737322161552801800) (lf 14698569923) (lf 14698569923)) (lf 1007723)) (node (node (lf 720662262378037388) (lf 1008889887468552216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 125358553464916) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 7674701301061115166742) (lf 17114603743) (lf 17114603743)) (lf 3195179)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 15301804132) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 7453232293481722200100) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 88859811084653856798556166) (lf 810742498980167724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 1144026463994839116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61030211084331)) (node (node (lf 10134659219) (lf 12483387450) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 5903588682303826657288) (lf 14027448523) (lf 14027448523)) (lf 16175194321)) (node (node (lf 2214797321) (lf 100065759117336) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (node (lf 135254830104774) (lf 7010456379322219577356) (lf 135254830104774) (lf 135254830104774)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505688) (lf 8412670146501176623132) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140200551833759) (lf 112158239719496) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7674728331454972461094) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 126455380754476) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 58829979623499) (lf 9371981933915436531796) (lf 58829979623499) (lf 58829979623499)) (lf 7584194667)) (node (node (lf 86321931657363) (lf 15301959780) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 8191075019440519381000) (lf 62128917192777) (lf 62128917192777)) (lf 679987)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (node (lf 65425170161703) (lf 1008908579166224442) (lf 65425170161703) (lf 65425170161703)) (node (lf 1549304248956157976) (lf 7453376395475658784780) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 100066832859176) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1035953265466703944) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 7674737351848366751806) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302663) (lf 10200743947) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 918828890037256236) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 9371999954911015813216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826572574767)) (node (node (lf 7822230220957885309074) (lf 123154631229512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215841098488869093392) (lf 116560447045686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898653840) (lf 7010555456314998652936) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8121147447)) (node (node (lf 18143888236557) (lf 8412670144302153367576) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421721) (lf 16107044936) (lf 3691421721) (lf 3691421721)) (node (lf 999919527894007962) (lf 7674755343157132083220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321))) (node (node (node (lf 79791760605869320014209030) (lf 3408231) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (lf 135805726941383)) (node (node (lf 5436219409) (lf 92368305848360) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 1053936878858616876) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260804) (lf 666609718516678668) (lf 114362968260804) (lf 114362968260804)) (lf 131407411994799)) (node (node (lf 100615985488019) (lf 702645112806801432) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961228892078224) (lf 8412670160794827784246) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 5903624713299868942348) (lf 46734814781461) (lf 46734814781461)) (lf 2089087)) (node (node (lf 4228128799) (lf 1053925883742339096) (lf 4228128799) (lf 4228128799)) (node (lf 11585104749883086422042) (lf 14228062292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 7231844337501482516506) (lf 14967070927) (lf 14967070927)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 756690507358601244) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 14630715482) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 7453340374375221149722) (lf 17114587295) (lf 17114587295))) (node (node (lf 684626317392527492) (lf 3441003) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565637) (lf 918826691014000680) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 8634085144969901506636) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175128805)) (node (node (lf 10805715081) (lf 94567329103916) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 819754093060210740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 855771897982861344) (lf 1695823) (lf 1695823)) (lf 9372026984762366017742)) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 1026920778652483638) (lf 3557187603) (lf 3557187603)) (node (lf 14295908500) (lf 7010429357724455305228) (lf 14295908500) (lf 14295908500)) (lf 140204310388959))) (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 10625473221738958618640) (lf 123155772080156) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732412989545260630046) (lf 139653412798566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 7231979450987862016036) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100616656707747) (lf 8412535047308448284716) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453701) (lf 8486511196778003169364) (lf 44535120453701) (lf 44535120453701)) (lf 109412288176133265261609002)) (node (node (lf 12013723795) (lf 102263910498362) (lf 12013723795) (lf 12013723795)) (node (lf 792728653582860428) (lf 918833285130944564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 5534689829625983565832) (lf 14966972619) (lf 14966972619)) (lf 974965)) (node (node (lf 84122774184073) (lf 819738703118647320) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170901) (lf 102262635036730) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568218308758) (lf 7231844329804901122060) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3440973) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 1026906485001322524) (lf 2617548835) (lf 2617548835)) (node (lf 1144019320927797406) (lf 1080980466318344264) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13134604253569890156580) (lf 8781505956480817807402) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 918828887084433452) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 9372026969911710318676) (lf 113813212455107) (lf 113813212455107)) (lf 7584194637)) (node (node (lf 86321931657349) (lf 16107266160) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 8634103146174271488052) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7453223270889304653832) (lf 123709085573325) (lf 123709085573325)) (lf 1859795)) (node (node (lf 102814874558611) (lf 954846689523990552) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 1053944575440011322) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 7231817312605183361044) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211543))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 8633913988392851816488) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1080990361923141704) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 8781587036667273412678) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 1008889885857349643) (lf 1695919) (lf 1695919)) (node (lf 11342749833) (lf 981879284820557868) (lf 11342749833) (lf 11342749833)) (node (lf 42336231399437) (lf 1053967665184194660) (lf 42336231399437) (lf 42336231399437)) (lf 110621361578709332299202606)) (node (node (lf 30238650343447) (lf 116557561659476) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 128655075131446) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745107) (lf 8781442887394336833544) (lf 1745107) (lf 1745107)) (lf 2089207)) (node (node (lf 1279039888305586188) (lf 9371900836136794882072) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 3557105689) (lf 125358016593996) (lf 3557105689) (lf 3557105689)) (node (lf 69825364451359) (lf 6272631657866327261206) (lf 69825364451359) (lf 69825364451359)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3522869) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 98966515908636) (lf 10805829783) (lf 10805829783)) (node (lf 1532085) (lf 128657893703776) (lf 1532085) (lf 1532085)) (node (lf 6510338081) (lf 7231979448788838760480) (lf 6510338081) (lf 6510338081))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 8412526037914533249156) (lf 1035920281325846568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839556) (lf 8855464088253328293964) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16108011748)) (node (node (lf 14027071633) (lf 98965375615028) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 837768494790950964) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1071950177655177258) (lf 7449747535) (lf 7449747535)) (lf 9372026984762097385646)) (node (node (lf 2214797335) (lf 8264916047727113371672) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 1080963974181027894) (lf 12148170915) (lf 12148170915)) (node (lf 14967005383) (lf 7674512144379207122956) (lf 14967005383) (lf 14967005383)) (lf 140204243271902))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251522628260181950494) (lf 16107110512) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 7010555472807673069606) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875314855) (lf 837764096744439852) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 8634103163766457532500) (lf 44535120453641) (lf 44535120453641)) (lf 131407411765419)) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1053941275965325364) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 5903633718300100444168) (lf 16040845519) (lf 16040845519)) (lf 974947)) (node (node (lf 720660063086346376) (lf 837753101628162072) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 8265096210403906191418) (lf 1499191) (lf 1499191)) (node (lf 8120868937) (lf 7010555458514021908492) (lf 8120868937) (lf 8120868937)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 94569274638376) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1053962166686400584) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 8781505959779352690736) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187975) (lf 702645114081869848) (lf 1187975) (lf 1187975)) (node (lf 3288670245) (lf 1080958476085690412) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 1035947769116541018) (lf 129206375243971) (lf 129206375243971)) (lf 7315497005)) (node (node (lf 117108257235077) (lf 1138808) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 1035926878395613236) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 7010510420318724866056) (lf 123709085556881) (lf 123709085556881)) (lf 991349)) (node (node (lf 6862900449933387776138) (lf 83570937364504) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855784546461073558) (lf 13690830920) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066955) (lf 7231844334202947633172) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 119858042454056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 128650914381896) (lf 55531042054213) (lf 55531042054213)) (lf 16040911015)) (node (node (lf 2214731789) (lf 10470121500) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 8634103141776224976940) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531386436) (lf 1053968764695822438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507192090831)) (node (node (lf 10256632915856673923078) (lf 128652189565034) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030833297) (lf 954863182198407222) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794259) (lf 8781505937789120135176) (lf 1794259) (lf 1794259)) (lf 2023607)) (node (node (lf 88521223348365) (lf 8486511163792654336024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405189058061565976) (lf 139651667968076) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 15101321435) (lf 7010510428015306260502) (lf 15101321435) (lf 15101321435)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3309881) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 810733702887145500) (lf 12819095707) (lf 12819095707)) (node (lf 1482909) (lf 126459138850916) (lf 1482909) (lf 1482909)) (node (lf 15101313232) (lf 6272640672762163413028) (lf 15101313232) (lf 15101313232))) (node (node (lf 614411) (lf 3408241) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 7527082324569524437036) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 8855491109851092566092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16107995304)) (node (node (lf 1543675923) (lf 12214951990) (lf 1543675923) (lf 1543675923)) (node (lf 59926403964965) (lf 119858847760436) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 1071961172771455038) (lf 6375989319) (lf 6375989319)) (lf 1657386792662171728)) (node (node (lf 2214797333) (lf 810731500642664472) (lf 2214797333) (lf 2214797333)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 6272568601973985820684) (lf 14966907031) (lf 14966907031)) (lf 1148553160883421374))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 85769960620060) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866543) (lf 1026932871938015304) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772442819) (lf 7305766428382346068006) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6715398561535624495238) (lf 116559775957036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 8634112170965712289876) (lf 4899512329) (lf 4899512329)) (lf 130857655943338)) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 8633995059783214399540) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 7010456377123196321800) (lf 53331750395977) (lf 53331750395977)) (lf 1007667)) (node (node (lf 87971199090824) (lf 119856968712216) (lf 87971199090824) (lf 87971199090824)) (node (lf 3691307031) (lf 8634058113476532584506) (lf 3691307031) (lf 3691307031)) (node (lf 6510157849) (lf 7453340366678639755276) (lf 6510157849) (lf 6510157849)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 774711502937882664) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1080987063388209224) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7453367415764194721854) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 837753102903230488) (lf 1302667) (lf 1302667)) (node (lf 97318121824421) (lf 8412634126500250615852) (lf 97318121824421) (lf 97318121824421)) (node (lf 8043708269824413548682) (lf 1026943868396666976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574823)) (node (node (lf 117110136283269) (lf 112159514787912) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695688749) (lf 102266795671606) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322190992) (lf 7674593206973476683784) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023543)) (node (node (lf 8043618172539877081226) (lf 8855355973274968883224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220062870) (lf 15301640264) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489244826) (lf 7231979442191768993812) (lf 122060489244826) (lf 122060489244826)) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3457381) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 128654135607336) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 139646433427528) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599)) (node (node (lf 5435957257) (lf 11274616843) (lf 5435957257) (lf 5435957257)) (node (lf 96218878664867) (lf 8634112148975479734316) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 9372026982006338224234) (lf 114912724082829) (lf 114912724082829)) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 7822338321638029361206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 8781587002582412951560) (lf 14698569875) (lf 14698569875)) (lf 1007707)) (node (node (lf 1302559) (lf 9371954879332323426328) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 8781505945485701529622) (lf 15101321375) (lf 15101321375)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 9371783744745506291740) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148511) (lf 139653278580836) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101198496) (lf 8781397866791225835556) (lf 15101198496) (lf 15101198496))) (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 88859811120682653817520134) (lf 100067101294636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165251) (lf 8412697198885266473044) (lf 13893165251) (lf 13893165251)) (lf 59930565173291)) (node (node (lf 10403094675) (lf 102263910105146) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 6051162634893771505672) (lf 14027448519) (lf 14027448519)) (lf 16175194289)) (node (node (lf 2214797321) (lf 819738699897421848) (lf 2214797321) (lf 2214797321)) (node (lf 3557187605) (lf 12483231802) (lf 3557187605) (lf 3557187605)) (node (lf 122059885166742) (lf 7231817308207136849932) (lf 122059885166742) (lf 122059885166742)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505680) (lf 954848890963263516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 860289795624386718) (lf 1008922871206674504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162520101) (lf 7674737338654227218470) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 128654404042796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8855491114249139077204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742821)) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 954862085102796852) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 6125057697579801018376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 111830139851395718072385586)) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730988573316399126) (lf 1026922977675739194) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 5903633724897170210836) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 819747495990444072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1053967664244621384) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 8781541996272953114686) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433735) (lf 10201686040) (lf 1433735) (lf 1433735)) (node (lf 11879653543) (lf 9371864818334892130348) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478159274122) (lf 1080987063925211232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826438324327)) (node (node (lf 7822230218758660702340) (lf 128652189450312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 119858981978166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (lf 8523800679)) (node (node (lf 15944730714125) (lf 8486457120597125791768) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 983112) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 5903651740395191353366) (lf 1826911) (lf 1826911)) (lf 3277089))) (node (node (node (lf 92918464454789) (lf 3424615) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517145063557) (lf 918826688061177896) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 8486457149184428113996) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941351)) (node (node (lf 9731940489) (lf 1144006672784883723) (lf 9731940489) (lf 9731940489)) (node (lf 129204361715875) (lf 9371999926323713490988) (lf 129204361715875) (lf 129204361715875)) (node (lf 936861435992506508) (lf 666609718919331852) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203773485263)) (node (node (lf 10671546515) (lf 6862945483724127797272) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 8855392018564662329398) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 6051198665889813790732) (lf 5704818709) (lf 5704818709)) (lf 69826438225983)) (node (node (lf 6375612447) (lf 1080947481506611224) (lf 6375612447) (lf 6375612447)) (node (lf 12819325099) (lf 139652204838996) (lf 12819325099) (lf 12819325099)) (node (lf 17114587355) (lf 7305631313796454940698) (lf 17114587355) (lf 17114587355)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 6641602571436743295004) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 7674701303260138422298) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 756683911430455428) (lf 3457387) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229436549) (lf 981877085797302312) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 1008918474770874444) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15504023721)) (node (node (lf 11879456905) (lf 12080701492) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 8264961099116549947444) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 855771898385514528) (lf 5436465227) (lf 5436465227)) (lf 9372026984762366017710)) (node (node (lf 1677910037) (lf 774702703623634968) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 1035927977907241014) (lf 3959873587) (lf 3959873587)) (node (lf 117112082825364) (lf 7231790286609372577804) (lf 117112082825364) (lf 117112082825364)) (lf 140204310388927))) (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732696719070832541742) (lf 131957099724906) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15504023779) (lf 7305766427282834440228) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127004935774371) (lf 8633895976193365557292) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 8634085149367948017748) (lf 4899528773) (lf 4899528773)) (lf 109412288167125515646877738)) (node (node (lf 14161207443) (lf 1144016569262653498) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 954862082686779444) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 5682263782215928414216) (lf 16040714443) (lf 16040714443)) (lf 958563)) (node (node (lf 88520954929289) (lf 102264782405656) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 1144016568389795898) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510256201) (lf 7305631306099873546252) (lf 6510256201) (lf 6510256201)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 9371806279240076607646) (lf 116556286296136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 107598678076771388835266596) (lf 8781587021274110623786) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (node (lf 3288670247) (lf 954857684640268332) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 1144030862041350228) (lf 120410416455883) (lf 120410416455883)) (lf 7584194605)) (node (node (lf 99516339658901) (lf 983047) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 1026919679140855860) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 8781388844198808289288) (lf 132505178595533) (lf 132505178595533)) (lf 1859763)) (node (node (lf 120409073885339) (lf 1008889885857742872) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 9371999934020294885434) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844702937114) (lf 7305604288900155785236) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227927))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 11274879016) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 126451891093576) (lf 55531042021443) (lf 55531042021443)) (lf 15504007335)) (node (node (lf 7600842271574581133446) (lf 1008889888743620632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879653513) (lf 8412724198492798189612) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710733) (lf 9371999957110039068772) (lf 59928551710733) (lf 59928551710733)) (lf 110621361574202983892762670)) (node (node (lf 84022336846697872777953286) (lf 119856096542810) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698586323) (lf 7231979435594699227144) (lf 14698586323) (lf 14698586323)) (lf 17114783927)) (node (node (lf 88521223397525) (lf 8265123213309972791320) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606761) (lf 128656551526476) (lf 8120606761) (lf 8120606761)) (node (lf 12913153249393756454942) (lf 6493992586751244533782) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3408183) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 7527082315773431414812) (lf 12819112095) (lf 12819112095)) (node (lf 1532077) (lf 131956428636256) (lf 1532077) (lf 1532077)) (node (lf 53332689952801) (lf 7674701306558673305632) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 1053934679835361320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1026932873280389196) (lf 1630279) (lf 1630279)) (lf 131956832239784)) (node (node (lf 14027202705) (lf 12214255623) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 12080185396) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 936845487368699952) (lf 5302214727) (lf 5302214727)) (lf 9372022478413690945710)) (node (node (lf 1677910025) (lf 774702706844860440) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 1144014369366933558) (lf 12148170899) (lf 12148170899)) (node (lf 14967005335) (lf 8191020978444014092300) (lf 14967005335) (lf 14967005335)) (lf 140204243271870))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 10469965852) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309487) (lf 139654083887216) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772475619) (lf 7453277330577507614758) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005338427555) (lf 9371783753541599313964) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528713) (lf 8855464092651374805076) (lf 4899528713) (lf 4899528713)) (lf 129207851638955)) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 98964100153396) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7010438362724686807048) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 87971199107220) (lf 10201137176) (lf 87971199107220) (lf 87971199107220)) (node (lf 3691405351) (lf 8412670162993851039802) (lf 3691405351) (lf 3691405351)) (node (lf 5704851481) (lf 7674638245168773726220) (lf 5704851481) (lf 5704851481)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 774711499716657192) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1144034160575987784) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7674728336952530599984) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 756688302966505483) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 94566053642284) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 1053962167626055770) (lf 129207314784459) (lf 129207314784459)) (lf 1957999)) (node (node (lf 117110136316053) (lf 17046757502) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 1053941276905127988) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 7231871349203642138632) (lf 132505178579089) (lf 132505178579089)) (lf 958565)) (node (node (lf 8043492070650799079562) (lf 1143997876692123672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 14227767368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (lf 3195163))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 123156577386536) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 1144042956669141064) (lf 55531042086981) (lf 55531042086981)) (lf 16577781959)) (node (node (lf 3288473613) (lf 85771235688476) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 8855464070661142249516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124496039062568972) (lf 1080990362460094566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507192090799)) (node (node (lf 10256632915856606773254) (lf 131950724448368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030800529) (lf 1008906378532159542) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 7305793433487435923464) (lf 1728707) (lf 1728707)) (lf 991351)) (node (node (lf 10805813389) (lf 8634085116382599184408) (lf 10805813389) (lf 10805813389)) (node (lf 1405189058061467672) (lf 119860995244116) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202833862875) (lf 6494019608349008805910) (lf 140202833862875) (lf 140202833862875)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 9371756723147742019612) (lf 14966579355) (lf 14966579355)) (node (lf 1417373) (lf 128658162139236) (lf 1417373) (lf 1417373)) (node (lf 15101313184) (lf 6494001601647080685604) (lf 15101313184) (lf 15101313184))) (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 8412526040109193527340) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1053954471044661324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1925227)) (node (node (lf 1812111379) (lf 100064618414134) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 1657386792662171696)) (node (node (lf 1677893641) (lf 8264952076524132401176) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 16577716375) (lf 6493929530858903093260) (lf 16577716375) (lf 16577716375)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 1144000075715379228) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866527) (lf 1035940071326974024) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772442787) (lf 7674701309857208188966) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416009) (lf 8855473099850629562452) (lf 5436416009) (lf 5436416009)) (lf 129207784521898)) (node (node (lf 46732801187861) (lf 15033171979) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 918833288083767348) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 6051252706886319079432) (lf 62127843418185) (lf 62127843418185)) (lf 811091)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 981886981401952314) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967193) (lf 7674701295563557027852) (lf 8120967193) (lf 8120967193)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 98967321215016) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 123153356161096) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 7674728344649111994430) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 10200743943) (lf 1433739) (lf 1433739)) (node (lf 92919941079177) (lf 8633995055385167888428) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 1035951067651424352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856897103)) (node (node (lf 6641530511650192507012) (lf 119856096297032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 12214403126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118928) (lf 8781397851398063046664) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8523817079)) (node (node (lf 1286173) (lf 918817894920978456) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 15435874376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 7453340371076686266388) (lf 122060489179290) (lf 122060489179290)) (lf 3522845))) (node (node (node (lf 79791760605864921497911300) (lf 3506533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 131952670539816) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8043735291414593568844) (lf 125907840311491) (lf 125907840311491)) (lf 131407143526567)) (node (node (lf 3288604689) (lf 11275427880) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 1035922480349102124) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 1144042956669255786) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485287)) (node (node (lf 10671562903) (lf 702645109585575960) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328720) (lf 8412634131997808754742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (lf 1007675)) (node (node (lf 2214846491) (lf 1026904285978066968) (lf 2214846491) (lf 2214846491)) (node (lf 11585104751532957909034) (lf 128657088397396) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 6272613645666841002010) (lf 140202833862863) (lf 140202833862863)) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 10469572636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 128658296356966) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 7010528450110397169700) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952419553286) (lf 819749695013699628) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 981901275053113428) (lf 15503777987) (lf 15503777987)) (lf 59930564976683)) (node (node (lf 12013707411) (lf 981886982677020730) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 6272523563778688778248) (lf 14966989007) (lf 14966989007)) (lf 132507191877809)) (node (node (lf 270361) (lf 7822239225953552613400) (lf 270361) (lf 270361)) (node (lf 3557072917) (lf 139650460008506) (lf 3557072917) (lf 3557072917)) (node (lf 135254830104726) (lf 7305604284502109274124) (lf 135254830104726) (lf 135254830104726)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 9371900838335818137628) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298414) (lf 1026937269984591944) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 55531981545509) (lf 7010555475006696325162) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253963) (lf 3408255) (lf 253963) (lf 253963)) (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1053958869091172436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742797)) (node (node (lf 117108257235091) (lf 15436177510) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 8412697181293080428596) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 6272631650169745866760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023651)) (node (node (lf 50031738740763) (lf 131951596797976) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 9371972912422530613306) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 6272568606372032331796) (lf 52232909840411) (lf 52232909840411)) (lf 3326223))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 8633895973994342301736) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1080989262411497544) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 8191291221909447508030) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695879) (lf 83572212432920) (lf 1695879) (lf 1695879)) (node (lf 11342766217) (lf 8412670155297269645356) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 1144037459111116896) (lf 1679437) (lf 1679437)) (lf 69826438324303)) (node (node (lf 7822230220957683957892) (lf 8053653511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 123157516910646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 7305703361494888349704) (lf 6107603027) (lf 6107603027)) (lf 8523800631)) (node (node (lf 18143888187405) (lf 8634031073187070640152) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691323417) (lf 17046683720) (lf 3691323417) (lf 3691323417)) (node (lf 69825498701915) (lf 7010456384819777716246) (lf 69825498701915) (lf 69825498701915)) (lf 3293473))) (node (node (node (lf 92919001325701) (lf 3457383) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229469349) (lf 1008898681950765096) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311429) (lf 8855392030659290234956) (lf 125907840311429) (lf 125907840311429)) (lf 131407143297191)) (node (node (lf 10805715085) (lf 11543830572) (lf 10805715085) (lf 10805715085)) (node (lf 129205167055019) (lf 1080958476622889004) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968260748) (lf 792710508083281932) (lf 114362968260748) (lf 114362968260748)) (lf 140203773485231)) (node (node (lf 12282159251) (lf 92369177608216) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 954863184614424630) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 6124985642184786214924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14093884496544902529118)) (node (node (lf 2080595991) (lf 1143997876692516888) (lf 2080595991) (lf 2080595991)) (node (lf 12819325083) (lf 123159932829786) (lf 12819325083) (lf 12819325083)) (node (lf 14967070879) (lf 6494019610548032061466) (lf 14967070879) (lf 14967070879)) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8781505947684724785178) (lf 1843297) (lf 1843297))) (node (node (lf 756688309476966532) (lf 3162479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6641602578041397330052) (lf 1008898683561574440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 8486529206778466173004) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175128745)) (node (node (lf 14026940553) (lf 12080021515) (lf 14026940553) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 819754096281436212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 936838890701586468) (lf 5436465223) (lf 5436465223)) (lf 8855513644349823500462)) (node (node (lf 18143619768329) (lf 7822194189957278826520) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 9371981917422762115126) (lf 12282405043) (lf 12282405043)) (node (lf 117112082825364) (lf 7305577262904345001996) (lf 117112082825364) (lf 117112082825364)) (lf 140204310257855))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884619280) (lf 126454307012636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732696719070832541726) (lf 15704457322) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15772459235) (lf 8781505953182282924068) (lf 15772459235) (lf 15772459235))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617059377319) (lf 819749698234925100) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1008922872817385556) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059)) (node (node (lf 12013756563) (lf 1105992) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1008905279020531764) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 5903624711100845686792) (lf 14966972615) (lf 14966972615)) (lf 958547)) (node (node (lf 88520954912905) (lf 7822257240352062128152) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148056213) (lf 7822338323837052616762) (lf 12148056213) (lf 12148056213)) (node (lf 8120967253) (lf 7010501415318493364236) (lf 8120967253) (lf 8120967253)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 1053928082765594652) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1144030862041055304) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 7231979457584931782704) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 81605370723245044590002182) (lf 1138695) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786663433) (lf 1026915279751938092) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1008926171352268890) (lf 129206509478091) (lf 129206509478091)) (lf 7315693645)) (node (node (lf 117108525703317) (lf 1106040) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 9371972909123995729972) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 6272640657369000624136) (lf 132506252353743) (lf 132506252353743)) (lf 1728691)) (node (node (lf 120409073901723) (lf 1035911484024619032) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 1080966173204283450) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 6272613642368306118676) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 112161460944936) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 1144040757645852744) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527)) (node (node (lf 1187857) (lf 1035911486507892760) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 8634085127377715462188) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 1080989262948466788) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090855)) (node (node (lf 10256524826167014998022) (lf 123154631426144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318390276241) (lf 12214796342) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (lf 2023655)) (node (node (lf 10805813403) (lf 981868289704280088) (lf 10805813403) (lf 10805813403)) (node (lf 8120606745) (lf 131955086458956) (lf 8120606745) (lf 8120606745)) (node (lf 12913288357932668928030) (lf 7674584207470803320854) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 14966595743) (lf 8264952078723155656732) (lf 14966595743) (lf 14966595743)) (node (lf 1532061) (lf 15033368672) (lf 1532061) (lf 1532061)) (node (lf 6510223393) (lf 8191210140623480274976) (lf 6510223393) (lf 6510223393))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 1144006672785539112) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 8855473095452583051340) (lf 56630151028807) (lf 56630151028807)) (lf 15436906664)) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 936845487771353136) (lf 6375989323) (lf 6375989323)) (lf 1974385)) (node (node (lf 1677910025) (lf 9371720692151699734552) (lf 1677910025) (lf 1677910025)) (node (lf 12550856883) (lf 12482838586) (lf 12550856883) (lf 12550856883)) (node (lf 14161600663) (lf 8781316788803793485836) (lf 14161600663) (lf 14161600663)) (lf 140204243140798))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 139648446742556) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911309471) (lf 17046683768) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 8781442903887011250214) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875298467) (lf 11543314476) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 1026937271326900308) (lf 5436416069) (lf 5436416069)) (lf 130857656139978)) (node (node (lf 29139004497941) (lf 14630871130) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 7822338320538517733428) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 8191029983444245594120) (lf 53331750412361) (lf 53331750412361)) (lf 1007715)) (node (node (lf 84122707067016) (lf 112160387203096) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309031) (lf 8855392020763685584954) (lf 4228309031) (lf 4228309031)) (node (lf 8120868889) (lf 7231979437793722482700) (lf 8120868889) (lf 8120868889)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 7822194198753371848744) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 1026943867054456904) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 7674737344151785357360) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 756688309610414104) (lf 1433745) (lf 1433745)) (node (lf 2751766537) (lf 1144008871808401452) (lf 2751766537) (lf 2751766537)) (node (lf 129207314800843) (lf 9371999951612480929882) (lf 129207314800843) (lf 129207314800843)) (lf 62129856929895)) (node (node (lf 117108525670533) (lf 17046790270) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959783715651750) (lf 9371999930721760002100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 7305658325498614562824) (lf 132506252353681) (lf 132506252353681)) (lf 958549)) (node (node (lf 8043618172539944263818) (lf 7822338305145354944536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161174) (lf 14630469704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245001371) (lf 8781397857995132813332) (lf 122610245001371) (lf 122610245001371)) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 3375461) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517145063587) (lf 125355600674856) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042021381) (lf 131949449314376) (lf 55531042021381) (lf 55531042021381)) (lf 16577781927)) (node (node (lf 2214731785) (lf 85771236081692) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 1026915281094344748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531337228) (lf 1144040757646000230) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 140203907735783)) (node (node (lf 100615582834835) (lf 139647305891960) (lf 100615582834835) (lf 100615582834835)) (node (lf 797232803100295312) (lf 1026920777310076982) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 7674728314962298044424) (lf 1728659) (lf 1728659)) (lf 1040507)) (node (node (lf 10537312397) (lf 8855446045267516456984) (lf 10537312397) (lf 10537312397)) (node (lf 1405189057927249944) (lf 123159530176596) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 15101321423) (lf 7305766419586253045782) (lf 15101321423) (lf 15101321423)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 102266662387868) (lf 131956697071716) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709957996704) (lf 7010510435711887654948) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 8633886968994110799916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106405347334) (lf 1080976068808933452) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 61030211084363)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (lf 1657386792527724592)) (node (node (lf 204821) (lf 810731503863889944) (lf 204821) (lf 204821)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 16577519767) (lf 6272586616372495335436) (lf 16577519767) (lf 16577519767)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 7822338307344378200092) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551833775) (lf 1080976068271767624) (lf 140200551833775) (lf 140200551833775)) (node (lf 8634112179769926238370) (lf 7305793449980110340134) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 125355869110316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1035944470581657684) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 83417800140907063963435012) (lf 15033524320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7010483398720960593928) (lf 62128917192781) (lf 62128917192781)) (lf 811059)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 9371927876426256826426) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120770585) (lf 8781505939988143390732) (lf 8120770585) (lf 8120770585)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 810740299956912168) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1144037459110920264) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8781532989073698357310) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 10201653272) (lf 1695883) (lf 1695883)) (node (lf 11342766245) (lf 8855355984270085161004) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478226456714) (lf 1053965466160939104) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856897071)) (node (node (lf 7822122132367603810436) (lf 123151745351691) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672337) (lf 112162400469046) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 6494019600652427411464) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8121147495)) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 15704342600) (lf 3691421737) (lf 3691421737)) (node (lf 120410617757850) (lf 8781505944386189901844) (lf 120410617757850) (lf 120410617757850)) (lf 3178785))) (node (node (node (lf 79791760605869319544422404) (lf 3359079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229436579) (lf 11275272232) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (lf 127008828350631)) (node (node (lf 5436088337) (lf 92368305455144) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 8855491092258906521644) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1144046255204139120) (lf 114912724033677) (lf 114912724033677)) (lf 131407411994831)) (node (node (lf 12282175639) (lf 7822122132363240767512) (lf 12282175639) (lf 12282175639)) (node (lf 1080961229026295952) (lf 8265096208204882935862) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5704933445) (lf 5682263784414951669772) (lf 5704933445) (lf 5704933445)) (lf 208915397509228)) (node (node (lf 2214846487) (lf 1035911485232824344) (lf 2214846487) (lf 2214846487)) (node (lf 11585104751532957909018) (lf 131955623329876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 7010483408616565243930) (lf 140202833862815) (lf 140202833862815)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 112160655638556) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 131956831289446) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 7010555471708161441828) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 9371927890719907987540) (lf 15503843527) (lf 15503843527)) (lf 61030076604459)) (node (node (lf 14161191059) (lf 1008908580441292858) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 12080578612) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 6493884492663606050824) (lf 16040730831) (lf 16040730831)) (lf 16174948529)) (node (node (lf 204809) (lf 8264961083723387158552) (lf 204809) (lf 204809)) (node (lf 11363716796102272647188) (lf 954865381221662778) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254024700054) (lf 6272613637970259607564) (lf 135254024700054) (lf 135254024700054)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 8634085118581622439964) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1144019321196298398) (lf 1035944469373550664) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13134604257418382426180) (lf 7231979454286396899370) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 26940786663461) (lf 11543707692) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 9371999948313946046548) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7315742765)) (node (node (lf 117108525670547) (lf 15704580202) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 8412724202890844700724) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 6493992579054663139336) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023635)) (node (node (lf 85232590831888008332066826) (lf 10201530392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 1035930176930496570) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 6272586620770541846548) (lf 50033349713947) (lf 50033349713947)) (lf 3227925))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 819747499211669544) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 125352379449416) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 8781587032269226901566) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433759) (lf 981868290979348504) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 8855392013067104190508) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 1035953266674679908) (lf 44535388921925) (lf 44535388921925)) (lf 110620845065368920025317422)) (node (node (lf 7822230220957885309060) (lf 8053653515) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795094032) (lf 125356540198966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 7453277314084833198088) (lf 6107586627) (lf 6107586627)) (lf 7986798647)) (node (node (lf 1279039888305635348) (lf 8855392002071987912728) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120623145) (lf 116561923440716) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034719) (lf 7010483406417541988374) (lf 53332690034719) (lf 53332690034719)) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905424130181) (lf 1053934678895558696) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377182341) (lf 954875279242330188) (lf 125908377182341) (lf 125908377182341)) (lf 135805189808295)) (node (node (lf 11879456909) (lf 11543863340) (lf 11879456909) (lf 11879456909)) (node (lf 129205167022243) (lf 1144008871808794668) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713499443340) (lf 855760903269236748) (lf 112713499443340) (lf 112713499443340)) (lf 140203773452495)) (node (node (lf 12282224791) (lf 6715389545532692463640) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 9371900852629469298742) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529086)) (node (node (lf 4228112411) (lf 6862945485923151052828) (lf 4228112411) (lf 4228112411)) (node (lf 12550824107) (lf 125358956118106) (lf 12550824107) (lf 12550824107)) (node (lf 140202699612319) (lf 7010528444612839030810) (lf 140202699612319) (lf 140202699612319)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p36774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc44d4fa980c23ea2063c0f90a12031a3dcc7b9018d3d262828f489f830414011801d1f713efe0868fbd8a3603927ddc10d0f5f147407240a58f5e02927dcc2e501093ede388853c9f6b02447a54fb3905e1e8a7a2cf45044d3ec62268f8c9e433c840634efb865e3bea7d7c10d1f553eb6418883d915220f27d5c0990676039226bc09b09ad3ea61d7829e9f4f017406387b3114e1e8c03a80051f110dae1b580e49e4f1dec2f44833818e3c9c0b347b7818e1ecc3db88a711461e8c4198073000e124226dc09b09b53a4674885409f4b01a419e80e49f4701e47a782269f3f07fc0478f9e9f430edc7844f9f822e3e761db8f4a9f371b3c6364f998c0e179a7cac50500ba11347ca4f9780ba3e5625584929f233e440634f93909214f27c8c7b70f4e01d23dec7bd018d3e3e02e818702cd3e3634f84c08f3301743cc4f63830e3d8a7c5c7b3018d3e2677f8298913b22bc44e873a9f0f1c7c1bb4f8580ba0b0c01d80709f071e9c3ff4f81830e03bc16383291e113dfe06680df0ef61b8c7bec70f06ed3c2602e8f3310d21fac14b800f000a3c22799c05d0f561f247994f219e420a727bdc0c708521ee4412c88b10493de638f83729eef031c786cf0d044d1fde43487f69eeb085c1e6482d914620b241cc82910713dce38d83768f5f1ebc06347b58f6a031a7b8cf4f04453dbe066836e9edb1e9c3d84f6b822e0592176c3f305d93ade0348eb69ed30cfc2204f6781220bb27b2c8bd102f22bc40b4f6380ba03bc0fb822302ca3d1679587d88643025407f83211e891e763ce884e8f3721a43cd4eef867a0aca040c0cd01b2020275bc33d1ddd216645788588f771eec06347ef8fde3adc1ac4f61854e0f327afc5490e413d7610984449eb70e1420e83f683d703f40f54f59834a021a7abc51f01c93d5602480868f3f03ec3cf4ef3819a034c7794f13818e3c4c3f84f53914e1fba7a8c2470cae0a7a3f3c8a30fcd3d3e3ec87a791461e9a7a6c18704453d2e02f80c71e4e05b27a4c0f9018d205645d88149cef3bdc1ae489b8e761ddc73b889a8f0322e43c04f478e963b5c45cc7771cee22e27a2c05101593ce60488061048e3ce417787e51e4b22a43f84f219e4a1f9a3f1c0611e71028e0fa81d9018e028c3d7c7b3114e1eba3cfc095008e02b23cec0c70f3e1ef23cac7e30fd61e543ce87a3106e3c827a1c7b7018d1e6606387b30f6e1e543cc87a310663c8679080749e83112406384930f6e3cfe45188329e7b1fac43488369e77200c1ae4f39848e0a6279bc44d09313cd60c68f1c9d67012475947c580be03c4168818d018e1ecc3db87950f321e8c3e28f3380e2000c0b24e9580963a523fec8a90ff9020602480809e63026c797c51901c93cb679380c69e473c8c0634f2b91461f12794c0f51df13c9e3e28f2591461eda791c7b91d5e0592401c79d10053c86003849283d702540f58ef28f83229c3e04f1f80be00ec07781871e3b01c477ac0c71dea1e8a3e7c88b0f9d3c1678287e29e3707f40b2408380ca020a78cc8a70fc53c5e03280808f9b22a43e6482f914e20ba78ac0c70f9a3c4e45487b49e231e543eb82249e1f088c0638f0d9dea1f5a0e7c097039d3c2e08c81808f8f1f1c44587e89e1305940388f078f823c1645387a29dfb026477e4ea581363a92781c79d0fd53c061a483d0910322f445788809dff1fac063879d0f753bf61a283049df7091c14b4ef986b23bde06387fb1deb229c3d94ef3809e02b2778c06906923bbe12482b2810f01940434eed80d20d2412482b4912f1c543d0c7a1112d3bae00f8031050d3ba60268e8683a7025c0e9443f8a4e184a21ec43f01be10f2773c6ef0f193b9612982550e913b8e0bb83d0815302a42804ee18376077a76bc7551dad3b7e085823a9dbb1d743c0415182a2160a76dc5631db3051c2c14ed78ede1e0244fc89f0e75214645288509dab049c3a44ed390be21b440e48579176215a768c10906dd3b3e7668748900b22944024ecd805a00bc31b4ecb84b20d1c1814ec9868a0c02763c34306053b1626684f88ab31dbc3be8713117222ec44845518aa203442ac4ec3803600bc2414ec184960c6c1804ebf8b26162c0954e8f88b23a3a75ec09b0a42116426d4ebb83423ae608c81549d6f229c3fd4821914e208275ac06b0ece1282759c0650206069c0414eb1906a3abe44587c69d5b01ac290866d8942198c33687489d57035c06e80329d531d343238ea78eee21c445288b0849b093412787488b371d9c2cd806b0a421282752c52309b53a8e081820b034a08da750c52b01c93a7e39e87430b393a763b18cdc90c7141429f423f914e218a11cc23f019a08e274dcabf081a2e6a74cc6110a3a155a74bc0df04750b7e032810505be021274ac06505c60212749c10906e93a4641788a710913a3e04d852109a516862d0873f0b353a362ce859b0ece3a2a73fc09b08a639fa745c51b1d1301ac22884a09d0f019408380849d0b083c308851d0c093a0e032851b09413a060328107010539fe278851909a539f61428277006539ee3b984b90d7a170473cc77710ae39de45d88aa9ceb0d1c1824e7384a20c022f0c7470e7e0aac1e845c98ee617842e485110ef939c633e8e689cdf22ec45c4e6d82520732735c5670ad200ca734c25106860aea733c6c309d5399629a85391909) (ReplayFast.packedGroup 6 0x124c6eacfb300e536ce7018dd503b636ca839c047015d41c61a0871d0a3e1c1a837c1211fb541b62fc906b8ad61742834c2110242072a833c5cd1cd941963b1878c9ef30b847bc506387620592830c71b06e9417e0938389039540ae082804d205541763278484a0b715ac2f585d0a0b306cc0c05057823608240f281caa0ab072c0e781290ba13f7631a8fdca0a719cc33c8748a0a318dc3a4504f8eca1e2a826c45d08b61d22825c83909213c4e048833107e63c4a824cf2505e1411e22a8482a08b146c25050438ac61602820c6f10f1540fe1218f851e0a0a5a81ec52909413e1e0868f869ff70cbc7fd503b80ce085c07250398ec617c43c750378f5a213c2a0503584320602819c6fb0f1540c61d98164a05f0064042502d8dd21aca7dcc32f048e02440308f430f761f9c3fb8fb8a0570b940425029857a0212813c3af1df53f2e0338fca847b08f42a050258b760702811c6110475408610d843aa03f0cfc10d8fba8f7f086c3df4f8d848a0bbc7c68268a03b1c2c384901b8c5a1ad280cc60f0a75405e37580e49ee3085c0338f70a02b194c250501380960212808c455090d403e00d80829ffb401c1fa4ea18a563ff23dfc34d1d411ec631386b4826f028409b87bf0f613d3e3e3829c844b3d3c1124ffd8f123ff2806c3b31e35402e1bf83f48d1b1c3c34650098a36154a803c8151155401601884849fff21b43de87a310723ffa801c4b500f1400612682889fff01d400384909f2721b47c94ffd869a1c2a7f8cff108753fee1238f191ea63ee614b8fb905e13fe6126828c9fef1e9c03a4ff58a523a227f9c43d08761d8c7f8c34d0f1508f6303823c9fdf1d8c3c54fed842e3fae08c818083db07b40564fe98d662fd27f3c789069a110a7f2cea70c893f8e32784869f7f03ec0424fb987563ec61f8843a9f47040427b80b0814b024418680a49f3f065403840a5848a029222ac45708aa1d227cbc0711e0e3c6a7c7c7630be21e2a7c6c7e10fe53e2e45c877c9f13040c0d380491e2d3e0642388b09eff012c0414f5b830e3c6a1e9c76b07990f2e1e5874107a53d4679e8492818f03e40634f478a2e3dfa3f7c05d1f45029619387ee811b02340524f3980c23e22790c0611e411e063b78780814703ac051466d80d619b279bc04901051e5603187949e3f07dc78f459b8b361672756c4591d590bb604882ec9e4f0cac1af4edd81263e32733c0931f6122ee28b8f26916f0cd47cf48b580c63d42459c50f1e6d22be3b78f46915b01ac7dc48a980d63efa453c1f71f1d22960fb8f809147141c7cb489f865e3ce244cc7751eb5223e3b78edc80eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c46a58ee21a92351c7710d451a863b886a08b8b1dcc2e245c18ee61702321c74d0c8519163a68644852f018414b42ef81220bba0dfc08f037d070604781c0892b018c24a449380c6124a050c08d014112f604984bc8923018c248449980c6126224bc063092d0a6e030829a853f018414f429980c20a6214ec061053905b602f816c82cf017c0b3416980be05a20b5c05f02d5059602f81648977024c25d44bf812612fa446c5371ccd0e7e3a8839e8afb1d3c2be42f181220bc2260c09309811df63b7877c87eb1dd41fa45c78ee6171a2e1c7730b850fe63ba83f887ef1dd41fb477f8ede1dfa323c74d0c8d18fe3a6863e8c831d34320488b914a227a43dc8a510f5203e452880e90e322944384887915e22b23f0c8a30fc11efe45187be90db229c7c5483b914e221a415c8a71075207e415881e901720ac40547d590561f5242fc86d10bd214e4368852908f21b442347d390da1f4a442c899110921f644c887c908b22644224873913221ca43fc8bb10fd21de45d8876905320a4447486b905221aa42ac82910a9213e414884e90d321a4446481390d2204a433c88b10cd204644588108fb7222c3ed4015915200523efc8a90fbd1dde45b8776916322d43bb48ad915a1dda455c8ab0eed228645987768f2f22c43bb473b91421cea00ac79700293c2e077805d1e153f861f981ff0662108a77dc0611df53c6e08b805f1e353bbe0348eee9d9702647654ec781323b1a764c0991d913b0604c8ec09d33042c74c44d38136134a05ac095016902c604a80b09ce301a473842b380d20aca26ac09b09a9136604d84d8857701a415d42b780d20ada15ac06905690ae603482b886130264184430181320c02181c09906050c1604c83049ce70264739430781320c1a250c06b0941060603381808113019404440af812a02ba056c095015902ce04a80b29cdb025c73641cd812e07320e5c0970395074604b81d09fbf041c74a4e6980d239a27b8c34d1ead3c2e7b880708fdf1fbc17741a18416019c0d08f0a9f47183c25a8fa29fbb18cc0194fdb80ce082c0d281809ed70cac3fec0f506b11fc63fe87f09e1b07fc03083b71ed5031e063860d1e193f66010802f09413f5e79588229fab18147e9c56b0bad3d263748790904f21a44134841858a2102788c3b31e1121061648d5e8fd720a4420479b802a1e6c3f547b381ea024c7a4860f1e221eca7e8c097042a3eea7e7c02f0036121a042c06501093f3608d803285bf012c16f4fcb841603927e4c1a30b3d3f1e12482889e273c4c1784e75813239d27e2c04d1d013f0e1a3870c8b7f)) (q (ReplayFast.packedGroup 6 0x56a8e5c53b1fef3fdc42651c99cd61612416c82d107d471e75584a0a38b18b435b51c38ce244ca8e0c0d1019e1e2438651bf88a6134a8dec5fb08893c3e0fc8f0ea3771d943c645cd8b9a074a8dccee5056546de2de81c0a36b07f408b816ca367017c10287baa36315b42308748a35f173c74751ad865e0a7a8d5c057090946a6101816ca34f1314836515da2ba1b7a0f4c1e902bd02ae05584fca34b042c30a516d8a4a1a9c23084d48ce717c47c79039217645348b6861303420efc2b185990b023a2c3398748a347228444286a0a343207442f85c290bb221442e519f8a9212128cec069056a00a4072519b8dde46663b0878aa32f158c8cac76b0e91462e363918aa32711ac8c8c6210c7d463e0bb876b231b15ac2e890d90b45462e234863ea313083487e45798e6a15e43225187899a13fa8c2c84710e9460e31382f50d614606365809f22ff228442284eea2fb1dac2cc4f818bba1702446cf81111945ee36786230d4145e602980b4a037026c04c901a912b21c444a4e2f8d3e38ba773c7611dcd45de3a78385083a34ca8bac4191a6545ce29a8712a2e3187c3a6889aa2df026c04b85d4a2db158c2f887630b3945ae737877ea2c3026c04c87b1012a00ac00c9160a2d3176c45751678d9a1dfa8b2c6cd08321e328b0c48709fd201e4398806a2bb21a43dd50a3a1461dda6d5c311061a36aa6d3cda7061e387a8acc09b012a152427e515585d6367a6dfc09b012e17b42ea4d9f813236fc6cf81d903b6371a6cfcdbf012a02646bf81d71b3d452604d80970aca175a8a3c03700e1198633087488117022c4a550938a5a3ff645087a10e25206e442881a912f225c4504ef5914237d6439863e9b7f025404c80971b2e37d40ee8dbe9d4722143514dff922610744a74dc9a1261a8a6d9c8b90efd368604d80970ad617ec2ec4d99813602648164d338eea3ff2463c095012e203e40791488117456c045892e901f451c6e481db1b41022e069915d2176456448c80d50876244c01380d30302060c045841d22c24552045c16111d606ec3ac8385013602540458099012e36cc1fb8dc11bfe366440c881d007e0774407885f1bee0eec49688c722aa3a8c197855d0b5640e469985c3129e03a4039850f0bc63bd28a4d1491bed457606980d5087645728b1c1bb200e0fda8aec09b013245748ab841111fe1afc36489410f6224e28b0d039129d4576069802722ba06028afc55709f945768ae814d22ad45760d089191226455481c8615129e176c20e88aea2b7026c04b8fd2a2b3252c209915792260f6c4845155926e454e2d3892ca2a3026c04a84fca29f1e84450514d8be218528a5c6e90e4145266e081dd1b31451e0eb81d91b0524762ee891ca28b1d8c3c751438686094415a51419e0e059289fc33d04920b4c15a513d80a602c289dc1770ac616042ce859f0a4e3a2289cc76f0d7e1b6c44388bd22393ff635f82eb1ff944de12b82590e9144d604883270f7544ce12482d7056944c686b8415015d3eb6286844d09323eb4260512f8a22113432b8498a25b195c24b512b822e20ca894ce0b03b23802893d0df09b54496049850f10d9448e19a82071e85063e0c7816aa24318242f3511f842610140e5511d8eb61dfa88dc1092233083407251178212445610780e4a2271c7c28d8554a2230cec18b824b0601443e081804b1e2d443636090e2a21715b42c8845d0e91440e033910282a3158c0a851098c421912883c4e109be36126eacdd5092144160c78d74a20701ac2d051018a521e2a87fc10b01fa362a7d9c50709563ecc24b4dcf86520cb46e747f990521fe27b6c67d057502867b680a0a1fb02641a280e4a1f71ac475e41138226045c6bb483380be20ca87cc059006543de2f8843ca1eb18bc879c7690e9143c606880cf0f121c223f8c32706b21fc47b350ef864e091418682eea1db038c06890eb856a43a600e8084a1cf1c441af50d98a424362796c1f71e5a05aa1bcc213080a0d1421d437186f2033c1b850e585d61b4472150e38c3e1902870c87710dd437e2b585d282bf046c0e5415982be006c0ac50dd8da21dfa86dc5650b01436622c84a0891721c444144818902007c245471791421e8438b50d7820202c286ac05309ea114c24150d38e8a1942868c5650b05433e266905aa19b15942c350cb88f2161a864c27d0751431e0bb90c58ed6168a861c387216143063b583cea17f158c2c250bd9142221435250bb8ac6160a85cc387075142de26685d6a16b11e432850b38a92186a858c76b02ee0f3a857c6270d5d42b626685d0a1571f4c45850a988c61602853c76b02ee1672852c5dd0b89428e3ea81e0a1430d14220509f88c618fa84ec14f0b0d426e315862900650dae2b285d086c70d8c1b5422b8de61bc4072822b0a9e185a119c6f301c908ae119822b01c9426610f8616a12f0d343835095826a0782849c88511411f4640a87d0a123217c2e2508f91560dfc40a83f8a11b0dfc1fc508b8a3a153c0724f5d868a10147ae508980c220dc79f8f031e86002c14c5087812a03f4072508580360a1a841c053015d10ae1f9842aa103135c26d84530a01408e08590229b5b03cc07480f11b5941fe2498fb39f6601d283ec20f02161eba83dc05f11663ac40b650798656108a83bc62d0d5d41d619587bb104e108a701c03d094e) (q (ReplayFast.packedGroup 6 0x26c2c0858308a63f3284ec47b21394b66441887123214b5e3a5874d1689415e82b8614a5ab251c1ed890ea5a7136c0708180a5a3084c22052cf87ca29e2966c3e713614b2e1ed8b58a5930f6c5ad52c787ce26ea06ec02501b94b162b68032a4d316ac62750bd84f21a42114c22901c9037606e84da90eb118426d472788621c9a42ec7670b311c9e3b287928d4b214c43a45c7a17a1c9439386a510ba171a85ec8ab217a215c93452c38ec21a02960c3090062136a95fc5ab1439315e2d385ab18ad4af61ed89bb16c64aee0bb85a0a573169c2d58c5098a7169c2d58c52a56f1d0c39e8598a56b084409081cca567118c32852b199ea33343b78e78a55f46c426d52ad8c3e1b0477a4e799cf23e02955c75b0da61df2659ccb319754aa621783ce99671b4c6594c638da21b6c63152a7866a36aa65ac6d10db632d27c0c55d1f014a960198397254715bc3a452a18ade05f4862529f80b2121a94ec0f91f254a6e1ef8a72a53314943904cb98d9e32e294bc3190e4131866308c68a52b0f6c50b5293910a23043bf428385061942948c74b0e9e2cea88ec6d322393cb602f8f2ca17b1dc485e528f8b4a169c62f528d87ca29ca945c5a50b4e31aa944c221136d4a1e3a6927aa50b3064941c3db16bd4a061288343061149fe06780cd061200b40e5527d883a22647b2877ea4f71dc435d86212179423e3ba908ea1471d3c09a90a2a4f3309c93bc3db16c549d61a38708a49f16942d38b2c969f1dbc3b88b4ea39703cc8e5505d80b2417282cc21920b13c4e0ff8f128fdf03cc3f751db894e493a32dc75b0cb5476607991da9e230cac8ec4dab85923c426d3cdab1b4d439e07c90e6a247018489151218a1244827d9c0f31f6541ee102907a88570cc42154f9f820e3cda691c6bb1a4500e601c8f9ea36f08048db51938d76464a939c20502d944b628a912ca2270434889511b867e446a7bcc10d1ef1418e101906285db0cc41764f2781ea3c9a76ec5111db9399e2868e669177081c45d48b5866622d2459c063116548fe02c923e8977141425d522b867a48aa913c215244d485610a9214a2131aec88446738ec619ca8bdc6b922f53db61a58f6c9fcf086c7f35131820244c2811c20f204522b608288ac8b9b08542e6521f8cca487a760c3451d813efe0238fbea0cf08548334ecb8d523b2a739c3431ce549c6028828ca4df1a1c250526d890a1602935c6570f2949a639a85c6a4cf0d1c07241c5838a48ea932c38f0799498e8be81a0a4c310648dd525f84c21b2487147b7867a0ae20f6c7b7000200346ea40fd81fa07b292ec249056d496e1d9924ca3d747ac14d525981e21e52927c449007a0b241d9924f0f4620bc78c8493018a0a7292bc74707a13ade1698eb6a4ab04040595253861a3daa928c525068e1aac3834795a3d61e52927c18d00ed493612182c1052d492e295821b0f1218128d6c247235949263b1856b0bf616627cdc5fb21bd36ee02a815c9a4711b4884497792ee348c36186c11911348e4bb8ce10d8e324a4bbc6b90d7a1aec645497592ee25d42d58978832f36ec0c881971a45319e6308f9b18cd318636986d118c1491e58683e71359028665b846d192100de01b80a08b9b04a42e65245818a030c14b92438f8e05aa839c243066a0a5a07dc0fb20e5490602481190346055a91fc2e1062e193c91ec24b051148ee2b285d2a47308540af52378e92115491ac631006512ee22584df097548ce334903c9d8f09447635231866a0ebc79040a181d20284038522f82060222916c19901de01c2915c2db245319ac15c504f8882413c21d52278a46173c30252258c66132c3575223807203c403852218136019c1e483c11dca1d242308032a39b007c22991b1070e4732382c24905751c0e38180e30e09487e39e874305b63b9419e82b4a43b014c056521b809a020a8efc10523bd4866363863ea39f195c8e751d78486475a90bc1d5223d48562e781cc9d830fec760521383ee03d4419521187560de2907ceb1093148361028166a4171dac1ea520981b200840f383fd0395481e3a18586a40b0edc452453f8f3a14fa32dc6d30cb5480e07882c70652480643688330f46000c03851ff848e3ce23f1c32f0fc540fe161903ea2771dac89d51fd802212628ebc2bf23ad08961128f84a3f720d479f8eaf1e8600240b351f98c421aec32040a38a2a0cdc0478041014547de3a1873d0b3d47d634986910c4a19428f9c61f0c7d47c619a8fa0a3df35e40fb8d749fc7009400b8fe29bf7003424c4da58ba207326cecd9d1bf6076c6d24d9d83ba075c6ce512b8f820592865c563219534c63aa877c9a4f13343574d25876e0cd47964d1983fa44aa68bcd171a4e34540ec8d249a2f345c68c81db1a61345e0ee81d71a2d47b613286c90c8d47ae009800520fd061603380650309380e2248e029a57037406c806b00ce34ac30251e980d6019c8f3c5630b3d34ae2b5859e8327064469541859b7606140c981891a4506160338dbb00ca34ac0c28d269b7706640ca818d1b75479614f87c702d9478e0348067070e0f428f0c28b08220a228efc2e50111477600e82b2a3b71ea441a84ab0922001c039507983f241e28ecc2c506bd475e1948f389e23063478847958f2a0a628eac309081a0c0a8e9c449094a12428e8c243239f0cdc14c51cd8b02) (ReplayFast.packedGroup 6 0x281430945798af21cc42078a3f0b4e291a50ac6c9157515e64218a0f0e6210345f18578940b146454945798af22c8c5024a0d89b62a5c8404a05881a1cc425b840f0ee228345024579908615e4507c40d1661226e36d875b0ef915e62068731108612dc50a8a0f0af22cf43b8874f180e2d2455b4579967a2ffa1cdc79710e20e6c2bc889a941f2c4c54a877115b6103c5074a158e9e28545609329183528562078a1495b71d3c73c4acf88d62f6a398c843081a2cc439846418f2e2014438839f0e6e1902549c54909ad1cc65498843081a2cbc3a784b7169e2be467186c90e624ac464a8b2319ad2a4e206884316622b9456d840d1526210c5678b230ee21d3c62c86bb0f2e21c49948b4298b312dc3b8874f19a62bbc6648b498d7e39e2567cae5081a2a4c674874f0ee21aec3cb887125d6464c1328ace95cb210c5498adb081a2cf45988ae4967b1dc43a78b4895cb1dc43a784b7167a14642a4928309b6306c572845f0d7e22ac43f932325de304a59ec61316792d1e35f8ab6967b169c9344ae58b4e2b9256dca931086135c26c840d261e1dc43a78af1115621fc06880e3096e4a641b7868715b64cbc98e8ce92646337a56dc7710e9e2bc4455887f15b64c5499185ab2656316256dc74f0ee22bc4450884526422b6a54bc01f01f92a4e3b8874f15261aec54b4a938ee21d3c42184b71526103499288ab10ae2cc459e8b471f022c8c59f5325952a2cc6987932509b52a4e3b8874f096e1364549840d261e2cc2549c40d15254cd643890e28e6304d43984eef803a3bba998c1c7086a174c39f878e90874cc44215333a4f22c6a998c7631f360ff43c75279a5e649e298cd1a325092a763c8878b0e7e0ff42e94a958d761afc54a484390862c8c54e8bef17f24bde2d88bcc964b16c45924a9d90862c8c54e52f5871e49ee3b483d0953b2a748518c2f096e49ec3b7874f184e1afc450888526461a0c610527b881a2afa851c5a70b562f42691c10906de339606f823697c7103c5f1874f2652281a5f1c40f14492a7654e8c27169f16ac5eb4aa38ad6429a54ec40d15462a743b8874f169230625a1d19315992a763b8840d15461d3c5a192830d761e5c43883db23264cac54e4b43881a2a8c3b8874f16920e3c25b840d16862a8a5a4c6bb0f2e21c48c9932b155d2d0e3b8874f18362adc35f88a107ca0f9c4428a6f136e4c8c50f8c1295472a8c597cb2f16992cce30e863e965f16ac5954aa3969e2a8c58b4b238a92184a552c36d06ca0392551c6bb0e9e2a5e3cb887123262c3250fc17714230aac3b583d09087103450893271086287c514d2f316b20f6c5fc4a1f881a4c9c5888843881a103c4218a29081e2bc4512931d143d210e508840d10862a5c6448135096e2f9455d8c150e63027c3984a97881a284442192f3096e2a5c57887710e9e22c44238aa3263a2fa2551cbe3156e027c276846717a52a5e1ed8aa326564a0a421d19b096e2a945998a9719122d0c5a4846d013e187c276931910852a965788b22942328445fa840d264e28442068aa495f7014405a4aa5954a2cec3a88afb15c12a965528ab30e962bee9948bf0954b1d2c5788771165e2ce431092f50f2d28462078aa5145210342078aa514221a0c3b8874f096e281c35f88a1110a28bc9918a269423103455284b7081e28443b88a1f15f62892508c40f140d28365068a1115f711b435e874f11621e5c93d884710e213b41888d22954b1034993840d21464cc497684b7154a322409a874f096e2be464a809f0e6233943b788b1108e4bdc27647318e9e0994236873109da0e7c422873311412a96644874f154a2f9404f8c290ede22c442384ed08da3052552cc89026a1d3c56a8aeb15f611b43b788b107b6214c552857d0ab645f2998c74f096e2d3c5998a970d96027c458884709da119c59550a3881a4c9c851532f8ee22b6464c8c910d7e4c0645088852645428e980840d21454cb60da85d295472bc43a78aa2a1472bc498a877126562f8c04f90a3036a437a995c74f26530994975532197d6027c276846d18352a8e5519321153d4c563a78af115624c8455b4af18d764c5256dc74f15e22b6c35d932188da4c82980c40d26024c9e987932509a94c3e018801f261d4c9607180d125321a241b753238c461b6c3504a938d7e1af454953218c421dc498d531f813e13b2598cb31152a027c458884709da119c5945301a6022c8e58b8b23263b11b431087710e9e4c6e3cb931990e24862591c77126022c5c3a7879710e2464c59152f590e24bd298bc8711a45322664486c90d8e2b52644caeb0d96322298ac6bf0d7a2b4a989c09f262322c442384eca61f118422986510d120a1a986c4830ca14c2e5fc92cb1621201e403839ea61328b494ad29514154c1e58f85a716294c1635e86bb17c54c0e1f28a6ca6031af435d8b30a5ff118431b52fd87be295297dc3e514cd4a6628c9298a5f315cc0e485d2a5ef119c62d52f5a3162c92404c51909a91cc6404880b10a61ddc398857ca5e710c4978c7650f1d4bbe1c790f4a5db116429084d4a5d71dc431086bb25d33a9c32052e7869a1c828d1c7710c421aec8d152e589e214642c085670aca136a931d2630b414b8e3b18748a583033c06892c0a5c31d9c34052df8a32184a96ec3e713694b6e26d85190a014a269448a249f9b)))) (q (q (ReplayFast.packedGroup 6 0x480a9a1cb9b083a2d9a95ec3d1273a0f32927d24f257a4d0c653539d868a085c22052fda5fa2c52967cb21259e30ba9c9c76b0ade0e4c3a44ca99cd600cc09f858298af4e4c62b8ca8a73705dc85385a10ada12829ccc177079545f68be93978ed61d1c1e6508f938230bc1f38b2097df1d448474b7d97de2df29cacb2721472f6c5fc85a5181d2c9e8518b26a72731cc66285a519b94e46617938f97ba16ac5fd41ed80c607b20adc0570906056c1c38454a71b2c7c53b83e3137d0f765b38a7707ba26fa9c5cb93083a2d629c4c17f218908be08e811f0e9108a61178228a70f0834220530383a607c296dc3e725b54bf69818c0ea5df091c7894d0d9a1a1c5a96fc06701b211041e550818be605fc2d14ac593ba4bbc58f49dda5be4bf24c3c57109a9130e27e908109863a924c2c9870b5616bc4c24987958a16dc4c349c993ba16ac2d789c893bb31042db89dca70b2fb49c1c5ab179d4e062358b30a6ff157499752b18b3e40d42cc4c598c42462a514cc5914524ac29bec0cf019a110a9bdc26504c6294a9bcc6210d414dde93b8b1aa6df11b49b753758be2466a9b9c23122994dc61308ea8a65f4cbc455536f88d630e29b5c46d26d54db621986f30f194dae2358c30845708ac3c552d98d9e4b629b4c54b0a860392941d283162d4d9e3b38749246b18bc91a536588e6161a9b1c5630b0e0164242803105114d8639c85c2a6bf04b49ae4cd999b22c7a9aec4630b114d6e137827b00654d6659083db16d14d5e3b58ee2a6ab1b4496c50f58ada43d29a9c6c90d762be2964d2c916254bae300878aa5b31b243a6888711564bac449887f0e2a0c349a5516ba5b24d2a73bc0f90e220cb473b4c898e9a1dc46444891a2d622429a8c87122194d3e2ed8780a69b1cb42e140dd81ba1ae435f86bb15d94a4e949934b8c421a8a598c77116613a8e45086211d451a962be86a523214c5e13290e289d712e42754c89a62e1e5a578caf119114d263a692eaa68f16742cf85270c094d1629a84eaa68716cc622534181c2154a99fc56d1cf94cf61ef8998a6771d843c653398ada4b8a99bc3550e294cce2b68748a65f215c2e1532b897245ea994c65d10ee2242993c76f0ee233d2992c52309a94c863b88886a41705dc905531d803a00c424153198b1a1d22879c62521e528fe3b88a3ea49f493c95e53158b4e16ac2d789c4a5fb4bf458053078c5609c432852f79d7a1662927c5a90b5a3152654cca90b62311a5f7cb810b4a2dc259bc1a11d192c9e97b8bee964b2c945968b410b4a2cea592cb27249e2c92593cb270b562cda5bbcb770b562db297cd24717b54bce96f92ef96ce0f5c53b52df87ca0f6c52c52db87ca25f295ec9f1139616944f052b199b2264293cc3e514d1457e04a809b0192035c8af523780ce01940d74b878eaa1d643ab8b86932716c44c94e5d8c461b3c3514e0f8ac64b8a670cce11cba183c7074ce18c1618247064397872a0e5c0194cd998b22d9c1ec89be999f4b6c27f4c938e8e1cfc21883ce9907114c26a4c0b8da234c256ac3db15a92d361ca862b0e9107160e286bd0d7e1ae456b4a0d941a1afc35c8afc96572cac35e86bf15b12cae57c86cb19292bde3158625238d2bae369871295cf303c1ed8b5c95ab0f9c4cf4a958da21a84395877e947f1dbc3b98cce941b33c43628af8940b1d8491b44ed84ca3aa20e2c1c519261b2c57b41c58d861b1456a40dd81ba1b143608aea81bb33843648af6804b00945028a0d184e302c2d88bd6804b03740e285650ba62c8c01241c5941a2c6c5069279081a283461384b701ba28342b281c50ba606d45958751152a322427692ed0b6a4af2276ccd9190628fc573876f09d92cae50680dd038a24fc26492f90136302c958847b00660e5496f8b4d0b622caa96fc93f0aca026c868815503064b7c3b39236a5bf436495e8c26a563436c06e526988f216028d5c36505cd2cc6753919095cb28bc11089c0952f1cdc1cf4a0d941a2c7c5728a0d081a2cc460c875107e22a5a7e6c7691f0318c43a44e79809e03fc0564b498e861cfc5a44c5987b60f9c4cc4be3871e465a5a4c2af0d0128162068a04941b0374506874b0ee21aec3cb88710c42158c84f8580941b2b942068a051662301c2d88bd2940b281430b92df1419283e4028871073e283c3224ae595ca03745a4847921b52d2654a8ae5881a2b9458f8b490ea24ca455f4b4995ca30625a3c3e7136d2cf63b3874895cb103406e8b3d15c92d0e152863104b52cf65978b3d0e9615943b8879710e216042319190967b2f4c2d88b23180d2cbe35d8b4695cb037456dc5650b024344549c453235513b6458809f0fa6211c2764a2987c22c02012d2df09aa00c4012801f1f9913b627681e1141f118c096858691071da491b4881910621ec32e48438aca0164398c0550b0d037606e8bf501ba1cc45148843141e2a4c06e8731108612dc44086bb17da2fec5fc8bef0bba15e45f980dd07ca1a1c5344abb871e1022440c0dd17e11cc606e8b108af34c8c440889a81bb15e499988430e62037254bd3291d35037606e8843141d2a56206932689af09941318a4a81bb4c1c421857909ae2a54979874f096e0374366931881bb136c22980dd01361e44219843501ca153439080ff0a01135e421857909ae2a563b190408af315e4549c8430e63) (ReplayFast.packedGroup 6 0x3cac8314ddd83f23772a4bc2cd00e152563ed8226a9270334070855499071464641548b8036522aa48c38507ed523e10a81ca9def0cb477b90e68fe3091418687f0a91b36046bd80a51afd522e01784849e8b07dc7a2548983ee06247a2cf4502c9521e193835e9be70ecc6f954859fb6006c7ac548384a20d0c1594081823202040c05481820a51fe19e83769d73012475c547da112124ca3dc00d00263ce2572cae5182151e690f913f0ca140662549018a8ef145c372463b8d3618eaa3ac5ed0ba551ce1a582b8a8e32d5c1ed8b0ea8df05dc0d8546d8a0a14f2a35c05905194f961c393e5278951a62d58ac2a8cf1d5c36d877c88c31d0c2e985d708c24c92a32c7630f1617eca31c52309a551863a387410b39225629a84690e26225490c545f8ede36caa2ec5010aae131c27f545b8dd61ac2a2cc4d10ba14bde75292f6a8af01645d04ea38e9a3a8a92cc32924b13cbe104809702163cbaa2ac20903953ede07c8fb69f2301747c854539dca0adaa28c6711d110a1e143840b1d91513e16a82490565513628991d2a897141c8e947af820e019410d87aea89302641a180e4a88f14342268490a88b0c1418082590d5d510e0909214a4eb1aac93a40af8202146427980af003e134aa20c6270d6150fe37486b09f1b03c403a463b8c763e32446c6c3111950f606c80cb00ce019411d81b0922b251c482876b122950ee46b83e7120950e628a82431ea150de25b86ae9c670dfc1fb4df3876238ca6f5c06b00d2019c6f98deb0cae37ba48ac93307b616c448a543580d2019ca19c7450e7a0f42a18c76923c550be9038650a85b0d1ca15d13723a91e6e121879b20e5439e19690e6885707fc21553798d764de29a5c6bb2695464635d9190976f1dbc5db4bc58ede2f1296bc75125ad473622f91cc8b7f1dcc2df40c783f6031a7a3c3391e8d34960308d249e47017c791507583f241d2830c34120c108960778224a3f7017c8fd5429875e41ca7a8c6571ea2473aa13c4b1007a01ca8ecc7e90f5201c400282989bab061c8ec84ab1d5e229c00880031ba950960478d18a84717c430b542180ae3b0c0ab47018ec21c043c6541f80ae120aa0ec07f01c91bc60858f5684671bc4119541b8682445aa0cc5ed0c2d4ae62f58ca5a57231042d88ca4a82f505c67886c31929505e35c86bd192d50562ee888ea8271ac47398680a823025404d84fea81f025c04d85d6a81b436482284f8a81705f4a04c59f277a1672a03c3e7163150169d193aca2df025c04d80d31faa45baa01c16f07a150064a593ff87b6244a9fec73f0e8204aa058c689016133665738b1492b328a466c48dd92b216c42da88dc92b323942db8958a7f71d1439e83cea7f30a9c22053f7846206ca9fac67b0e914fce3118c20a7e3086c220538da70e06a25bec45127452a1e5438b7ca61b18ac9865333871e4d5a0a1c76b266502c620980b102864fc476d938ca7e34fa497e840f25b64fbe0a382310c2a07c42e68582a7d316c49f441438826050a99ed33d14b20f844be533d87d24cf20a1c0b1158a4e5420793ed271a08c430d86150a9e08c42f581770be606c40a18084a7db4ecc9f5c5ab27d32c341f28a64a7cf0a1c9f2c24926ad4f8e37693d50e414f8637686b0a7bf17ac86f4bc58eea1dc45e24bb78ee61dd45db53dd8dce1ac2951c76725452e8604d8ba0a7b74e8c8ca53d98e3213f29ebc0c901aa0dba8cac56b23294f3e07193cea7ab0cec1a086b0a7a70cec1805341819a4d029e8cb5507c226b27b7c0df1edd4c0e9d7833f06dd050e00d814326054f3e068836ea79b092c18353cb842204840c050858aa61c825d5c02d21092e862298032973f2e7c5d085ab17552e7e2d38b9ea61b0074018930ca793059c004886c9f7f1a7c1774b7788be134a058c4131f7e4f040a38fbf01621622543cb770b622a1a99fce4f21af4eb499f4fbf88264e5420a8fbf21ae4be49c685ab2765435e118861b0366050c86b53c7861a2aba948c7512521435e2a490d6a78b05dc9ab90c127870d2415a53c1a71a4b6e96d899107d229529dfc34d0e194ef629384a083df07bc57f4e4f870e4652726c4d1215d35861f9897a96db358472684a71c9d02c620780b0950f2dac5b685a716e12a065408a870a662a0a058c68301614eee3b493a30e914ee695e87488163104c058513d88a2471a7d1c451257902c6058830b227a014c07e80b106163e8c30d513da27a2b129dbd39f14b14eae82c81a8a27b1924058830b00a602549ca847908ee44f406593aaa76b1c3439053b3a4f22c425cfc5b1173d4ec61e881250e914ebe06780cd088107be67a82eb179102c620a805303de03fc058836f067a0cec06d8475012a19243278413158a4e8c12d8033275b1dac95150d58d6a1bb418041ef882a014c04a864903de435422984f5227a032c2098ac527574e8c8cb52bd87160e3401941ef8c9e192420a8fa300a64af485a81ef01fa186a0f7c0531f7e07bc07e81b327494e8e1c893a2a5bf01a406d92dea57b4af420a8fa3227a4ea69d387209f47014c7d1417182e206a29d3c0cf01a21c3295ec649082a42bc35a86ed22860c0412b8413158a1dac95e53a5930a493a9d1c39300654e8628e8552a73f10745304c3b86960ad24e1d39f138616d461d539f8b5e169c4e2539d8efa1d6c610520380c2)) (q (ReplayFast.packedGroup 6 0x3454aa78fdf1b15553e16284a92a9a1ffc873554d8cae145479f87e70926004c8e7554b81f20cdc1639549895622e2641c4f11905529615f830d113d510e10d851d00ca041c87e834d0f121efc04d871920394c4628685071b12362c04d87aea0bb173c75e4ec186523ce48eb82471af63b046bf5049840e07fc6c685cf1aed3e866ba91051f413e4e0f981f703ea3e4a425c4dd03e6212c6c181ff04063e4e6bb8d750b9e510c73bc121081e074a425c523016e03040f987891d424efc220870f0d2a1aac1f8853d1afe412442546e1889a36242248d8500220034223832d0e2203e428380630f7a1ee43dd8f93109e20a43e787f709ba150430393110dbe1b8432986570ef235f4aa48d8d294a489c2dd8d7720ba07046bd83f121de35fc739914306160af473b554981f21c443048540aa8f0b346bd5311889a112467c8cfb0d7a4c42aa2cd811f070cb407c82bd095622e46be871105ae35ec01d8f8300e9550e1968711057a03e416e82e31afa35ec32b91d10fce1ffc1af448f842e123c0c0801b095212b46c58e811a29123e047821700ce12b468a81a51af212a425281f51b1636140838fdf1dd2147481590fd1af60af416e8d811afe0c346be832901ea1ff43f1848f0ff5550616f953f858235ea444c3390a1612842c986531b1a1dec10386e32242219c44443bf820606947bf80830036007c7ed90bf0b2636342c790b92a7e0efc6c2849f0a3613ec2718d8b095e30d2a9fc5931b1a163c29083bf93ae3e3c847877b1b060efc336553d8cae112428a84989f33164c9378d8d0aae145c3bd82071f314c561fd84151d91199e28580f305a21c4481b80788cc3199c330524f9dd247d2820c0e50466410428e872089cf1dc427349d7a49e270e4e193150b6e16c44eb54c78b62531a560cac10cfa0d2c29490d9094200c422e82bb0d6a10e438649af935e2c3c1f38be8aa5f16bc2da8ca0958319f486c952e95532a6c554841d158154ee2c585911dc9064e0cf8192aa73067c69b5537a68630ba7a6d3431bcb4e2c2d38b5d083a2e5a32fc61f0cbd36560778f4c9b233644188830d1b2936466c8830f1bc954d65fc8a2d026a2c7aa99cab3156a169c55f55318b2e1d226ecd3a321812ece0bf876b0b39139e3b987751765138e26f8dd909c6362a26fc4e709be36227fbc0f31fee51b2a97c67d069614a4a62870d0d6a1d1412a82bb02fe430266fc18702d502860508cdeaa5b07dc0b5552b8a0e183c2548540aa53007c25055278bea4102a92c51710d9548e027815caa43137ca36869f109620f425e551f80ae0572a36c4df28d954760268084aa37145c78f5519906647ec0088490aa2f181469480e4aa2b049c0e5551384ca2b02a88ca5509ae29baa87c75123012b0e3638ac2aa1b12048e2c48708a613f28d1c3b1133123fe2b18b3c91d723ac47f4da981a6032411d4d979aaa1d0ca0748eb91d62504497892b12322486175809b012a026404b809f1b52365c25c81bb124145be23c94109b8f236c1f389089b8b104c11b4d2981ae45ba68fc095012e07c404c8d1f1a5136f63a691a29b3f026c04c91c49b3b40743594d1f8132367c6e38dbd030e232a68ecd9d1b89346e68e950d1a360c3468f550d861e0c4469f550b81aa034c21d502f819240baa84c099012e10c455d550787e624626aac09b01321ad26a3cd470d3e3552a82c0d30136025c7ea4d1d9a3a34f418a8d56aa0715ac2ec5501a1b2411427e520788f2481c85a4f818ec23e02a7fc02f0ae228ae2eb948f0ba1289e5158a2f223a289aa7ec09901361ec2141c47f050553ee2fd8fee912f1d2c44b54f988da4642a7bc3b31e8953d610690c0a9e74efc3904f839f060d7aa78c24305860a6a279c4f3020214642aa5335873a4cd43cb508389ee420aa77c2bb05cd3bd630f8ef4a9db08b42f9861496631aec59854eb8c024102a70c54f29c153a6657928f19a553962d594e4a9cf313c9478c3ca9cb16c46504ca38d9a34c24edcca30b6a276aa71c5a70b5e27aa099ca3b0266284aa70c2350c353bde07c8ef6a9bf1da41ea54dd8eba1dbc20e8db2a9b718b435854d98c5a535e37a86b0a9ab14d438b54d384c247e2a68c45f0b96136aa67c22f006553362b285832993175c91c85d0a98f531c2d594c8a00b007480254cb809e02d2a64c58113ad5016a028032a83714aca0d54c78b56158c4eb54c58ec6180c3c754c38ad62ddaa60d497059a526aa5fc563105b1dac0bb859e88e3112c25e882d08e152f62b190a6a97742ec02b8580a97310741c283f4a7bb05dc0d7534d86da0ad4935c62d27b9469638d92509bf3152427c4da38dce41da54ac3af11811bc604c83470de1230619a829c9173145493547258e061c1c295878e8e470d1c18446a18ee21ae439188850d422a5439288b88e47230445087230efd215e2ee8e6f10ae4d343be45c78ee2171a6cdd1a50c2507763a7888683af07740ed81d71b4507766cd81dd1bf137166e28d86a96f370c0ec8dca9b8b37340ec8dc4a96b36146be8d87296714541218449094a3d424b4c9691206099448554b18d3e256aa4bc03b292d52be16391d8891f018c247886ca95b00b40aa54ab80561212a54c6f905f61ac2a53d1370601529629191bea94719ac15a54a190060d62a4fc30f064e0d62a4ed1371d91526e7c18358a933) (q (ReplayFast.packedGroup 6 0x7f402f871101f24a7429f85b328494ae614f87c723694a76388929c8dbb363c28a85170a22361c6c68d8929b63af485d85eb0bf6315c36e92b918d6335c2d28cbcaaf71c3c38885571b1555e60fb81f92aef35d41e18d82aae7091419782c3053155c60868d8b0a0e142476a8d869e0b3c1403a53ad820a345401d81091af204346c580e7019e07dc0c393ad1afa55c4a4382b505760af41d5807119bf3c1c66f557181ce041468a81091af24eb46be818703ee00ec06795731b0e55c415a82bb057a0eac03895758f461f040b55573821235e40828d15021a362c0738dd4aae300c406884a0a90f141c2848d872a7636329d6c1f7065e36aa9a6c183030e4a860c08d749f630c9c1868fb11ecd41be102820103f635d46bb8d7920de3d6468a51c1869200b409391c10e924eb43b382baa3830444017802d02c2025c1a480690cea0ad415d82bd075655c46bf957302d21f24401903d25421efc75091c101ce1c3c9a694871b0155ce0c88d74aae3084c1de834904a2101418486a9232a4eb40e9556f8f8255b41d583c3031e35d2ab6c66b1cd155ae8da8d749dab164c6c647b3880a1734035821b0a4e43f407387b31b02041468a8ed5258336ac6be4ed59ce60d9ca4191430ed20ef433b87488f6710142e68527043643f43d98d890b9e4b042c881d30d5a3b523d9d56b080a1734293821b0f6643f293fc69506111ece02f84050132062c3d981d5223e49fc1bc801b005e18b49dd556b80be43649de8d89005e447c0c581d50f6555a66c284fb220e29ee2578a7aa4b70cdcab48fdf24b635eaab4c7e91d5e0ecc0b55567801e0a62a9fc2bd020e404ca9f5565809654fa9e4c84d10923cac9e45563857a3a540428d7b003e55841608d7caac319c487684a0a3d712ac8f586530e361c2aa59c065020a0392213c77907560fc421884271b0552061f88fe183aa072a787c1f901220cc43dc8f0f104a07547f084231aee0fc40e5546d8d564752922c09106623d0a7d7c329065e36047d78d7ea1f3115487c501980d2525c0388d7b006a092401e803308aa361273bc4a901ee113403185050126019480c8d811f6e48bc41f884d1e8607cc0fc81fb03ee07d46c18d8d1aea35dca9580970a0a1c3c3888d8f0f7e43c434a84c10b7639dc95a501981ee14148159107248a4062988c3c31af94916426922f9e7e511a7dbc325064e0ca41968d7f1afa363c12882dd29450afe15f82430652141c03180f901a214ac2928d8d1b12024c7db8d7903f618344368f430fae3cfca2384a31b0a486c8fec183044d3ede049850700c612a4a2388371e7e3c0c7a18297040a08041d58d7520de35da7acc4a91b0203e4166803b00ea1e8c4178f591afa552c7db4f598952360407c82cd007601d43d588030f4620bc7ac86531ed63ede6c78f838a4a511c6c44f6b9b020b3407c832d2a8a1c448a1835d061a35fa7accf951b1214948ee8d8e8ab343a406880310ce2128214ec2cb05390fb628993111b190a7614e8d7d032215641f6832501720304062832706560cb40b58d7f1b06363c75782510f52525c68a8f591b1612a4a2384971b12194c355852505764efc21892808ab320d441c8eaf0f5a54b40b4816b1af2000c05b807109be34521f6c29d1afa06441f68d1501e212b4a4b87a30f8205a40b58011018612421f6c19107da141c25480f90922003479684df1af10fb603481911b163d6406185150a1a144c0b58d8f1b1236343e4834b01364c444138803102641f46c18d7908523c9c7b583ed0eaa1b142ac4f59a3a61ebe6c282dd1dd10a760c8832907660a74121924d1b1e49143f487ed1e323abc41c87a3236a05a40b58d770022000c05b8203040a025c24880711b0636342548d15069a1ebc6c54dcf89be35f4081951d1b0a0ca40c882c50766373c6bd8fdf1b16512c41a88371d5e3c0c0b4800f052d373e1d981910486493492287ed1072474a26fc23d1b1e040c032848d069619ac16e82b50572007401483911e2e3d642d087bf216108f6366823d1aea3e0c6c08dcf03060a746be82dd0d9a08f46ba8f831b02373c0c1829d1afa1454081951d1b0a12948e988351e7e3abc42684df07560ec46c183491ddd137e032816902d6044c0f98203040a025c6c18d8d06921ebc0728d8b0a46137c7db429d865a1454aa8865707660a743f487ed1d5e20e48fe81689f0714548158d85094a474c41a88371e7e3abc781884d1f06060c9178d7d066e195c1d9829f001e05a2917d02b1b0a0b94081922f07561fe2917c103236a05ac6bb81f3016e081404b8fa51b1a148c28e94811b12362c387946c9f070b949174dcf8206373c7408f171f06362a6e7c103243636140258d7b1b9e35f416e80889e7b1a548778d7e9b9f0afca59423d9b1e040c0d2921b1b0a08f46c58fdf1d0235ec044801b05ca0b747ed8d811afa373c1d5953d1e7a493211ec1a5047a477e8ef8d80aabf3e946be9541296908f66c785150206069490d8d85089212a42488f3f109a082c38880f9047955761728d80aab703cc03a55438656360a8f0c24923c13e0eaa18f831a2947762558515092d3bbe8ee80848ff30b64777808485df0ccc17787f90dbd556629194d09edf0c647b755579d8e10349405555889654746c251ff812247faaa9c091012635fc6c4851921f9554615f82c71af6) (ReplayFast.packedGroup 6 0x35d410b82110432082c6c18d771b1a35e419c877b011e03bc70187b50f76361479288690dc61c3c7b782b3290609046bf82ed06160d541b98d809edf036406982af059e0f040bc90f91af501be3358d8f0ce2361c28a8d1500de345406f82b304922952037cd871b1e194c0f983ab02d61f2c41c8497093201bc00680111e460cb41998d811ede35fa89ac0df2945358668a81f3049235ec01d92b91ac2360c1068217042635e46ba811301de01c478381669ac3345412492b904a235fc1298419226a35e41048d770812358289ac2511afe345412492b91af600ec07780710f56200c9299134a57335ec1669135a26a3602914c0df257205cc91452b9819a037c78b801d29454a76105819d1af1483ea2685e72367219c41a51a3833235e41059104a31335d410581991af13d1e7a38d809e9f1e8c3e090629e530eac06680df0566520c15c82491afe35ec048833323123d3c7948d14a3130ec46c15135819a037c7b9510f83e60ce428a90e9a3f63cb4048800d1afe126432991429fb73d6c6bb4fcb862e0dca7e0c21f02c2360c0d491a2822f045c04781f307623c8a7a7c20d043635e4a8d8d8c9e530a948744dcf810a3452214c3331b1e0c9c6c0866b275909a621482691b1510a68158d8507920f0490f874901f235e41e18d832af20eac07b8dcf0ce210a42518d869b9f0b6419e8fc1056910a632986710cd6361c6c780630a0e112419c8493106a3cfc4128f430852108c047877b07e235dc2e68d8c9b5b44fc52ac2cf1af510960848fca853b0af429682dd05b60b5c3358d151b0235ec01d8a551b0e12acaad87a30f563d4c41088031eb234546d68d8106961c2c38387790d2a43bc6bf8e6907560a746ba83c31b060cac212835907e20c2c739429d853a360252ac03b0cd614b42948e8914aa361434a84b12ab61e8c7a9882b21de35fc9288d8909c6141422584bc94b70b6c6c04a55869614a438347f985ba55823d7c2e51f0d137e1a4810701f235e40fb8ee9010a361400e8449056a194c907816a89770ec412182c1066a0a5c3f487e71d5e3d0c0048164847b1ebc08383b101f235e420c825d03ee0584231823d21724fec16e82691b020cac3288d8105962954479825d00c65444537826506463ca48a1851507db19ac6c7426985ba0cf47c3423d8ff2360416582dd14b106961d88d7481f3040c0d28d87047a09a46c78d8301f2360417282bf86823dca0d2c103034a35f416e9561003e02120d2c1031d2a35ec25d8d83057e0af41d794290fd23abc26f8d8f2466007c04181a507d9137e0818e951af60afc15e84bb1b0650a43f48eaf075e137c1f6c3ed1ae9137e0818e951af60afc15e84bb1b0650a43f387ff05ca36048738d8b0a361fa443381a50106007c7cc43ed9b060644101816a857f12ec6c1828f0206547404480851b0a060c0d2801f2aca35d41e59233076e080c6c78a5b095e496c6c540f9847a137c6c78d7d01f20afc28985071b1a362c38c8e98857f040ca8e8d8509be35f47db91d31b9e20dc6ba8f03221d09a611e8d8f1e9e35f41f682e305ca35ec6c082690a3e0afc6c543ed847a363c1a683ed1e9e35f4081951d1b0a474c41b8f031fb636041948dcf1aea443ea4281a50756443c807d24d1af53f6e1a68f729e9f040c7a78f6785ba02127a7c2dd003a0d2415a86710cd6361c11e8d8e949f3d3c0b544bb897609a2431d0d91b111bc682684a08bbf12842288d84877f19a46c7435ba466363a07cc1031d2a35ec15e94290fce1ffc3f48eaf0fca3c941728d81075e0cd411e8d8f01f235fc1ad8209041655ac6bb435b868e026408180650de2362c15f80e481f308f40818e951af633e467d830d21de0d6c1ac86b901f23ff2134c1031d2a35ec121828f00ca08348c48d7f065e09a415e82e51b023f6c18682970fca1fa47928eaf1ece0fc41df8d87047a363c1a680e5012e0064a858d77010605dcab543bf80ca040c8c48d7f1d2a35ec13482e51b020cbc12182bd051e08347ed82970fca3c948778695201e363c34f8d8921b2116475e8685077e01348688486877f3af42b590d90ca611646c783bf1aea4ae46bb905d0b3509a60328103231235fc1978e951af6090c044951d010a06946c28019006a35d488d83b3058236041918297061a1f9452687df04d242fc2358a4e897712ec6be82dd0ce243b225dc5211b12146c6c585270a060194081820d201e363c25d8d81115a40ac17295652ad112ee19b81031d2a35ec121828f00c236240498d8d1b160b1407c8711226a36148838fdb052e1f943f687e7107a213c7a184bb0bbe218a89acd7b04860a3c081921b034a3f6c6ba82971e0646ca807c34d246614a401580e49fb70eac0818d7d076635d47ed81a5201d14fe1f981c0837f363c388850b01f2194c19280e30a7e35d402f820323ca35f41a186771afe44d443486df0dc61a7c3bd8d891b1a06fc87d51e58406017c1db915d1e863d2c3f3800f053d4576004800b23c922261a4954f1af914fe24e8888837f127417486dd1b1e194c0488325019e164c2f585cf1aea35dc02f81fd253a36040df93a1264a362c34a871101f245720dfc6530b9e35dc94e8d8103fa044c86885bb01220c9426e853f1b16275c0c1921302ce35e43e187cd037e0754811529d864a0cf419f8d7d1b06091c1db92b88a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x83468a8d75254e360a07bc0f301ee09a2129c65304a6345407c8d790412361c08b8d8b00de35f407080cd0942436400f845108b6362427d80830126441c0c181751aea34946c18213043635dc2ec8d8d0b7a30c2129c6530412361c0378d7d03e6038412984a121b211446c48d85012600f41648f9084a701bc6be8335052a0a446c18f471ede094a2dcc2c90f29082608b8d8b041235d41058d790432363430686190b7212a40ba89c48b73082494e8d748413045c6c5850700de35f42dc8d7901f208241068d151aee360c07988b68b73045c6c584a90a0e01bc6be806103e633ec07b860f031634643e58f2b1072213c42a8491225a14eca9585b9001a1b0c7a18329112d34660c5806f1afa54b46b08f288f5f0b7c6bd4373a92a1fa208bc1171a2a03e46bc806f1afa1ebc6c0832901ea0dca3d7c0df0f5d0dce08b8d151fbe35ec07c8d7900de35f41b981891aea085c10882191f0a360c6bb8d8d0fce023c7ed912286e701bc6be8f0d1b1a3f6c68c808f001235dc10882131aea360c1b983b7201d3c3678682191ae93c3610a8d770436360c0378d7d076e3c34807c7c7201d3f6e2898fdb1b0d403e0378d7d022e34547ef900e9a33045c68a8fdf1af601bc6be806103e61ee43dd8eaf1e063e1468c8d749f0b01bc6be82171b060ebc9264d19822e34547ef8d7b00de35f403081f306e6044c10984bb1b050dce0378d7d03e640c208bc06f1afa045c6c1821704263d1c6ba8d7706e63abc8064373822e360c10d8d8d1e8e084c1068d7901de0dcc6c38fdb1aee023c0378d7d00c207cc3d48f851af634643dc4fdb8a2e143c793cd8f1e4e362268cc06f1afa037c19783291fb50dce08b8d83042635dc047820d1af203bc10d8d8d042e35d40898f4700de35f40f980df0a2648349018d191d5e360419787a91afe3e147bc8d7a822f01bc6be81f301c2033419a83731aea084410c820b1aee36346bc808f01de409408b8d810e3e43ac3eb82270c0e155a875c06f1afa01840f9912510da362428b85131b1e361c793c4592465045e81283731aea082c6bc80ef042235dc04782191b1a01bc6be81f301c203341638117044e181c2ab806f1afa0cd403081f30e1e1c647938d8f2a4a1fea08bd02506e635d41058d7901de08446bb808f043236340378d7d066a01840f987d70fb621b48ec85130ca6045c6c35025a3120dce8d1806f1afa0edc19a81f3204a0dcc6bc80ef1b5540960378d7d0f923c0c164806f1afa0edc0f980df23e241cc77d80f11af63f6e6bf8d811ef30c5c7bc4f6f9e0e01e27a3c20d042e35e40c38d749e530edc6c1483b8612136c1f89024822f143c431406f80de045c6bc80f90416441468a4117822e08f40cc806f822e01bc52d47fd81c203342ab406f80de156607a80f104d335e407c8d1480df045c03787ff0f4e156411ec2dd1a2901be11e87fd0f82045c0378d611b060cac1ac82d706160cac68a87fd1076208413481f301be35ec0bc830d076235fc6ba82511cd20c0c10c86530cd61a546c68d8f0ef651da6b0c1f3042e084c6ba811302cd1ff63d18559047a345238ec327061a1ff22acc11705b60b5c6c08d7b01e2525a134c11705ae045c6bd826914b5137e6c28e8b1b0d0dce10582091aea3c6c6bb4269847a345401d83ab00de07cc07880710f4620843e0825302f2360a129c20d042e084c6bc8fdb1ae905e6078832b2982108c185830d02f108f616e811682f335fc1f88e72822f045c0bc8d1504d205cc066808882f3045c1058d79033205e408b820b1af203bc02e82191b1a08446bb82171b0601bc0f980cd01be01c43d187ab0f4e3d4c401823d0566520c12082491afe35ec929924505da360428b850906160dcc6c7871d1b1508f608b806f02e625f20bcc11701be0364069803b007a35ec6c28249056a0acc3b483c102f243e208bc06f1aea094c6c7823d1e52045a11ec0cd09be09a41298d8f1aea033406f85591b0e08f432990ea8ab3037c2ac818f8ce20ad208bcd7500de07cc06f8d152346045c077818f1d5e1ea403c8071095a00ec6c389ffa38635ea129c253226925ee0c68d1484a7033400e80851aea34541298d151aea087c0c381ab1ac1094e0c681179af208346c1820f1b1a08246bb80df04a60ad415991350ca60eac6c78f1b0a2e0ce43e4811710d203c47a342539af208346c18209022635dc03780e101be03640698cf919f60904129824904a235ec6bf840907e625ec11489ff03c61f543bb831305da52643f94eef807635ea134c0cd01be3bba037c1f3019a037c15e8f6f1aea085c10c820b1b0636346bc910f00de09a415c92290c16363c28b877b2a3a19c46c2920f1b0d09a615e910f00de3dbc6ba80cd02e63c5c0258d7b059609a46c0510f857a03340c1910f1a2a3c5c0258d7b0596477a887d1891edf0af48878f6f1a2a0634037510f857a033406f82b3003a443c0c18f1723463452887c2bd01be0acc00e80cd010a01ba7b7cf6f0ca60af4066866b0ce2363c6c3823d09bf060c044423d8a2a0334a8e8d85075603e46bc910f1b163f7c6bd84df047a360a887c515089203dc251910f0926360c41a821304363abc08992731b193dbe15e80cd01be43aa371c5151b1d01be06f8d1500de44cc52a406f9a2a01740f980cd01be194c33586710cde363c6c3851500de) (ReplayFast.packedGroup 6 0x41dc7b3c2db05693cb61968d811e1a0c940168f2d05b60aca7abc02d1eda1a9c9c94f478ce20aea796cdad066635fc35693929e1710146bb4eb18042009c0838fbc9b5b3c346d68d8f066635fc94083391e1536b67868325022200b4796851f0a5214ac2928d8b1b0e36346c48f4705760eac2548dad1aea49cc75894469b5b00b478683251e8e0aec09283c90786360ca168dac9e8f19ac7864f2d9e1a0c940108027005a01bc0728f2d061235fc1938d810cd63d06383836d05693cb60138325004201bc0728f0d005e006c01683970ade19d415d8707056a1c341b684312a86360233ac67527e93ca62068ec708113c366be8335065e360c6bf83fb1afa01bc19283351b060cbc6bf83371b1e00b418486a9272610ea785c3fb1b053bfe19b8d8f00de147c7d74c518a4a1a9c8934c4ba4a235fa3ced53b1b1a09541288031003a12846c78d7f0666024407b80d10a42362435b869f0bc63d9c68a45e38c12142c02e84b518a23e3c82d8c6718da312c2a085e30f393a4634f8d7e96930e445a48fcc9d03017c03093111ae9109e28585150a22362c6c38d89013622a2089cd7901ce36040c381f707560d2c03782d11e66209c213811302ca3abc3d494971af619ac8994113830e07dc088800302263f847854dad866235fa6b0c3c31fce4df46c687790a1207ec692c60d0bcd0b6610187a700be03dc9228d7f0f4620bc004801110da0cd41958d7d1b020b6468a8d2505b6450a692c6530cfa228c6c342d985b219ac8a14cdf8406061c6188cdf1a3303dc25a80729863080c02f80f70002001c001803b02ca35ec3e58f2b227e20e432988a31b0e19f46c78a958a160ce47a14a4d81ee0b244e2c19f2005254619d8f7891830b1c7c648b79afa090c6c391cf0fda1f9c41c8515066e195c0c180612a7a126424b8d85001a013445b8d8d03f212a46c548b781f235e40fd8f4301ce03d4aae8084912f0b947ef871f249d21561a08f568f6703bc0cd80728aaf03e468a8d7d059235f432980f91a2a12b428a819f0a5e2a548e887e31b0635ec6bf833f1ef114be3f68f1910721e8c249800700ed116e25580f70a2a0ccc22d8207040a07ec6c18d751af20cfc29786530aad14be19f84ab01ee145429785578aae0af445c82db1af9155e08480f706ee1c3c3048e91092d14be32b8d7d05b60f0c3db445b895603dc28a80630666024443687a308b614bc32b8d7d227e35ec01d8dad00e914be04883330a2a018c07b87bd107212ac24b445b80c603dc3de883909560dce329849685bf03dc03180f9205635e46c281fb09463d0214dd143056a35fc120829586663efa134c0cf0a461aac9d394d10f0650aa0fcc1070a3a08446c3806500de3f7c6bd81f91b020b94815902f1b0a03947d28449094a0d046be8d8f2a7e50e20fccfdf1af6041c28e82111b0e03e46bc80f51f6e09a477482bd05ba35f414a8d8f28861c646c1855703f250a43038372852b03e46bc824301ea019403791cf0fd21f9c3ed87ff0e3a0d7c6bf957b21fa181c6c181f9044d09a67ef8d7b020e14741088d8700ca01bc6c284a504d2362404d80e505960a546c794b505ba299214ac3511af60d1c6bf8323278d0a468fd849084d308446c38d85094a3edc07c8d7901ea0d447ef8d7b020e1474032806f059609a4a2482dd1afe0c8c1868a4c84d3361c286809300c603e46bc8d7d296a363ca218d8303f23bfca14421181f2084400f82531d02164c0d64253803e22b46c08fb701f235e407a84591b12024c2288d851b1613ec27185050c1e12bc29d8951109221b40fb85931ae908469de8211043319c46be42118a4e164c6ba858b277a194c07c8d7900ca01bc1088d8b04a603dc33186690cda363c19b942523ca08646bb8d83057a559404b8403024e02149dd81d3019e46f210cd3bd0ca6164c6ba81f70432360c07b91ff284a35fc3d98d7684a708446c5850b06b508661db9243118108462c980bf06b5045e78191ac817f03e46bc8d7503ee496a037c1f300de35f408b8d8b01ee094c1348d1501f235e405f8d8d0432086c10a8d751b0635dc0898335076e023c1088f230a5e3d12108c0bf1b1a08646ba82691a2a03e4104c18b1af102fe1348d15022e362c07b82091b0e01bc6be81f301c20334284821103063dfc0418d7b003e128432980bf23ae477a108c1171b1609a468a80f91af2183428480f700de35f403081f3052235d410b82111b0635dc19a808f1eed0a4608b8d8b0a1209a468a80f91af203dc1048d8700de35f414a82131b060cd41db82910ca643646c480931e590a560378d7d04d2345414a83291b020b7c6bd82431aee045c6c580f91af2183428482091b0e07cc1d9900d05821f243e58f0310d60a6c32990d91b1216f42f242959aee023c08981171b16142407b806f1afa07cc1d98f2284d3094c08b84b51b15094e0378d7d022e362c12985091b1a086c6c182191aea0edc1078d79042a044c07b860f2911094e08b8d8b01ee09a46bc82531b06085c6ba8189043636343068213022601bca7b8d7c84a7045c6c580f704a602fc1348d7900de35f403081f3066a1ee43ed82911aea08646c6860d253a089a148c06f1afa045c6c580f7066a479205fc1171b1603dc0378d7d011e02fc6bb8211042635d48f28d8284d3045c6c580f700de35f40f980f90416)) (q (ReplayFast.packedGroup 6 0x80478a91b6878f0ee46c7823d1afa195c1e343b980de0ed46c183b902fa110a1e3c0f5004e008403780f101ca039c1da8d83047a35f40908d770172044428683c71b1a123c0fa8d7901f243fc25487951a29123e030808f1e421eeca3e83ab1e06123a1e3c061011e080479087b907561f3c22283f1236d0ee6013802100de03c407280e7076a360c11e8d7d00c204846bb808f024a048c05c802f0ef21e143c487491b1a08041e38d890a1e05be2de87b910ce17a207ac0f1024a048c01780f50cda361a07ac02700de03c411e8d7d01ea363caa88d81296610aa07ac02f0242048c09280f1004e008403780e5047a35f43308fbd01ce0ed46c180611aee023c05c816f0e920ee43c48d8d04021ee43de88670fd603d46c483c78d4e40321dcc70b0e360b146c0416f8f0a0f1c22140f5840211342de84c10d2a4efc3bc85e881e30ed46c1823d1afa01840908d77011e02e401380d10a0603c407a816f1b0e0ee46c78f710a5614942df8d8a82df03d415e823d1afa03c40b78d7f0a06034403081211aee023c05c85270a4214a46c68d891b1e08042de87bd0fd63b74aaa842b8592345207ac23d1afa03c40b78d7f0a060ed46c181211aee01bc07a8d870a4e14842948d8d1b12363c100869f1f7103d607a8d8b047a35f4078816f1afe140c03081211aee023c05c842b1b1e14ac29285bf9b1a362410084a9245e3d0a215c2470a0604846bb80b9239e195c3f691ff107208042158d8d089a155e2918d8881eb03c40b78d7f0a0603441da8d83047a35f40908d770172009c28d8f710a3a361c6c78d8d0cae08048ff40f1847a35f40908d77024a03dc5de8d8b1b1e146c28e85191b0e36342ec8d890cae16f407a8d1501e203bc6c08d79095a155c62440f581ee362c07c8d7901ea14fe44b8d80877355446c082c92a8234520b7c503047a35f40908d77017205bc10081f51b1a35e429585270a3a03e46c78d871b16345432b84a90b7105be28180d1076a360c11e8d7d00c204846bb808f01721ee43dd8f430f7a1f3c78188691e7e1fac1dc8d8f02de148428c8d871b16195c2158013239e0af4aa88d810a7e1a547be86de8a7f00b41fd83088857140c254849282df04846bb808f0172140c11e8d7d00c21ee43e787bd0fd60ee46c78f431e7e1eec78180d1076a360c088801b005a3624215830907e246dc6c685270a3a361c6c58657089a3e542498d15091e05bc041442b9b12363c281808f017201843de87eb1e863cfc3dd88690d2a42bc21585bd1b1a149c28e8d871b16195c22686df092614d425e442b8a0600bc00d84c1097e112c26e84851b090ee62818111005a14a429585251b0e36346c485bd236e113479643b5847a35f403081211aee023c05c8111005a07fc3fa8bbd10021f3c1da85030a5214ac29287bd1b0e36346c487eb0b7a46dc22683f31f1a13021dac7f5024a048c3308027004201bc07288010f9e1fd45de81211aee07fc11e8d7d024a048c088802f005a3ef480783b51b123f848ea8ea51afe16ec29f43b5805e1fd48078bbd024235dc04780b903fe08f46be806102460494013802100de03947de87bb0fee200441287cf022200b467c8fbf23aa1c346bf87790f06091c1f9842b05da1d2478981c107720ed430e86bf0b7d3efe03086950b2a1d243548fbea01f1fd45de81211aee023c05c81ff047a35f4030802f02460494013802100de03947de87bd0fd620043e78111005a36348078d890b7a46dc1f98d7f23aa1aa434a8749098211342cb8d86a01f35dc7f0900d8ba6136a7f0c0610d2a1aac7dfd2ef1afd3ef67de8d8d0a26143c6c38d8918a33144a984fbd8b26361c2838d8b1f7a14346c44fbd9f7a15348b68faf8b2a1d22400c7f5177a04846bb81ff047a35f4030808f024a048c05c802f0f723ebc6c688010a0e3ea62c98d86900300bc09181250fea04846bb81ff011e02e411e8d7d00c22ef43dc8027004201bc28180e51f5e363440087e9005a362c7dd81071b023454163835f0e1e3ea46c3850d1b123ef432987e328da35fa7dec7070e161a9c3c187489f5f144c6c38fa9a0a640f25dec021004e01bc07380f701ca147c6c547f5824235dc11e8d7d0042009c0378d8f0fea039c07b80e51b16146c28e85191b0e36346c485bd17793e3634a91d51afd2ef689791b311751fd66c781211aee07fc11e8d7d00c2023c05c87f51f0a1eec3dc8f431e06219c79f8bbd1b0e195c24c80131f512ef60908d7703fe00bc2c98d8d0ef644848228d8a8feb1d9c3298d8f024235dc0ff8419047a35f4030808f024a048c05c8111005e006c01687490c5a18948ea8d7f0812091c1f987f505da0bc4185869f1b123e143dc91ff0f9e0af40e082890b7635ec75282611b1a1e4c3bd8bbc9f0b048c09085170a2a363475f8d868feb023c05c81110fea3c943e787b50382145428885bb1b0e3af46c44f7985ba345433fc2db2a8908f60be823c8cef19dc33f87489e5b1304786c3f124fd08f60928123005a08f415d4dad85ae35ea11ec7670cca1d2205cc3251e5a363c0168f0d017219ac15d40b99e5a363c786866b07260eac7968d8f1b5a3c3405c8325005a0ad415e82db1b020c9c1958d7f1b061aa41e183c50e9235d40948d77047a06347cb8f6f80763db68998d7a9e5b36b47868325005a1b341968d811e5a) (q (ReplayFast.packedGroup 6 0x8663298dfa838708643f88d810412361c0e18d8f0cae0f1c0308d75040a02e408887c722ba3d2a1e3c0611aea044419d833f1afe360c1db83c724e5070e3f88d8100c235d410287cf1aee02e4088806f06822ef43fa88331e9620040c183ab076e35e46c181090876070c11b47f58f9e35dc017802d0122024c6bf87f51b1120063f88d8106822ef40308d75040a02e4088883a8fe301846ba8205017204442ac87f11a2a03e46bc88251b1e200441dc189106520060168091012635fc6c488010e471aac39148258ab201846ba82050412361c05c86572aa21faa400c7cf1aee01846ba811107e210146c183b724e63f5c83c47f18ab21fc23fac5250d560c240e484da8fe301846ba80b9040a36aa3f5d08928f612623e7c061036a4ff4104856f0b3d1f1e1048d8700c235d40888021004e01bc07380f701ca362c28e85191b1a41ec6c443b58a36362a10cc061076635d2104c20900c235d410c867107691ee61648d7c8f0b360c87e8d7e8dcb01846ba8021004e01bc37243b5805e0ed425046e5a03e04346c18fa5076e35f22f4c70f0e223a846c74445807a03dc7fb853d1b1213748d743b9880a35fa1dac209075601846ba802d01c60aec10cc3b31af9082610485271b1a01846ba8503040a146c6c580f7022202e42908d8901263c8c0c180d10036020c4bd420980c235d405c802f003601bc25086530412362c10c8d1501f23ac40838d79010a020c0fb82bd0552060c5278d7c84330ed46c08559005e12843298061017244142228eaf295e08621dac2091b1600bc2508021004e01bc1dc810d10aa3eac36e4209805e128432980611aea02e407b85e91b1a082468a86e5088a441425a8d810f923abc1da8f030f5235f40398005053d082607c820904211b9603080b9088a1f2475791051e0612d43d485df0b7a35f22f4c0f7005e1284329856f00c235d405c8111040a14247a5808f22ba35dc6be81270ced177e2ac94270bb351446c243b5804e00b403783b9067a3e944548427076a362a247c48f00e916f616388c1091f001414b444580c235d4088910502d10ee60308d75022200bc1dc833d067e0cec6be8d831afe128432991a9078f1f1c8d643b980c235d405c8111005e0084013806f01ca52cc07381091a2a35e40c381f71e46023c6bb8127025219b21dac5051b1e362433e8f571e81069603081a482df19dc25040f58a4e14846c685bd1b1103c615d83ab2369018605c8111005e048409181251aee023c07880f502de363c1a0834d068e0d2c6c08d831afe35f42ac83f300c20ed46c385931b1a31446c491b70a1e3c521dac0f102de363c1a08d81069635f4162834d1b060d1c6bf902701e205bc6c7834b1afa01840908d77069a360c1a38d7f07e6091c1a08d810ab203d4071808f0172044401787e50fce3c943e68f4305e207042868695076905be078816f1b020cfc19d833d1b0635fc6be83b90fca0f1c32983af23590f1e1dc87e501e205bc6c0833d1afa0cfc6c1833b1afe0f1c6c383af11690f1e07880e31fb10ee60908d7701e205bc6c0833f1b060cec6bf83f3067a35f412380f501c602e4088802f1e4a1f3417881c10d2a1a7c1dac5bb09b636220b7c16f1afa0ed468a82d1024235dc07883491b060d0c6bf83f3077215643f88dac877304846bb80f102de35f41a48d83068635fc1f983b51a2a048c168840914c10ed60908d7701e205bc6be83491b060d0c6bf83f302461024067801b205215643f88d7b05aa29820b7c0f1019e006c0b782bd058e373a0b7c55902de363428b80f500c204846bb808f01723d0c79f87bb1e060ed46c38657078e473a1dac0f101c60494091802f0cd908f67d38f910ca600f42ef416f82de14547d4416f80c2156407a80f1024235dc04780b90f763c0c0b78d8301ea04846bb808f0b26361c32b923082df0d146bf8247239e3ea207ac0f101c6033c0908d770172008401380b7040207d40ff8d8d1af2360c3df80f922360d246c78d151b0235f416385931b0e12b445c40f1824235dc2478d8701e2080476a40f1804e008403780f101ca05bc6bc90ff0772363c2128d810a1603d407383b51b0608f46be81211aee023c2ec8ec082df0ee46c78f85024235dc0fa85d902de36241dc8d8f01ea009c010806f01e20394073823d1afa018404780b9022200bc01687b90f761f3c434844523fe1b946bf8695107517662478d8701e200bc80a4445824235dc0fa80f1091e361c0178779202a08f46be8061024235dc04780b9004e008403780f101ca039c3dc87cf091e361c0b78d8901ea0ed46c18125024604440178f2123fe0eac6bf844507e207042dd84db0d5a54c2247c3b91b1e03d4013802100de03c407280e7047a35f40908d77011e02e432b85150bb235e40fa90891e720f1e009849882df0ee46c780f5004e008403780f101ca039c1da8d83047a35f403081211aee023c05c8111005a14441e3877902de361c32b85d91af207d43dc87bb091e47fc3e788691b1a35fc8db8f0d0dc9176607380f921fe16fe25488b91a2905be1e387790772363c2888027004201bc07880e501ce08f46be8061024235dc047812301723afc6c6820102dd0f1e1dc8d8f0a22009c010806f01e2039407383b51b0608f46be8061024235dc0478123017204441e38d8702fa3afc2228d8d07e2) (ReplayFast.packedGroup 6 0x20e43f187ad1afe01dc4a88eee816f00f4224806f033e0b248ed80771aea1e8c033882f016e02e424943c785b64672104c209053701940338d15035e441446b42098e3241c403780b703db53f434541c380ba39a43828d7f1af60244198803b1e3905b619e82b3078635d40c6816d1b0e0ad4329806f0cd6363c2138e0301ee06967c38d8a82db0cf40c74117867e3b42088cf530d9a01bc1a481171afe1a7c0888d870ce2470c6bd90ef1b020b6c15a80290f3a22a46c541178a221b3425b81171b020b6c8a190772aad045e12880930042156408b8e6907863a046ba886d03fa35dc0b0d315223d045e41786530ce2361c226849882230d24226882f1ea6144434f811121de35ec08b913282231444226882f1b02044408bc6530931044616d83491ea644cc3db829b1af60f0c1858d75275a0dba05dc1d31aed02de086885480c3345405d80c3018a02dc05c806f00c20d047dd40b9804200a400c802b013636242868d870cd2471a05bc069258101866bc8d151b020184281806f01ca02dc6be80b9022e044c088908b025319ac385411182c2044208bcd15030e3f02088c50300de044430240b99af2345405b8d7d00c2058405c924b022306ac86889d6817301bc845866b1d4102de05d80c3018a36aa030c34b069a35f49028d82804301bc0138021005e01846ba82091b0e1f3c6bb8127025202dc28185150a2614342838d8f1b1a36246c585cf09b6134c35387490f063a149138d7926d20d2c1a0834d031635f46c08d8303f2481468a40b78f9e35dc0308d7501720444010802700de06946c680b7022e363c3fa852b01ca05b46c590ff1fa2041c6bc8d811a2a061c909416d816e06946c681171b1e1fd40e180611aea02e4088816d1af207dc41d416d82da02dc08b8d8f0fea06946c681c303da35f41048d8700c235d402f80b90042009c07c941b095234546c08fff078e20dc41c8f030f5a16f40b18078878f08246c381ed1afa12a40138021022e363c0d28d8d283636040b680f91a2a496432980611aea02e402f80b703861fd47ff852b0f9e35dc01794470922362400985cf1096134a0b6c1171b1e07b46be81a51b1a008401382bd02da35e407c941b1a2a0b1c6c0416d816e045c6c787f5034a36340e182091b0e01846ba80b90222006c0fb8dd5078e20ca08bc1a51b1a02dc0e187cf1aee08246c380611aea02e4088801b0042009c03781171b023f446c5816d057a16fc6bc81f71baa3454a5981050a463c5c6c48183012620ca2dfc16d057a02dc0d28d8d00421f3c6bb81171b023f446c581ed1afa02e41048d870cae009c07c9117021212a468a8523279e0ddc89682c31b121c3c41b8d7b10d20c5c74886de82db02dc0d28d8d00421f3c6bb81171b023f446c582091b0e07b46be8657038601846ba80b90fd607dc6bc80f90b7d045e1048d8703da35f432b81a51b1a02dc0e180611aea02e401080272aa21fac0fb8d7901f241f468a954b1b1502de0f68d7d0412361c0308d75017219fc05b87c71b1e195c8f28d83067e0d146c08d7f2aa222243f18d8b0fda20e4897953d1b1239fc6c240b781c607b46be81a51b1a08246c380611aea044405b80f70ab2362c6c086e506820cec0b68d8f1afe1f2432b81168f8f07b46be80611aea02e4088834d068e360c6bf8203076e3ed233fc1ed1afa06946c687cf1aee01846ba80b90222173c6c480930cfe1f1c6c7834d1b06080c7ce47c78cfe1f3c6bb81a51b1a173c6c485bb03da35f41048d8700c235d405c865723ca3eb46c1869f068a35fa33fc0e3034a36340308d75022202dc07b85591b1636043728341067605b46c78d7f0f8620f433f43c78306021c68a41ed83da0d0c6bf809101720cf46c0855900c235d41a48d83040604441e3883b1af119fe3e78d770412361c2dd85cf1cce36221e3c0f91a2a07b419e8d810ab201846ba83491b06080c1a18d7f012202e40889105106507b60d28d8d0f9e35dc094812700c235d405c8111005a070c0f68d8f0cea1fd415d83ab1e96080c8e08d8283db07b40d28d8d038608246c380611aea0444016867f1a2a12ac1e38653092e20d441c8eaf0f5a1f1c15983ab031a05a23e3c2091b0e12ac0308d75057a1ab60c68078878f19fc68a82091b0e00b41e3467f8f9e35dc094802f00360084013802d05ba0acc15a866527750f1e33f82b483db06946c681c300c235d4010802700de362c83e851d1af203940fb81071a2a061c0d28d8d0f9e35dc1048d8700c235d405c8111106607b404984a71b1236142e78e7e83870084013806f01ce03dc072851d1b15069601681c31afa06941a483c707560acc356855914b51ab63e78d770bb606941e383ab005a070c6be8349057604a409386750d5a35fc0488d8f0ca60acc0308d75040a08246c3805f0172044401088330f7a3de441c8d8b116636240c48f2f1af11ab68cc8f5c878f070c6be81a5069201846ba82050412361c3e78d770252049c05c8111005a49cc3e58839078e3d2c0488093001a35fc6c48499080a194c94082bb0d5a0f143a443c7805a15643e387f11b0106960e18d7d005a360c0d283c70ab2360419e87c70fe3194c7b343c79b0608246c3811100c235d40d292730f9620e479581c31afa08143e78d77024e017c05c802d1e9649140068d7f09320d0c32990c10575)))) (q (q (ReplayFast.packedGroup 6 0x35f41d59482811303e416f8105035a022205fc53f016e363c16f8d7501f235e4083818903f2363428b8fdf1af607dc02f806500de15647db83c9017e0b746be83b3249a12ec3f38d832aa63d0a05fc0b71b1e0b7c6ba80f91af2041c0c48085003e558405f43c99f6e156405b8d8f05be35d407c8d79031207e46c6851703ee361c247801d009a47ec6c2953d089235f424c82dd0ca643a41d582b685bf0b7c6c580b71b1e041c1e48d8d0a2e117c7ef8d7b01f235e4032806f033a182c27d851b112e360416582270fba1f5c401823f0e3a179c6bf877b21fa360a27dc0f91af20b7c6c583c91b1a182c0ce80b71b1e145c22f8d87091e01346c291d3106a1f6c29f82278ab2089a247c0b71b1e3f7c6bd81070106021415e82dd116d0f2607c83c91af1117e07c8d7903f636341e4c19d03f10b7e07c8d7905be07ec6c685931b0e39dc7c98d8885bf01bc1e48d8105ca40ac082902f08be13ec16f8d8f1b1a148c2c9955f0f5d117e07c8d791b1239dc22f8d8685bf176c1e48d812056361407c82e5205e123c296806f09f6363c16f88ad08b21864ab084af14fa55946be42df8a12176c1e48d812056361424780f70a5a03e46c384a30892124441a8f3f10ce21342f385410da61b6416f861912ad13ee29283412965117e6c4852d07923604172902b020a361427d91072ac629ea1e4c48f1f6e03e407b852d0792361c22f81830422363430c850901f235e40c182270fae3edc49a893110d9117e6bc80f70a5a164c6c68619033a142447188e11eed0f2625480f91af239dc6c4845f1b0a114c026809b0a0e018c2478fb700ca03dc010806f07920034370886d1b1e1f5c4248525044e14ec0c184dd030245b49ed84d2891f03e43078d78879303e46bc8507079203dc3ec819d044d117e25180f91af239dc6c4850700c63edc07b860f033a117c1138d7d0fb21f743eb82c52a9a200c436947d06be363c04886530e1e312a22fc0f91af2183c73b8d89094614b422f429183ee0a4222fc0f905ba026c0328021091e0b2c6bd82491d2a012c01980cf010e117ca2792210359123e30d8a7c884f361c6be832900c603dc281954f1b1e14942958d891b1a024c22684a9084e008403781fb040a35e46ba80f91a2a511c41b88391e061eb403c848f030619fa2ecc1fb1af10f1e1a88d8f0a4a36242958d8d09521134049806301ee140c12482511af635fc19383c7084f3d0c1e4cf3f09210f1e837818f840a081cabb40f181e214a416d879d031d03c6382806f078d03be037852701de0cf438283c681df12d4293805d1b02164ca9d8d75220a177c3d187ad0f4e1f0442780ef057a0f2415d80f1075635dc0b580c30406360c2f484450bb10f2607b834906860d2c6c18d7f1b1e080c0488a9481df0adc15a83ab069205ac1018d8280db0664abc80ef07560174010806f00da360419e8f0f084e0f246c78d8b0fde0fce1678d7b0cd644fa1e4c10d067a01bc28184271f4a02e46c7406d85d206641a8806d057a1eda111c3f120f101b66bf8d810f96360c3e783c91b021f2c6c181992af2087c2ac806d004201bc3db82ab054e1ecc4d289b907e635dc0e581d504461f7440187c68f9f360c6bf80971aee2aeca8347cb833255e410f855900da00841a483c3078a0ef43e58d7503521f3c80c88cf0556239a3e7c3ab2ae90f260cc95790756156401083f1071e41e441188270f4e3ccc80c83c91ae91f2e16881992af2087c1d5855900da00841e183c5077a35d40d48f3310061f1c6bf8d1f20321e8c3d487c10fb63c6c6ca92171aed1f1e329871d1ed91ede6c082d1043e01b44be87b382ee06a2382c1091af2066438282db0f6d1c1689f8d7b007604246bc810d1b16017407380cf2af20b3c03882db0f4e0ad48a194871afe49149d69576848309047d88d7e802312b406791331af61b943d1882f095a033c8998d7b0dca1eb442787a3047e1f047a987a7016e362c283806301ce511c2488d89088e0044134922b021246946bc8d7f114e55e49228d751ac2360a134cd7b01a2033c6c082690e0e494479e42699b0235ec07380d10e1e150429e860909ba363426a82691e791b9601d80e70f6601d46bc82cd021236022dec2c706521564010806f0f4e1f9c03c85bd0306441433fc3ab03010d6e22885590a821c441ad45bf9b0a00f425a82c70bd23fdc431452f9aea080c7d044df895a12cc26f40bf817e35f21acc6270ca10a6e01d832d0ab222e403a8d7d0f4601a47a9806f065a43bc45c8d7f289235f20f6c6691d1248cc345845d0ca1044e1a5866b233902de05b852d03da43fc08381b30a3e1c6468a81131af2066414d86691b0e12b44d6429b836634546bc81990d221a2c173864f1b0a12cc4d641139b020b446bc8199019e156433591330e161c1c6bd8695292e52343d18e6910420eacabc811302f255da0f6cd810e32147c037852f0536039404c8d7f06b235f433581ed0e0d0d66162852f0e32147c1ac87e31df6194c1d783b30e0e360c6ba81ed20750d6616283290ab20d62297c559064a0d341a3834b1b0635fc6be83af058a3bec1acc7e71e321ffc3d18359061a35ec7ef8d15033e01e425984ad1b0a361c104c451246502de38c851f021a082432988970cd619a468a8d7d1b0e155416484ad033e02dc6c284f11b12143422684930a5e) (ReplayFast.packedGroup 6 0x4446c382d101ed04460788d8b00d201bc28d80e5005619c482240f781e2362c034806f01ee363428e944901ca35fc05b8d8f0d3e02dc6c7851d00ee017c68a84ad053636b447b40f780be3454256850d012603c46c580770ab2017c68a80b71b1e0cb407b87991f22194c7b740f780be3454010806f031e081c1028d831aea04440c087a3030601e2078c07706a2017c68a80f11b0e03dc329866b1b1e55141968711034a0b440e9c55900be34541af8035000e00f401d88a31b0a35ec41b864f0492200c144830b06b9069602f8d150f4620bc8ee40f781e2361c03b835100be345403791331af600ec166835f0f56200c7b580f7056a0f1c8ce40f781e2361c03b8351226635ec02f8d15059a00ec1af87ab10063dac6c78559053a1c3c0c580f71afd062e193818a81ef01a403b835100be34540378f59289103c603b855900be345433891c301de35ec6c6803b059a14240788d8f0e220ed2078c67100de14a4148407780be34546c080f700ee362c0d28d7d067a19c407841a580be345416481d31af6094c6bf8d81034a1f8c78c87a300ee362c02f8a4d1a29094e12980771b16360407b806b00be34540378fab06de48fc290870f1b0a362401e84b11fed074e03b8d8b1b0203dc03581a500be345403781d284a701dc6c58d8101ee01ac0d2805f1a2a01bc15e82e105b635ec6be81d383a61e8c78c957323a235fc6c785291f55074e02f8d15007612d4aad40779b0203dc03581a500be34540378cf919f614b405b871f0a36444c6c78fab1afe0ccc0e98d7d048e094c15e82e1053235ec3f287ed1e3200ec79288290f4648b46bc8e991b1a3f6c0cf8077096636142788d890d3e0a5436f83130e2d094e03780f70a36074c6be806b1f5635fc123871f016e363c0d2837706e20cfc1858d8304a61f943f48f2510ce0a541768d891aee43646c7866329b643ec82e85bb11763632129c05f080634520e9c2db067a19c48ce40f781ee1c7c0e98d7d05b651fa0e9c0f70e3e074c6c3805f1a2a0b0c6c482ef1b0a129c6c381d301ee1c7c1618d8905de361422480b71b1e0afc12942ef89e21552161cd8701ee02dc6c785150e3e06942268113092620c41298f25057a0ddc1b8833b061635fc123829484a714547a89439048e35ec4a88d7e8227017c2568d1481ef074c6c381a500be34540378d8b01ee12ac28383191b123e5479f884d022635fc04c8fa51afa094c387871b0a7a363c883833705de48fc1618d7a82270ba418c8d891b0e017c68a8d8b0956074c037842b1afa0b6c90f81131f4a1adca588d8e8857069402f8d151f2a20dc781840385921f8a18ccd871b16141c02f8d15095603dc0e981a500de026c7d28d7d0632094c2018d7e84a7069402f8d1500de0cec7d5837506ee019c18b82bd1aea35ec1d9825288070cbc2dc436f86763f2a18cc1d300de026c7d28d7d1b16361c02f8d150e36363c19b82c905df017c68a80f72a910afe02f842a83a706946c381d3279e0c2c0d281d30a06038c02f8d15057e3e1c1bb8d8f1b161c3c18c831f1afe35ec122845b05de363434f855683a7017c68a82bd05c20b6c6bd8d7d0076074c6c791d10fda3c6441c87a306be362c28c912f1b110d7e255955a83a7017c68a803b016e3ecc6c541a580be34540d28d7d06be0af41708d7b0076074c6c386571b1e02dc38d90611b1612acaad87a3105e3c64a148d831f06195c6c783410ca601bc38386951ff60c646bf41d38ca6074c6c591131d16436427f41d380be34541af82e11af600ec15e81a51afa0dbc28185270a4214a46c68d891b1e0cdc2258d8520da12d404980f700be3454010806f1f22081410082071aea35dc6c185970b1e18240e984030b06472c3a484dd0c921202225c52d0962138c7fb844b2ab61b3c3d1882b09790dbe02f8d1506be0b846bd803b034a35f415e865300de3a246c284b12ab61e8c78c94291b060cfc148435f834a35f432982bf1b1e195c6c390d906be362c8898e8b09fd0d7e1af833b06320dba1e4d34d1af10ed625a8609206e556a1afc0f7057e363c0d28d7d0cae361c32990d91b12024c19b805f1a2a35fc34f82df1b0a11449de8d8d0d66178a16fc69f0a5a144401e84b109c6112c23895210c721a32148c06b01ca00ac25041a585b60cf40d2865305b6450c6bf806f05be363c19e919d0522361c02f8d15243e12ac22d8d8d0a461ad46c4869f00be345489f8d7b05b60b3c53f42df85b60cf47b94291867a017c68a80f10769094ea78803b1e09088e0c1818084233b9415a41f99daa35d20c5c30d06b903e604290ed2a5102fe11181ca81133bdc6c7405f81f235e416f8d7500be07dc05f8d8b01ee022415e82e505ba0b8c6c08d7d1af606247db83b3249a1fa43f38f031d5e1f6c3ff8165044e0d7c00485310f75022605f8d8b01ee03e46bc82df1aea07dc02f80891b023edc0fc8d8f0316361c334923321b2007c1298d89010e3634892860d0fae47f20c5c0891b023edc16f8d75017e362c07c8d7901ee141c0fb818b09520844006951883f302246c08fb7017e362c07b80f91af20b7c6ba81f700be142c38881f91b0e062c9e4952a8423062c254829083f302fc6c5850b011236047db80f701f235e416f8d7503ee017c0c482111b1a183411387dd0fae200c43690e7012200241628d7f1e8a)) (q (ReplayFast.packedGroup 6 0x362c05c80a51b0e01d46be80770ab2017c68a85931b1a12d430490d90b7a3624426853b06b6441a05dc089014a074c6c34089800a362c05c80a51b0e01ac03b80751afa0ca402f8d15058e156403780891afe02ec6c2803d096202dc7c887a30126002c78c8d89052e148487e83af1b0502ee0448d7f013200146c580b9014a361c035807700ea35f4194805f1a2a156402e806f08a202ec7a180931b12148487e80e51b060d1c0df80a51b0e024c6c485211d1102ee0448d7f013200146c580a51b0e01ac03b806f0176128487e80e51b060d1c0df40bb8fce017c68a805d00ee156405c80751afa0ca40528d870a42362404987b50f9a0b1c07180891afe01bc05d8d8302c61de422190a107560fc420282971aee003c07a81c082c701dc03a8d7d0652156402f8d1500ba02e40528d870a42362404987bd10d600146c585272242363205dc07700ea35f4194855900be345402e80a51b0e14846c485271b1a44943fd80051b1614a46c787111e2102260028d8b017202946c3807700ea35f4194805f1a2a0b1c2ac805d012247fc7a186530f4e02dc6c28451207a022205bc03d0962556a002c0b7014a361c28d806b00be345403b80751afa0b1c2ac806f000a07e487e8d7f0176194c7458d85007a063c41f87a70fce01c40b18efa831f02946c3851b0176194c2508447031e36246c7806f00d600140fc90fd1afe1a7c05c80211dba12f42dd84dd201208f46c681fb040235e46bb81e7039908f62c9861123dd088e0fb8d788177063c6c48d8f014a361c28d806f00d600140fc90fd1afe1a7c03a8d7d048e02e403b832900be345416380210fc61f943f68f25107a20a417886df07e21c3c2aa84dd097e16ec0de80ba800b063c6c48093014a361c28d80b900d601dc03a8d7d0652017c68a82c70ab201bc11191ff000a1e12111c07700ea35f41948559031e3624049805f1a2a02e40528d870a360b1c11e865309bd001605c807700ea35f4194805f1a2a0b1c2ac805d004201bc79c8f21000a0eac1db8f1d044635d20fccd8303a7080c10381f8831f02946c390d90ca601d403780a51b0e01ac798807706a2363c0c7834f1b06116404d851b017235f4194855900423ad48f28d750b1e164c89b8793006600d40c78d83014a361c05c80770ab201d46be832923ca35d42c98d8d0ef6081c22c851b00be3454163805d034a3c748ec88fb10ce3e620d2c05f033e34520c7c0a51b0e146c035805f1a2a01dc03a8d7d058e01bc87e8d7f21b2194c0c787e31b0a3c6401e87a30966230205cc0a51b0e02e40d28d8f0a22218a0d2c06f014a361c03580b90a0601dc03a8d7d0652156402f8d15058e06942978d8321fa1b7205cc1d31b1a01dc03a8d7d0652156402f8d15058e06942978d83014a361c03580b90f7d074e03b80751afa0ca42ac805f1a2a0b1c0d2852f1b0602946c3806b00de142428b850f1b16363c6c4834d1e6106960528d870b263f6c6c6416387560084037818302c64a8207bc65701e1029602f8d15095a02946c5807700ea35f4194805f1a2a0b1c2ac88b901e302dc6c740a5891a01dc03a8d7d0652017c68a82c70ab201bcaa584270956141c6c780a51afe02641a380e500ce35d407b88c901e103de10181a51b05029603a8d7d00be345403b82c70652141c2ac84ab0f2a194caa58d8f091a109c12380a51b060d3407b81a51aea40ec04b809b1aee3624100844d1b1a1e249df85bd0d2a1fcc41f82f1037a13020d2c34d00de07f40fb8d771af2025c90480e481ef01d46be80910a0e017c68a84ab00ee0ca4163855901e301747ff40a580ea35f4123850700be3454255807700ea35f419482c7014a0a5c3f68f190f462304003904a814b01d41d78d7c80eb01dc02f8d1501e20c941a58d8f014a362c0d28d8700ea194c16880f680eb017c68a80770ab203c4192834b1b1e0d0c6bf80a51b1606946c384ab00ea35ec1a89545052a361401e82d10223017c0888d14834b02946c580f1068635fc1a58d8f064a038c03b855900be3454a2886711b0a436401e84b11b120a2c16f411186be1eac40190e681ef0d4402f8d152a8a1c440d281d280eb00ec166830d293601d2052c0f1068635fc04883491b060d2c6c7832500ee017c68a80f71b0e19c482290d908ba3624288869f014a0b5c92e83ab02860f046ba82030f8902966bf855900be34546bd82cd014903de07883431afe02441a48d830696363c19280770ab2017c68a805d0a2a094c07b8d891906114c2788e7f0d2a5104242904900b21eec6bd87f721dd03de07883431afe0d2c6c780770ab20d4434f80f7057a0b5ca4640f781e20d0c6bf834b1b1e1a7c129811100ee15641a880f7291a0a56327868e84a703c41a18d7f064a01dc02f8d151b0a00f425382530517156402f8d15057a0b5c03a8d7b0f560c34a50425380be34546c284a700ee0b44532411181e20d2c6c7851506860d246c1832501c6035403480770ab2017c68a86530cde199415482b1055a04446c4818f1b0a00f422484a701ee41fa0c7c2ef24d6320a088cd8f0a2a35fc048835100be345425b869f0d6e03dc52e8a7f094e36140888d7b06460c3452841118ab2017c68a805d0042016432790f905160a241c4830b14c6106c77c40f780be0b4468a40f180d201dc02f8d1500de03c46c58f311b12) (q (ReplayFast.packedGroup 6 0x1c6ba800501ce017c68a81091af207dc6d54009800e35d400281091af207dc073805f1a2a01749004001800e35d400280e701a2017c68a805d1b06080c0008d81021a04246c58d79030e00246be83b7207e00346bd4009800e35d402f8d15000a00046c081091af2061c0058d8301ce3adc6bd803b001e3c7c03880091e9d003e02f8d151d6e35ec01d8005000e35d40848d79030e04346c5820301ce017415e94831afe49143d38d188003002c02f8d1500020b3416380731af609246be4001800a039c02f8d1500ba001c6ba8d83040600047a187e71e5601b46be83b700ea003c8d4406d8016017c68a806d007635ec03bc249000a033c044406d800e35d46c1820300be345402e800501ce000479a401180be345401e806c8003002c6c180071aea0014065805f1a2a00840488093000200246bf8d89002235ec12594571b0a01cc03687a30f8206348314075876e0a5a039c005019e017c68a82bd058e0acc6be406d800a039c02f8d15004201bc05b807121fe0f22008cd8300be34540038d75031a017c68a8009000e35d4101800501ce0ec403a400b9b06002c6be801100da361401080911afe09440498d89000a032ca2b8d7b00120eac0038d750406039c02f8d1500e63604882807582ca3c1ca4b4073800e35d4002805f1a2a04243828d790556061c0d482cf119901b6008800900020eac0038d7504060014073805f1a2a01b46c0810d0212362c6bc84b1030e4504039406d8022023c6bb80090756001c6ba8203000a017c68a802100de01b487f8d79030e05947b187c903aa209c05f406d8756001c6ba805f1a2a01b43e0818d02c901b602f8d150f460b4405b40118756001c6ba8203000a039c02f8d1500ba21b47a187d71e5600440038d7504060014073805f1a2a0174010806f1b1643fc0868d791b023d6c83a8d7729023652008c0071aea080c02f8d15075600443e28d808027092487c4011800a017c68a80071aea0eac0848cdf1af10036006886d1e863c8c3d187e70006003ca138073053e361425586531d12361a006c005021a362c0038d7501ce017c68a8091001235fc0b2923f1d5e36143d494268017001c14783ca800f001402f8d15000e04246bc819900ee003478c8005000e04346c580e701a2033c02f8d1500220eac3b580131afa01d415e83671df601b46bf838f00160cdc19a8d8f1b063b2c218874923d6163c6c3400b802635f40068f1900220eac03a82bd1df635fc002800700da1dac03b81091af2039c02f8d1500ba0a5c005886d24ca07d47854075802635f402f8d15059201d203bc0052ae2001a03ac01100da05dc20593c080db004c6be800d1e3200441d58efb1afe08fc0028007021235e40868d8b01ce017c68a91111af640fc839957101820cdc6c18d8f275e1e243bc8d251b19004e00883ab001a20840028007021235e402f8d150e0a0f0cabc8d8300260fc4211833907d9004e02f8d15000a001c0848d7900220f0c6c1806d1afe1c141558177222235ec167897c802301bc0108181000a017c03a8006801b001402f8d15000e00346be87050ece1e8c0848d79021a362c07380cb0192008425a819b0dca509c6bd8d851d6e09241e090f8801b1e8c02f8d150592001400381091af204346c580e700be345425a819b00f1001e6c0800d1afa0ca402f8d15058e00140738007096a362c87f80111af2137c3ed819b0ca64762003c0071b0e164c6c6805f1a2a36040068d7d000a039c2de87d9109a00446c585090c1214ec2a0835b220e1c447934011800e361c2c98d8d1b02017c68a8005021635e40cd81fb0c16089a003cd81001a35f4194805f1a2a0b1c00887a3105e3c64089800701ee0a640098494800f00443d1882f0226511c6c48d81001a35f4194805f1a2a001407382c71172363c3d6884f1e323d4c06780cb004201bc67c8cfb1b16141c8e992590922361432986590caa111c0038013089e0a5c13483ab28ae092c6bf83ad075e1cec6c188851fce3fec6c6917b0769004602f8d151b0200346be82c7000a039c25681a500f100366c0800501ce032402f8d15004201bc03b81810ed60f04168800d0f46067c80c400d814a361c6c0807700de00840c083c31b060cac1e0876b0022194c332800d0e9216346c64011904201bc01081810786360c00280cf226635ec02f8d1500760b441d58005033e00440bc8d8f2af2044487f8d78814b01bc010807703020f043b5800501a2163c826816e80ef0014067817700ee361c2c785971dca3d1a03bc1770306360400280e7019e017c68a80770f46525c6bd824901130b5c1594077905e05dc0c18d8100ee3634044832d064e363cab68d7e8113017c68a8d8105a23d4c00280cf00de02246c1800d0ca644cc73482bb048235ea006c513105e0014073805f1a2a017424b84990956003487f85d910d90226289882f000a039c067805f1a2a0174103886d0432070a03bc005019e017c010858d0b2a416477290ff09520aec283837280eb04240d9400580be345403b80a51b0e00146c580750a4e14a46c68d8f034a12d4304866680eb00146c580a51b0e01ac02f8d1500ee01d46be82c70ab201bc05d8d8321fa35fc04486530fc63c643d189c4811302ec6c18089000a362c0528d8700be345403b80751afa02e46ba82051b1a3a242df40b9800a) (ReplayFast.packedGroup 6 0x5863b382ab1dc64e640bb93330e8e1d142ce859f275e149c10d849d01ca4eec19f807d017a0b9a089c6e920c904460188301060e0d1c91241098c6a008207bc02d00360a22043c04b010d03d635d8ea281e31ba43c640ef82e60e3c95440e78dda405a062c47b0b0d030e1c38149075103062b190bb297e16040a5813d093a4e8c50240bf870e42c420594ed088102f602a804b035d02ee205844081730e1c9ab40b788a6136a052c5351ff9024e017801f02a9024633890d8811f538c4ed40898136148c88a407980f237840c68d3880f306640c48d2e80ef1cfc3a383ce80eb4c8c311888080e718b4313868a80e3549ca7080e480df06740c9406d8ac649a2030c6cb2625017e35c8e5c80bb0baca5c403d85f21ad201dd18708e600d6019863505fe008626686b4802702b406781011d8a0c0a008c4f9001f13fc006c1010159002e3b9874f26fd00263a2873d0799001e1a69118800b26644e0841d1349000e381870b0a4a1ad2000c0090756002c6be80071aea000400280031d6e35ec2148d7f05b6520a001c05f0006000400680048013017c0018001000a0024006cd81021e0cb40784009801635f400080071aea001406580c900be34540108705001a360c0048d7f08520ccc6bd8d8f1d6e0924169867b077a003a004c00d1b06002c6be8009000e35d402f8d15000635e40c3800501ce008412881611aee3e5c01a803b1af60b4c18b8286801b00140868d8b001635f400480071aea017c68a80031af2061c00080c50182039c19c8c311b1e01c43d182d92255002e00480071aea017c68a80031af2061c00080c1000a039c06780cb004201bc1948eff066e0cd41978d811b16363c6c18d7f07663ccc781800b1aee101488f911103aa35ec112841529e2183418286531b1a11043748ea08017001c6ba83b300020cbc6bf800506523604004805f1a2a000c6bc818701ce3e5c01e803b1b0a48fc6bd400980be34543dc800100be34540048d8306560ce46c083f31b1d002600080c500be3454006800914a9000e00080c5000a017c68a81091b020ca41958d7d1b06000c00682cd001235ea001c001000a04246c0832b1b060c9c6bf832d1b1e0ca46be80c100be3454001800521fe017c68a81091b02002c6c384ab000e35d407386ac801700041958d83064e35fc1968d8f065235f406080071aea001407380c900be34540108e71077a0f140c69019000755bc3d14001800e35d400280e700be345400080c30016000c03690fe801701d46c0805f1a2a0b1c0058d7c8007000402f8075000a043c0088d891af201746c380071aea34540398d7d00061e8c3e08f1921b2194cab388a68023001c6ba805f0a22143c00940039af201cc6be80071aea017c68a818700ea00140878d8100c2000402e8d8701ce01c400880031b0a3a2c32994af1d5e229a039c00100ba361c00280cf13fe001c6ba805f1a2a061c03a8d8100c2001407380cf00de525c3d187ab1ea6200c03b8d7f24a601cc6c1407780c2000402e8d870ce239a2005c0751b02000402f8d150016551a03ac0010186001c6ba800501ce017c68a810d1b1601b603692c080c3000402e8d87075601846be80750a1614147934075800e35d4002805f1a2a362c87f810d1af222946c040618756030c0038d75000a039c02f8d1500c235ec0368d8b21fe04346bc8d81030e55d4a4b406d80ba361c02f8d150a12142c6c68d8f0cfa03ba030c005019e01748e18d8680bb001c6ba800500be141c28a85131b1643fc009cd8f00c23632005c249000a033c15e82b5238619ac3718d86801300140678249057a0ad43b480cb0192017c68a8021077a43e41688d8502da3602000c0050196032402f8d15004200040058d7d00120af400683bd078a0b441678d811af60924007c01302da3612006c2bd000e35d400280e7019e017c68a82b91de235ec1668d81021a04243388d8b1af237546c34009800e35d402f8d15031a001c6ba805d0446017403687ab10061e8c4178f53000e35d41028d8d03fa35dc000800b1afa003c0048d81000a008487f8075077a0f1403b8d8700f235ec044800d1afd022600280e721de062c34a870f0e2243c46c74079800a43fc06580c90042004ca258d8480ef001487f80071aea08146c6805f1a2a03bc2c5867680eb001402e806d0f463d4c0038d7503fa35dc000800b1afa003c0048d81019e01bc1bc8d7f00e635ec16b8ef080e709147d8405d8002002c6be800f000e35d400280e700be345402e8f1d000600ec7918d7b075601da007c0210122023c6bf8d77001b09440b0400b800e35d415f800b1af6090c00687a31e320ecc14b400d801635ec02f8d1500760afc0038d75000a039c0c680708017017c68a80071aea06340058d81057e00040038d75000a033c02f8d1500de003400781fd040a07dc6bb8d8d1af243fc03687a30f5a3c6442780731b0e552c6c78fe70f120eac2208efb077101ce00280071aea07dc6bc90ff040a36340fe8d77057e000406580c900be3454010858b00e601d46c284450e220efc2f4407580b211440198591049901ce00280071aea07dc6bc90ff00be12d468a406d800a001c6ba81f71af243fc073805f20063452007c00b1b02001c6ba805f24063452006c0071aea0014073805f1a2a024404780bd1afe35dc9088f088017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82427184110b622c34868856b0b02015c7e984530822103420a84f50ba6140c2ed8091281e22bc1ed841916aa176626f85931bb10826208840d082a138c9ca856b1fa616042298cd917a208242dfc5b71369138e206841509c648e486893948b7b428419144e38ad6105420684e28b732c1c5a88b0b0b37401c44c459197b605661ed8b54823b1044985895902b22b12048c0910bd604749ca4559941625cc1f38a2c8aaf2fcc36d8bf48a83335466b889b19b914fe58792fb17d1042e328835908c10246085856b082a103486f90690ba2431429f8091079514fe0858415081a437c83484f50ed64b4410983492a2a0f4229dc689183114be5a9852f1611042e085841104ea047420684150a764e5229ec685158914ee24a850da0b617ac28645318bd62c8a297c3db1d3514262b5850d0ba113d62b585fb1f361d8c271d0690b390d9e2ed88991eca223a179c67707a109b68509281079508262b590bb09c652fca6483bf21b1047608e820882b3469c20a840d092a15aca0784112176138c2c084c10a1a008c13684f502b104768d38415081a12542b5940f082204744ac8ac52176138c13685810982532401184f50a1a05662fd85fd06ce0c8c12882f3283a0b9a08ed1a7082a103424a84110a12138c2b590d109be0564a64811d1d5914262b583bf0942137a104c40d082a082424f44dfa1a215ac3b594bf0b3e04640ac449f8ad6137a13ad47117d108262b5940f082a104420690db08fe11dc23c849f0a5e42ec27184c12992008c31582750a1a4c949ed85f90bfa08242ca81a31dca2b141b382e684130bdca2082090b3e0bb43a085088a5f436c23c8411021626ba289c3d1079e4fe4108436786c20d9ca8b44e38ad6503c85d84c1092e24548f4410b89c642ec2b5840d082a5324208810b09c6137424f86c3281e1604260847f0c9211dc286850327b60c0c287c689158914362b590df20d2166a285ce6905760d2ca2045098c92193c17b825b28820d2ca3986890e1514163a0859e89f74a2c66b44e389f617ac9ca4221a7be17aca2a86168217042c20886c7044205dc60c8363968e2c5a110c411250a2c5a085c6c70d86305c35e8c1509f617e42b5940f0bfa10442f585fb0a060d8c1108fd309c61344282859f09421b9c08587208a0b1b1c3b585048a0f041c173450588224a1459f8b390b4a2ca2281c9151a55088627d85fd0bf617ac27186c7082a104420681b5247241a4a8a8b990d8e08843638c1a84432c5c6038a2517e20dfc110889907ee2d7c20c90c0844320743e981df043e08840d689b689f715ac20a840d21be174483485a10b3a11642908eb489c713742b58415081a137e8688adb299113069ef85eb20ad127e2b585fb29f63e6c3b1836b20d2168c8c686f525d90b3637494fa8217127c24e84c10216041c208926f0599130693582f509ba127c6d18e8f203601ac07290090bfa4f7c7978614897f2c142d88b02897b180488044bb824e074224cc41d111d125e09e814b00650cae085832a85b31d6c16c4495899253fa249c0ed293d12463ab865e891f068c75c44718c6252a2040c1a30101117e19f938688b7149493a444f80d25122226c76329d5112e2b194ba889304048414447870e435a0adcec302b511163b591cc885734c49ce442987264ec2213c6bb2525108e35d86a488371dbc9aa44058d8e3222201c77125b10fce6e3894a87db1dac84043c98d7645aa1e3c62915ed0f162ff9330877f0e447e643b98d5e1ad42949266876f4b2460143b58ac63b6c6d243ad867a445a0acc15502b2015c86d437380a6114c27a848486df173c752435f8e7e495a1aec35d095a12a42528d6e86bb0d7425984af1ae10d7673084b51ad90d6e0a690ba86a31234147917c8687118c90c433b91562054a4843398d924dc219bc2af04b50cd61e683cf06674ad4794432f83764cba196c09309090cae28f800686530e148b1431da97a0c6685d8563055a160218bc74d0c3e1b1c753918a81fb014c07e43138ace024c9b2430d874e05620efc13503bd0c16613928d16350c0e58e8b6507b630aa17cc2f919da1b6c67842f98da21b4c67542f1a6b230ba177ccef19ee1b3c67a42ed8ece167a16fc6bb14290b6631186db0cb90b4e3a6874f18790b369e0946f15890b1e35a86af068e1c2a161c8910e2507e60fc8d911b250afe2b29149217617ac9ef905b2976046c88184531906166c30c81a120d2498c1c7888321b10ab63098b370c290a7e3128b3c853b167c08c92b085370bfc12d429986fe0e7a108c3cf07a20d24108429786920aea14ac387267d0a2e2fd8aa2850f05dc77580bd27464f9a134c5fb231d094e30492aa848f187439591670d61090e0108743216d09067ee86b4847f024c31b8ecd003a055211ec6bb2701004e313802106b2461c1258051063a004a113c66b28e508963b085f504471bfc3c542199dae081645e8201902e21649b083f6816f148c05b41fb80d63e8a0fcc09d1b22378c18a8dec83cf387c1678d5883ab0074016815683a70d2481041c3819e33920e0c057202106fe0299010834b3fc43c7419b883a2f720c9c51909a5017e175805e831f047c962418b8bde186428d85a0830f05342c187470ace15a49ad83a882f31a8c40d83f482df4e8c0b6d4bf0ac619dc9ab4165850219420b1d0ab1dc1) (ReplayFast.packedGroup 6 0x19cc590844b063a176c10c841d160252fc5be91968417410c85d844b082a104422b820b1d76046430d909b233d082e39e90430ac616748fb85ef09bd0226208840d082a02440218b1f161224244828b13208642ec22580890e8a077e91a81190a0502263b38a0b037624244828673164242ec2258563045e055418e85db0432107458093bb008f1144a5f4043808e10440218bf9179a16dc4d880890b4205dc9854089808e2fe4021861308222c445e685b71362146c044939b25950226023841116222fe49658047008610445888bcd17f216dc4d88177214e178493c40478086185420a8411008e138c105820d28c243044ac4047a9da103420884150122010c0238615043e440c6cd8613061613a42d0851b0112429c9cd85e127d6252c22f80e4811319643069039011216ac5c78b0d16aa077c5ee44e98cb253b40e7821f02ee06842fa9039011216ac5c78b0d16aa066c0dd81351b8109e65b483df14f109b637c9076811309e46174047a706300a021c091082a1044206830b0bb617c4023804313662fb42d68bce8087010c58889b107ce2fe2021cbb70ab2022402189a50b5a2e3a021c55d0e9e06ec2e1885b10c2201442887d5103e09b43aa85af0432002c4c8841f06fe04d484a908d073e222c2be804307ca18ea136c12f137e06747704089938216bc61740478be24e440488047270a300a023c3ad082209b494881770ed6024420685f1176e176c20a84e90ab61ce42ae859f17f22c4451081bb043210642c985c5096e011c4438bef117a0ba469886cd0d3e3fa2023c4b704da2fe41d6840d0be617c42de80470bb602241fc881f118a34c4366869717ea1abc83b845d2089022625b892d0bde17c42f982e90d3a2fd43598089211640722c9c41116222fe42f883ad252202442068bb70bb6218442f881f118622c48468d3105d21a643668bf529b6436435944e9875a10449488091081a17c45db85db082a13a45fc8b1114421d541bf81bb065e170c42d886110be222c40f88c30c3a423469882e90d361b343588bf489d30eb4208826d252210342f985f10b7a011c0488bb70bb610542c986550a9219640dd832f0b86216c43088510faa13a42d5953517d2119c2be44e9961a2f2c09a909509d215f232cd2bf1459195661585ab17b1164e048840d0be22edc2f985db082a164c2d58a2d129606ec19785c30d861b0435c885f17d2306461388c326d2460c95586f91841164e20a8929143a2f6c0dd832f0b861b0c36086b910be2f2c5e98bd711864da46519182875b10341858e9b172616ac5c7426d812210342f88bb70bb61054208830b04da0bc2198c1bb0aba0eb2136d291158a0edc985852f057a4c242ae81bb0b86216c43088050faa207c44c8593211a38cc5b3837f026a42541988755073e0cbc44580410c75011e2f88411008e0bc4023861b043e024420a8411061609b413c43ada342524213cce9b145a2c7c6018bf916ce077e0dd81df0fa22262136c21f0bb6024420a8411081a0c2c1db930b0a5e4a542ae81bb0432170c20e886116021f540ef40fb83760862044c6b50d661d141a5920a808f1044948840d0be617c42de81770c3608d42f785db0122011c220908701ca02249fd84fd013224bc496892b0d6a157473d8940808f17cc30d85f10bde08d41d68177035e1044948840d0b7a1dac0488bb70bb6105418580d508be167c023801f08b2114424e910b08ba13e4042837b077203ec153836104da0f2c1918419069a09e439089770eee221c40f88bd144e19541fb81bb180a3b5c60146559d3622bc5ce460f9d1e2ddc2cf45bd82ee1dac034806b01b6167c22087472415117e03b834906bd011e0bb840d089e02f402393bd05620f2c22f85bc8bcf1104a289398889f03549d185e6875b103496f841508220eb422f844121420d249ab83932a4636ec19143ad82ee105420893fb27324e4c227815d2a4636ec00c83ad064516e62dc8a188c1b43dc7f945f582ee022c7b88f8f087916e62dc8a2e8bd33b0ca8f45e78ed63c046ec45e386463eec1b08ac48bb3035422045b9883a285a289c0e9228d140e2b188ff0cc60bb2271cd9b046e185226fc6631d1104ce2b18e8d0b0104be26f8133026204bc59d44df93c225e409a899681231034048841504134f7c83485eb20b615ac2ce84c10c26185488185a10ece3cbc22c81c31d0606ba08ec4c1217502460488575081a105427a82090ed610f42b5841105e233644ac8ac50ede42ec2c094c90296114c25b811d04ea137c3a592d726861a245ed85510a66344226fc41104ea118c562888d06061a24242409184121dac3a9840d082a13d4048841106164a44178876f09be4c2c455881509c61e042ed90df036a140c289859396122264580451387b638cc5a94503915620542dc8e331d35138e208840d05e2169c9a144df882208243b58cd88413103420a820909be13d462b44df8412103420a84f50822423c2068411082a138c7e9856b0ba6082427a850309be0bc2104c56b09c6174c7e9840d082a024420882090bb24e5226fc4df0b2643442b5858100ae114ca0793a327b617f427a813d246a144a2eccb1f0ea21dbc44388bd128e176c2b5940f21a2160422980570bb21e04447875b16ce308426f93a30b260bca2ecc4190bb24d0a104c2092729177e09592348413)) (q (ReplayFast.packedGroup 6 0xd74344950c8cdf1d3495644078e92101ca5346678d5e1ad41a394a68cc71b0c8b9448b969a4a92210c43929890b5621880f081f346442459378809703e40254087961a29941f28bda8097092402582d50842021406480650c760b540258249084205dc04345cb8b96148c5bb465f81a602ea32ac6d10d4118ee3b5859f23ee1d1c2fa460b8e9a1d3c65745f5828650122f3c02f2429178e3a485738ae615c4019411596be30641ef8a6e807f03b401f81148bbf1d0c2ef45c387be2d92107c61b041e184a136c62704da0b1a195c78f0c2a0cac30945759b76547c328451580fe08d408742f78a9e1c82101c76f0eea2f220ffc2a305cd07f632b85150fd507de31a82f70d6107d60fa81fd03ee080c6fb41f58aea07d40ff8dde8aeb37746ed45619ce63bf41e640f985ba1fe4338803101f2033c15a455f986a31ec2358c868a3718cc31a849686d700941b544df89be3a7a210c085019e0aca1f1c0650092533a17cc3c3052d076e2b5859c826f1dbc18b4115822a076c09b42ef85f20bba185c5cd2472160a17ac4fd243a13e2133c267191a1b2c57742678d921b1c56c4263a6a62bbc35f8ce284b3187c8c5416f8eca17b43c7409da4d21d0c85a40918dd21e2a020c16f0082303c048816f180605bc2ba8c2b013a0806344817b82de10845fc851b0b8629dc1f189bf22764bca04ec16f08422fe42b1858102de306428d842117f202743638be90d76309c2ba8c2b0ac61054516830b1d3606ec4a3894b0122170c231847b08e6080434783690e4215142a68e8b1cfe05ea100cc210c3e1b343748201185e098c42b886f0c8505ee35986af04b20bd439e803301ca05ec2cf42019842187c1bf894512921dcc3a886cd0dd230bc3ad85dd0856215c45e88bf10de205c44e820110f6190c44c85610abe1974133879a813b05bc2ba8c2b082a1084516830b1d3606ec5fc87730a3605bc610861f0ac6170c1858e9b06fe1d4445888a10f2e2fbc3e98873141e0ba431f825d04c6118c53b858706d204b4191809d03c115d60b7842117f2158c28d8c210ee6170c3a88575183242a49564575882a05bc28d8421145a0c2c74d81bb17f230843b985c30ea22f6c29c857517de3ff417486cd0d9e510461345758e1e1ae43618c2717d2189c85e90b4884315d421045c58e9a2cc22e1c41102de2c7a28dc16f08222c7c020851b2729002e0dd87750016182c0b1451b82de0c2c74d851b0122300c0dd8041181e170c61785e30b8a309c2f386e718561b043618c1900da2fa22f3d4db20ee0ba425b908d1da642922f1c30b1d361dd43a88bef116222ac174885f10ae4294366869f29b6309a2e1c16f06163a6c28d8091180606ec1bf87750082303c3a887670b8622ac40a83f708323b9c3c68c2b0d9a2f6c29c8ffc8b87170c20c8e33103a171461386f50f1641dc2ed84b72121171635d86b918321a0c61545c39dce1e3461586f50d72309a28dc16f082a28b20b7c16f0b6205bc28d8041082224dc49985c30b8a4e542db89b5018233622e2c3e7136a4e542b185810b8a52fc66c45c58ec6114425e84a08b8724dc49983e715ce4bf44da81610b7b44ec9ca416f8a3610441ed84210ac64be4494892702de2d522c9c563217652fc24b84510b01146e20880410a3616d458a451b882226440208411082a50f448484110a3601042acccd90a5f16c4586451b8a3601042088b248a37158c0b7d0bb029652fca5e85270b0211440b784a0841b0834a6245118206404a281d3a3006618d48cb44e98e962cc2272c019295511262509388887f04b485d442180824e521b3c5dd01f50d863b1833f8be21e3c8a6820d03490c762f98bb2855b110419f92e684330d34220420b8a3610fa0efca3d0b5628d2046c8c711dd022617494da808f00bc00f815c80871d143a1817d0255010620a8411081a0c2c021844b2176410c0ef8041122e2464023852e8083077c2068411082a0244021820b0822010c339808900820bc2044c1df0086410c33990bb08961054208840d27264b7c0aa804729da52fc06a80d70bcd010604483db0eda077c2068411082a02440218673176e42ec09690430ac60c2c4ac890f055a4ffc4ee83b7142e2434a7685db03760864210841f00824234174808d0faa202c77081e10532087c04e825d0c360c8c1b08fba811b1d4443088c50eee17143be869d096e1b343579276808306ec3a88819103a207c40287d310be23143bb82991dc207842e2877d09ca010407585110119082e82190bb0ce6112c2b18a2d1806252c61789470376011c1568b6726860d9a023d393232e055402393a283bf02242068411082a010c85d867308961d140ef802701a603544a58155088242c49ff41df841618d40ef80430e7a47a482184572176112c2b184e90065082e0ef80430e7a47a482184570822105485d844b0ac6082c2818637047e44dc12694ed063a15648f394bf1d76186c22485e28ab30c7482184572779140e39e91e90ac6426c274c1190b3a137e9de91f68417115c01486490c6d077e021904301121d44231862d0c4a077c49c8b311281077e39e91e90e8a42ec22581de8113022420884150086410c206809116262c2426f8b1f0e962424339890508c62edc58c820b163a4ab43248b1689bf282c0dd8b1f2176112c26f81552726256226fc909120a) (q (ReplayFast.packedGroup 6 0x6d491d416782ce051a0dbc1bb0b35059e0b390bb029a1fb20b3c14705a61e540b38c7318be31bc5b88ba30d8206dc40f94b905d2537436686d30da23194a6d8c6a836f00f43bb416788260ca41698795007a2f7432c8167187a2dac62186c1200e52e41748c4329ba1b3436986d1187e536c62041678652104c32c879517ba1d5416986010e0a059c1048c5282cf00f43609007083a0e142d785a70eaa16ec01e8899297206d43bd81dd29ba06dc0dc8781101a145c36983df0bca219479587e702ce1f8c1dd477ba7be28c2382c209150d18061948c5d16de1c14300841d117a17ac82d850921ba134462d465984122e7a300c817007a30f462e8b6f113252e40ee81b505d21804121877a8653104c3ca819b05a600f45e98b55179a2f645c78bcf0cb21b04194481d8dee1be4072419b96aa066c5c74819a26e0c1a2e5c6e90b9603c23fcc2a7069d1e563ca87f9135a102c3c281468ff70e3c85847958ff21e543fd89ad0082200e76d84168ff71e541ad87fa8fa31f441d4467b81e21e2c2e5c5cb0cf51c96392878c900321bc43f934a8ff726b43fcc79517b619cc2da8bd08fef054c0a087f58ac61f6a3f9c4631d511fc63d3858286570cac3c547ef829a42e23f6d3d117b51fae29b8ffc8ef71dec35c8c5a8efb033c74b4147828e2f6a380c7610dea1e4a33fc0d101c208da300c67f0efa30ca2fbc60101c90dde2fb878e84471d8c300822286470ddc19145cd886e1c020a3cb5507b62c3206cc2170b45014e9f78ed9028e08c42c4861b0c2a014c27b85cd01b11fa607f80b2802f005c8e4463b802e18ea2f1c0170bc515ce00b85728bbf005c2ef432b802e0caa2fac0170be9146e00b851a8917005c2454593802e164a281c0170a05125e00b8496889f005c22743b9802e0ee2143c017050d1f9600b8aa48483005c1204187802e061a060c0170181063e00b818e8fbb005c91a47db802e4d9a0b0c01702c11f6600b93b880e3005c03840e7802e039a3ebc0171e611f4600b90f8800f005c00347cf802e37623e6c01720811f2e00b93ba8f8f005c84d4233802e08ca114c01704511f1600b8ba0888f005c2234295802e0a523e0c01719511efe00b92bc8f7b005c9b447bb802e4e8a3dcc01726b50e5e00b83968f6f005c88b47b5802e421a3d9c01721151ebe00b87be8f5b005c73e40e5802e0392019c01700651e9e00b8e6a8f37005c3cd47a385c21c823cec43120711e6e2f890391f1e10d4119854f046a18623ccc63326711e569ca80170ec617c47c7892906551e161c7843121611df636386c1186d1dee35d86c118d11d5e2f69475130e175239dc34501e11ce63648ac286f31ba47a4878b0e7e1cf43b285d306f250fa115c0170eca1e3c21c822a8d5b1ba42f6869d0d5a3d2439f8765287e0de4a3a472b870a188438ec2eb02f11c4682a85d48e0f1d043a2838b01e23b24a1f4705a51e313a37fc2f5015a007c75246e58dd23e3a371c62d28251b862ed90988dbb10649cc45cb868a51142e5949c8cf740b433d943e8d3712e407c45cb8e7e2ddc2e590328cff1b0c3638c5c804319fc39f80208cff133431386b5080242da33bc47308f600d217ec0a709f900ee00b803b08f6461a01ec03d0ede2f72010c017081e53f43138021002500f63b88bd70dba189c33f86770ad61d8c2fd92490d3643643d89503007a0bf2010c02108fa0bfc1ff85e28dbf31149b78c5e8dbb19fc2fd867f0cee1b743748a9c8dbb1a2c34dc7610dea1a6c3c946d9802e15cca2c80328d5b17b43a1873d0ba21a9c34e46a587f650fa01ac017090a42dc0e480348d471d24203c0171fb90bf617e84068d4308d4a0c469d8bda1e2a34dc67708621a665aa8bdb07b6102c586469788da2f32346c01704de4d6c31985e28cff1dcc5e7467b8c66518a33bc775171d14162fd859c876711cc2c0431b894e38e2065c6c701950c263a3850483e316ec26941858e8e161a06dc5eb2319036689881f081971dcc3cb406b8d8e187c98d40698c3e37d2033c40b0349008e6f98dee802f005c482894725aa50ec011806700d20d7c0359333218e17c496f4023928e19dc4934017802e008c47880cb121e0f7c4a340cba8621a42032c2c51a7d008e01183a700ca235c06c80cb1b8a0612032d23700ca005c011892700d6019c0a68fe3220606c474c835c8047005c06d80cb00d20194173841106e9005e06d80d900d6019c03289270cf624ec18d890f25aa241420589170876005c4a6841d004634b46f78deb0e3212ac6f84023924e0c6c96a8905121e102c48b8017129a107406c80db087601ac03480651be60ecc2568d4a802f0c6c487867b12764b54482840b122e0e1406c80db0876005c034806700461e3407886cd127e0c24311841111fa0bac35f817907620ebc6f4431b802e251c06d80d900d2019c03283d107960d7c8f1943506f60e3c482943b0882245c1f288f10cfe1e2c346893f287e52741b4831b05cd1a360338069079610643a585f1287a34cc20a88fc8cff01a4033801707a20e3c06d83cb01b211041af806b0f12168a33dc01701b60364035806900ce19ec48783cb25ea50d422086ef0d0119ee4a383df0d0e23c233bc5b11265005e4938947019601ac0338065002e1dac48792d507be0f8448288f111ae104420992370362440c056814d2046) (ReplayFast.packedGroup 6 0x2a42418c83102ad255e35f86b9157925465ef84b917d9253635f86bd1561251e7c788c70a3e19fca11405f95662fdc5f9805f1725250e35c893f8d7a2f9a49dc98307ce2a42447c88f17d524d619580d7118d0fe65fe83f9172d17de30185f692671e5462349318d7e1af454f492fa3aa1022495c411145122d645a897290af42d48b78857240d249e205898092334a2460348978b6e531a26fc62509bd0f063a083c086571d8c195484d909a225a48bc6c123e524562a48500897b1d8c25e460b8e96182a487c56726c924363a89334865f1dd419745298ee237220b1c77502c51116017844480eb1b6c03a41ed8a5207b2223c743088d03d63b880f4920b15aca64403ba29200ea44ac6c7112923f645d8c2091f70e1c9e248f7809e333a478c8f10b5e16ac4d648f1936216dc5e648e7a07217c4306821728c118063b387450c021efa411c80d09aa03840af882280bb104402e448980ae12223f3c46b08d2273a106d0390c1a0834a4994228ec31d843f3405d8d0a0172471c74908aa15fca0f45698e8e15a42b387b9075123362d585b713c523262358b72915311ac2348ba6913b158c85d844b02821f6a447c8a9156101be9c58bfa80bb1a1c037805d070e287a02ec05d01ba1d2c205888f113a23341b088ab102a232446bc5ab05a5233644e805d181a169c5fb489d86b601be44e806f119a017419f8794919b227402e8769070e0aac1e891970c5e05f4037894311ad23264648b7a913b017444e47e78fba1f9a19fc5ab0b6e277a10cc62f2671017619f805d119a0e1c3b482ab079a0f4410b8219081642e47b481a305cd086621387690556145c1c383cd0cbe1f741e882170f72413420582188cbf035432f421984321a02466c05d067e01ba300c49d0d0107ee8ad856b0fb501be20583870ed20aac1e683d1042e3da49d7844101aa01bc0a8c3870ed20aac1e8817d21ea1ee2037d0b91e6e0b9a02ec2d3067e01741ad840b0b5601bc5fa87550da2220c5c98ab327160ca2037c35b17f5017630082d3067e03743a5806f08162f143a588ab102a16ac2db8985139226744d3805d13c501be3b381510ac642ec225858102820a7415f8a3f081607ec06480d3011608dc041806f11d2232c46888d3036e237a0fdc1fb0fb5180619f80dd0c02102c1ad8bc50e96221c45e8c57173e2a1c65287551199180619f860105a502de75e80b70b4518062d885b713e6262c4f6841b13d10cfe19f83870ec20aac1e6843926ae238c2f8860091c70cfc3ca82ab070e4d5c2df48d78f72235a470c74726ca238219fc40b0ec20cfc471835b164d238e20588e301ba275c81c860d041a084c9ef84e71f1e1b343a58ffd0a5a508a471c7950ce616fa470c38b0b3603143df48d78ac623fc7c083a90c5e166a2dfc5b10b7d233e1f089ba91671d2c5e288ab102a0f8445989c083cb079430c48cd883a4372430c861184a2f9c6008c2d1056307a464ccbb19862b7c02e8bae8b87170c53a48ad915a2fea463d039212e3e3a462c6031fdd230e0e385d6918300942ea48bf886a531245dcb6107b62c62413d52f104d22e62b590df0ba241a497685a0916722cc4cc48b78436085c2d048b587c2285a456c8ad156522ce4dd898300ba2692456cb9300ba2fd2454cb9100ba2f9216fc2df165e3052453c3df14c1229605e828c91473a9c884471d870a1c7218cc5eb06310fe61c282eb03760fe244ecb6507c226f244cc4770716166a44bc5f30631224624b90ba911f1dd43b88bc0911b223463486bf1595223635c86c51591222e1f089b69113119c645488397e222062d58bd290ff0f6c58b487b8b6e16ac4ec486d881610f2435c249056901c6379876506ee01c2434c22f02ad08463a2821090cf15bc41e46f3886e1bcc8dd470588ee1c12432c56910b1218e5f386cb157921863b7877119e5216e228863a90b309fc13880328cfb1e9c33e48578c5218ac2cd47058c4a11fc38248558cfe185a427d2cd162121362b1831c9097189c9c94849a28630ec358483f82fa084241ec76b281520ee992802490734d0476f483787d228023d6c7ad0c520a5226fc62909bd20d629182f4906715342a280e484770344070823a90633b3411743778eca10e41bb482fa80e26e2029c40f00a520ae35e84b9260120a67669392904f27a42d389d8904b00c400f8288904748ec291880c904351143594817835a06c40248e86901b1594a6447e78f4e1d2210ec17f04391f8e2b287488ef752ec01947058f4e1f2a217c42d085e03921e0c7470782168a2cdc1530b351a6634c85830b0211cc24b46998ace1e9c24b847b0b1119f624b8582837f13e40df84fc8cb319f42d046018826138a276c44b09d91796768861a89db121482141d18aca13b208dc11b03a1001e11a8006865717c419545dd8f2a05822cdc1410065145e1c9940289db210c7fc442784f6030a1ddcb5507be29921b3c56d0fb50b4e34c8208840b1074a0a85dd03760812104c16717b506e636484ec82cf0b4c3a58795007a066c0a38bd317ba059c5aa8b8f143a2f441b38bcf272a06e420888ab0d922aba0b3c79517ba2f4c169819b02ce2d545c78a1d077608245e743bb8e9600f407d81b70bb61b1c5918bca83b717ac0ed432985d6109a0dcc41d1cde205444785db03725242169c413028d07762ee87808373)))) (q (q (ReplayFast.packedGroup 6 0x191c871846d191d283e268880c940b1d8c37d92ea86630cc46634a018ee61dd45da49ff8e8a132c3df49ef99e24d2467349ed860223b24f4c4d1145503663a08747043603624f1cd550be9276e31988b71d561c2a265c4cb0d691ade31986b693b31d343a78cac8b5327dc65b85a919a9274e2368cc093a3274436286c30d822b4a4e8c9d115da1b2c64549d18d8e1b2456b47598eb233a24c5ccc113f616a466d49818d8a1b24673497f95fa33c45e38b8b198245dc67b497192fe25c44c0898b131208144c749cf8e2e2f1c5c594dd19ed22264448cac939b11a42358c7689db410c22a84ec9397410c0a091e708aa471a4e3d043138b114427649bda036255a3acca4319922eec0db8b828eaf1d643ab49a78ce20b9a2e6c5cd171112c67328c970a66336a253c51d0aa9128e4d384a3094e12c472c49a79caa35942558e5092eb3e3c28f88c692b725d42d685b71475255e3168954929b347468b84a703ae00044a681d91b85255695183670065254e86c903d215d25468df82c6929b372c2538dcc928718b447f4931930a24c24a0c34f01c924c657085ad131914de6378c390a6e3152495c0d105e9246e37386e28947359c2518d6890c319ac173481b923627bc29a89d08d3f516c2694227a906089ca2045cd89ce33d46718a4717861a7c666431b90c20c6c16585cc8f3727344e59467138d0c6e40d8d5e858b0c6c162879b1aba2db42518d5a8d3f1d340db45cd90c21a7a287c5cd0a1d246e299853913a524061ac87c50f6123b600186b0919323245ba48e7868e0c0245bc6b10d66026c20348b380ae21a2456c057090d21064ad895312362404476892112a903ae0758f768eb30b1416488408eaf1d5c1688758908b32f42338c9486370c6c422488f805e007c0ab487f85a20b3c1648e148d3f350c6a2869f1a7921164228d5290fb1d3c0054861859e0b2470d8e130d3e3862422cd4d0946353a420c8411037358c34f8d568f370b2418dc31b096212ac71b431b863638ea3acce291c5e38b22e6cc670b991d5e6a38d508dff336c2d989fa8d432a0c25c8a848d3b2eb41758adc8b9b318c638454b85d62b82287cc6118d9076e3b5817703b508ae2f8822a857f1f1c3dd919683cb42ec821905b27be17ac15f8c8303c90b661bb876505b217b434e87110a4a13543ab802f03950b66218816e844b1d9434e414786ee08942e687bd0d42039202fc05f028e2d8a0b3c14708264dda0a3c14700be2d642d58b5480c3118c030414791660d6c02f816705b21d2c03686730a1e4c844498ac504ea0bc40a389a70d120c0a287c041126107ae0f580ad0a96186a20dc34b0f19059e02f8b5f05b222cc28786ff00be1d2c209840b0eb21e6c20883f9083608f40b3441b95422dfc20d8b7a8eb31d2c35d8771114221cc37f805f0eb11e6e20583608a1f4a0c37f930b0e96143a3accb5729f22d6237fc8b306b64a0c2e286f188c6410a2abd16f240e42d409e814b0f8d14c613e90d32191143e11e814685b3017c5ae82d900be169c5ac42d991660d6c4e74185830a0ea202fc05f05b2143c5a78bf48a1f017c4a088b3030e4a6a282c56b0ec614121d7c63f0e6a15f216cd37700bf22cc3a583af06b60104298939507be017c47a8a4b114e0cac1c28d33083a09e202fc3af11660d6c020853105b2255c9ca83df00be017449a874b0b562f646338b8f29ba2f7216cc50f008222cc16c83af06b60fe4593405f925a29a4195805d115a206c02f453188160eba287c413075d130e2ed8598875f0b641d78041139e130c03689988987455c19583db060621fc178841b15210ebe02082d911660ebc4e783f9a16615242988b23046a1bfc26143af85b222cc76d89b913790b662878557008207143b8874b07f21ddc40f82d90816223a16cc50f0aae01043ac81c50ee20fe41ef874b115639bc45087a1110a21f437882d900ba29e42e189a707750b6643089c5134e43741d782d917a90fe637883f90082143c209892b06551bc61fc850f082622e22abc8b307f2143c20988b900ce1dc43a583df0aae1a24535827914ce20ac3418a708aaf01044a6874b07f222cc287835b08261dc43cb887107be22e403389db00ba155c2d58bcb0ee253e45ff8c1b1056304a2abcbf112a22fec2ab8dbc8a1f266428783f90ce6250a287c50f13b2410c231884480cf019c06986f080cf1d8c2f880668de31d8ca939375207217c43cd8ff311ce1bc445b49df87be299a4edc11514d253e453349d9a60a1dc43a583db0f2e2c445878b1710e253e245cc5eb081622e24e2cc05185a4cac6114999a61616ac0a3469788d21a5a4a1c9430ee21d2c1ed8887161e2c845868b1d1126269a422c5c510fd0fe69ca89d9129a2714459884514462ad43b8874b0eee336440f814d081643441fc4845929a1dc43a585b107b622844228b0d029a434485f8463133228724ecc411139f33642d88146938b104c4598edb137b33642d3930a93770e341c5865108ea11f401949b9846242ca4d6c7e50e41269e368866293332abc5e78bcb09724c7a495c40b11d5233e2d58b0c916722cc5b188cf116722cc4cc85b716aa22ce47883e11256260c35f8a29081626b42d889b50ce622ca4cec62511fd261e63c8537194125ee23b87be92f33a940124977a40e42d40a7813f0f8d135e26b951104c2) (ReplayFast.packedGroup 6 0x2284458877710e6214c40f863f0afa1cdc1fa8bb08def16ac450877710e6207c31f873707ea2e4a34ec311113e38fa24dc413081610f420886850412296c0a480b514360e8c305901b149e255c018849b0a1a14264e885ab1471126e23488ca831b11a4454846b119228dc64081b718e900de34281c109021044209840b0412296c1d1862d087a075444783670ece00dc3a48e730d6a1ac437b94c2806f18b480d82bd0ece25543a483e3009e15ac173811b145e4f549e98e931fd60c440c6803686cf293c43d87e708d226aa0e0c509217506263f687fd05cd0376208818904fa070406e840b04de0c1c5e2805f04ba10f4104953706ce1a7452688a110c221cc8fc8a9486cf0624137836722be09ec24d486181ba2f1475447f197760bac57746ff978a228c5234657890e1cf408841c18312070413e868a8abf09ec137849b874e1fc21b3c18904fa126c1d3826f04f60e84345841108160c1c02f843d08260824a9b8657011a005c242948b06cd126e208818904fa27442098afb0aa209ec13783a704ba102c21e81c1108a21845328a1b0dfe1e5c438849b14fa2f4c2af8bcc90c323942c34845890a522c3e2863313b507061d0827b04de26f20c4c18922be07041d48745137621140e083a906f606248af88e10d16102c5e2805f08221a14104860b141a2934a9b879711a221c427dd19309f521160e083a907161d140c4915f0822104c20589ff10c221144b789ed0d624f5450c4845882610440c4915f03820ea44ff886111c2102c3a2838b108921863cf804d00f65172422c9d703661df41808e930253218435840af899a131c02d80a7015e04a425180e510374f544d347fd8f3e3e7c28041c1a72a07040c488570d15070634283a30312457c20884130ece14240e087fd13ae04ec0a4836703f600cc66782a50f3e39e417347fd8ece1a140e089d7029226f423882a50fda0b9c3cf807f0a0213fc3fe87d68fdb39e41ba810d0a0114261d189430a111bfe3a6898713b112be25784a99caa12a472844af894a12bc72c46a9880e1aa404c88b68caf21144bf462f8d0a0d64285891f13da013429bd3d505cd06260c483a90e8e160c9ca4189881610f40c4805f2a6e18bc02f85510e060bbc72f84b1896214da317c40b00be54dc2a8843d08221a141048509090225fc5278e651ca9142602f83a30822102c47f8153028218c43ee862f1d56035438441898816104455681890d16189c1ac805709064c7422989da893743644d0845d09360b1a0c4caad154a1544205843d0822104c0a68153028208e405a868b0c4e0d64a7e84770b36195c2848083019a057c7f586ff1c1a36d4702818911a51bfe29b8e650dfd142621e8ab512a2142481a8191137d195e345895306b2189c2a8843d1586020c16e870b158e1fb440d85b11cb238d472f865713d52b1e2db87ec9587154421e8ab512a2142481a81910fda206c72c84ad1ad12ad607180d111da0dd412882e6955b0e8c4a19394954b102ca9b819b14ca0534002c5b7000927864fc89d513ea10144f04a23997a331465b913915c126ae1f08b56862338fc71183111b5d25be385834114460d2c173496d9f3e186a194c9f9135627d44fe832913191c263848099087a25ac481892312de25b4a9b90e495472efc57a8ceb19de45dc5c24aa1997a32dc36d8cc4953f11ac2a544ab9cb6397c2558d6a953b1714675454b997a152c5d84a7594ea32d46594a9588d632f2548c27d06b129365dd8ce917062bbc5268cae89974d4c52341118222132a4edc2c701c627b2385c0cf01a21c2a354c703080e1aa406a89da950b080c7548c1894ff18cc51a434186820dd253ec2e309451a763a6869c94f7539ca7294e894eb330c65c8cbe94cf01fc11a81b094c31dbc7c54a158ede1dcc64f473984ce16ac53086c70d922b42323c73918661b2c563455f8c8e2854886846d0abd299652d819a806f35946d79129006d298e5db8ce319ce1ae43ac4a5190e247ca527ca4f14a232ba530cadd0d9631e252ec6c90d8e2ac2523c05f2a6e291a51ccbad147232c464d81b716f1296ea9b85ab00dd1a763a78d090d3a32aa4c3c74f130e3442523cbbb1706338c1c28a4694ab438c8848cea94371dbc3ba8cff14362ea404f8aac908b12042a88e651caa39044228a4f14a21a72473c6b511ce1aba528c46708d63232527c46908d631fa526d17719c5291e5dd8d3315dd23464688ae0924b399429b491f86b21f14333408d9b52023248ec9f9135627ec4c690e513f9246611c874d1232340a474c2390ede2b9468248e58e8635543d348df8d92187c51d48d383b225ca03cc43d229201e2468ccbd1a662ec2465c46b17bd06460c8819f1a5901e604580d701a608e430288cb031a01e46ff891f123a2492465c8d111ca23a446988cb040a237a51ecadb1019268e02f89ab13460e1402f8005131a26ac4fa89f90e9a34ca0c4cdf1031238320c6c18d03320624696418d9bbe063469b49ff87121efc08889fe94771d3497449a1894240f486c80e3104104de2db85b31d3a335466981371909222e4fa888b134128d686a86ae946300bc4f44a2f81be03341ba4a27901e25ca512c0df019a0c0493586b1057641841734a2386ea53ba50ec66b0d6104a606f80e106020dd4358812905cd286673982e6942f47e48868cea942b)) (q (ReplayFast.packedGroup 6 0xe9c34482090822104c0c6805f060e065405984a3207a503439087e90322028a059c5490a9e064405980a2832b04640d090350c2906364d08062823b410c4eb40f38d0e000a057ca4f015e278206ec915149e028c057cd65032a374a051c98d13ea2754234831080f7083c11b861a80e706142c3826f04f62392037c06f2a6e169c7a68c10807318d43544037a7aa0dd2001c073081600e40cd80370822082413e800300be31ac446850f18ca2b345b88ba30c461c72039c40b0072082413e835900be2f6a031c07b015d016e8088657090100e601c827d023901167288e571c4636bc7008e311c16018c0514039806e0374205843d0822104c1cc82bd00b6000c02f818d0e060bbca9b8e270d1618e403983a91bae1d1c3a080451032390c122826b0fc21f7c3ff87a500721e7c1728db70926392a01cc70305de344c5068bc51ad6065401c922301e6273a094c47f12f501ce381868b05de104450684130816015c03981290f3e3acc6db8e110c2a48e470381d9145904a638182ef1ad604a40e08e8b095a396a0e0c4ab08a2128449584828253436464184aa80e7015c1d18187028215fc0c487c70e9235ac0cf84b50ea627ec16189fc80071044205811d0c4e000c1d487470e820e2c1c6862e80070474313803701ba10442058003215e1ec4163870b068239cc28f852b05ce3acc30b400380ae0e8c08e8073006e0374208840b08a6120c27881290c4e070400186b104a20bec1738e930c35000e22d80030542096a0e0c6270a1614dc4f6411d806e1a2a039c03701ba104420580730d16355423c847f08ee1efc1d481890b362ad408e895080b700dc205843d0822070402d805f0e060bbca9b8e570d1619449838629060e390c2a58467094a396ca068be8838300dc2058411030a054c0a0805b031a1a2c3e3865080b700dc548868a806f102c01b8685041100de01b805f08222834209840b00b6097413e827b03f6182c11081c108c6121c24a86ff0b9907062058413082200dc02d825d04fa07ec110827b03820042110c60b00be293c4308a468383016c205841101ba00dc209825d04fa07ec25b81c107421d9c8d8850c8383182c02f8a0d0b9a298c0e08a9f250d07ee2058037082206342af805a83db15a42c141c180be54dc4308ce319ce1954674418d80be035406b870880b70374205803700be104450684130d0a0704305805b08c606340fd83a90e8e0e3451581ec83f71204231860b08222834209840b115a12540f6c5cd0b8a298a0c6cc8308a622b424383a900361d1c3a0822125ed02de2298c8304424b4c05b405b8d0a0704305840b006e017ca9b8411141a104c02d818d07521d1c1bd838d145608f20c6c05b0d0a03740e0840b006e017ca9b8411087a104c0c6879f1d6613fc5278e531b5e2fa42708e55020e129c30a418d87461a14208840b08260e6415e818d03da060c0a4800d09fe293c6b28daf0a261ea440883ee83db1a140ea830703da013c27f8a4f062224c20f6c1d5060e055c08c811f0322198448e418d8d0a13e45278d65096a395202dc6850382182c205803700be54dc2088a0d0826026c02d879f031a0ea41bd81ed0a32041c2aa81fb00fa0aa43df41fb80b6102c209841101ba00dc34281c10f3e07b408385190106007c28684da83db017ca9b843d0a02293c97684a8831b016c06e803707460124759861b1f3e146409d81fa80b7026c34280dd0382182c205803700be54dc2088a0d087a104c0c683a906f60e340f684f300b61efc22c82a50553132411ec5cd14c608f446841ed8946088475e418d83820374205803700be54dc21e841108260e8c0c6851903da04ec0a481fa854b017ca9b843d149e02ba0fdc76703f64aba0f6c519111e130426d418d89464bb44d38e790a0106260a681819d6625b2094ceb30c35033e2b48586806f406c01b826f04f60e844ab40af9ca212b46b2407b896612946b340378d0a070420580dd041218b480d843d0822104c01b83a90e8e1d041c5838d0cce033c4ff84c7099a12ec03d807d14b602bc73f8129045a08d440e80e510361b8a094d3ab0c2d01ee316807b0252082452d862d087a06241b9804d05ce28bc9ea8e930302065c51341898412296c316901b0d2a194c21e82bd015e38c43cf869d06020d1c0c6407b8412296c316901b087a118c057879f00f6082452d901b087a06240c6c62d0d620c040e1880f12b5062640e85f303da2172067c40b082218b401b83a90e8e1d04333868503820374104901b0d2a10f420982bd0902062452d82a5019e102c1048a5b0c160632152c62d02510636240840b082218b43a387410cce10f420889d10826102ca76905f27be2edc747818d25c212bc44486cd2125062624082090c5a406c34a843d06ce296c06781299ce62872067c38d0716194c7188129003e062418080cf01c6155411084d28313388c71f869d294a1fa472341299c620e2c32980b50c021c8c34e40378d0a070420580dd0c5a406c2088413006e04444568129027605240198471054a1fb4173879f0a0253b43de41298c5a1ff40c482a91ce61fb409441898ffa14dc0c4403788160374342820903820e8c01b8149093626f41d1862d054a096c1748413081610f42088685025a296c0a480b5143604ec4e8860b203607ec3ed855b07ea14243ac43f58dee) (q (ReplayFast.packedGroup 6 0x49bc0e982e71f9201ba122d46309a61e44070904e847b00ac07ec637232d02ee507859a80bb03f41c3868b0ed20aac93d805d079a085c31687490b1e1a0437a86f9017508861c383cd2172102c7b481a08417125431b919483fb138c30a817f29e907ee3b284371ec107d62c684e283db047c41e41eb84de15cc4f487b883b30ddc0e0c5f109c506861e8819da4820b9a0cdc407006646c435786b50dfa0c020cac1910c6e00cc3a4857f2821005e2b480170e923b343e8419188e646c4008418d880e465a0c4c61f0cb9061e29582c681fb03f4001818180be1a2c09bc6f51f1d047673994d881fb2c9c1ad840b0b7e082207dc7730eea2e52079c6e90ec60b3433d40ed81da1b143648c1681db2af43608ab681d30e143ae874d0eee1e048b8881f0bb6156c996949081bb127c4eb40cfa74e0bda05ac76f0ee63342046c5190d5d016e3a68ef4808b309c2018abe807f391c2bd8dd0804743647fa86ae800b260457e86c115dd000e00186890826102c21e84110006001401194ed016a0234022818301e6016c3cf8a1b00fa12043058209057a0b8c16e82e5007e017c26588b9149e36bc7118e47062a2a9c57f8aab141206dc571403f8f3e12041048183087a0e6405b84af0e3203741d4905f27be033c6d78e231c8e38046e98315007d03762408209087a12bc3cf813b0982068c759815f116e16840fa80990f660c940678daf1c62391c7288e5701da07f2067c2090e7210f450d860b149e12942d58db11c4a392451c83150d2e2ac205ac3f922b2152430d8b23016708d42f780e71359016e104870f057a120407d8063016e082c02f926f149e00c40158daf1aca0c1c3f2851301d238fc72387ab064e0c3c79d4023811a000c208840b0d12082430580450046017c5e284cb149a1e5c43880f314462a8c23591f28047102c2088003011a008c3448045041202cc002843d0d0e02dc037827b0742016c171806280df0ea43a387410e8a0e2c1c681111aaa199c01984c700fa28943f282e71cd24f8415d404594b60822011c0030d1203cc2058411011a01bc104860b019e0234205820901e6001405a8eb303461044209879f00060e9c0378149074602cc26e843d016e016c8c3811b095e0b7438c8045150e129401140b580061a24079840b0822000c046806f000a05241d1843d0412182c05a80cf80be2f142658a4d14461e5c551846b14a102d605b805b00c502ce0468003081610f42088413016a1a24240820914b602cc3cf82e307521d1c3a080cf1032017c52780fc819f02d4001800501660b8c1d4838d01e601fc03e840b08221a24046820914b6120421e811c8167102c2098411000602d4344808d0412296c2408005087a02cc34381b3035e018c11d877d1072109405b93b4816b104c04680050006102c21e84110276052405a86890902082430580dd00fe1a1c0378a1b019e047605b84af0aa6035c07185190dd6511412040fd862254ca06ec0f3082610440028149016a0234001840b087a1204104860b00de286c03180b7019f017c5788a47149e01a205bd0d91342028e0188a7e811b001400180a3011a45640c3408d814600140a6840b082602dc04682e30751023621e874511c2355402f9537011902de2058005029a104c0f680b3811636a40d440afa822033a051c003000a0534344807909ca07b203cc14d0b11001603c80030d1202bc0028411082602cc2a480a30f3e01348e240a38006028c34480af016615248ac840b082203cc03c8005082642cc0e1867f01fa13f42298487003a006c13d82bb07520b9c3a387410e8a1f9451280b68167275c03cc003014602bc03c915903d901e600280a3015e11ec487807924360b8c06487bf075101e620580a3082601e40f640af800a028c001868909ca07b4240400580061a2405980a301e6000c205843d0822104c10489d7000a02bc2a48df921b212ba057c209000a275c057879f041210f417182e501ba36bc7118e47062a24c206ec367041102be1048005087a018c07d90d9041612840188a7f00be02bc183825d01b903ee3f49255016a1c84251801f207902ce2c480a38826028c0018689019a02cc0c4800301e60e9c051868901660e8c20884130816082402b843d000a047401490050a92186c0f58b2300f613f40d081c30cfe1edc2ed81910e4225cc9d386ab021204dc07d898c826f346c6d384b51c8103ee493898f01f6262208ec14100ae118c3e28209000a10f44268feb1396064439e8a3500be27e42e289f48167028c20980b3019b223c45640b38146015c07980030826102c0a080b31f8a020c06680d106da057c7f58e890e424e9c2d08fd50c0a1f143558109147902ce209840b087a104407980a308c60824002891911d205041d383a3000602cc802811d0e321c7c27882e7101a39a412a86b100be132c3ac8069914201a454e411d841200142bf811d026e43644958e88826f10f40c8888b1232167c2d08753061604dc85b805f13f20ca44fb86db13f904de4b886c9026e27c44f381dd13f904de2d889b4823b10f4002891911d208e49e5903521be338408e888b12e227944b989a913e6267c36481b6823b0674a9c40b380f2050402b859b0f8a11cc22a8a7f026e268a002c0052a6d028e08e81810816000c3448209023a104c82181d5111e03cc21e8a5b0816) (ReplayFast.packedGroup 6 0x1cf4314819f084e053409d803304420f1c75580c9281e0b742aa835d1081067e007827d02e2102c0ff822f260e0c1c328873d0d12042c85c83870826532c11e822128f20b740e28bc50e96275c4e4898503fa346c45585db1cde067c4668c0b067d067e0cf879a847b18a4411823c845f003c13e817121720e1c117814d00ae1dac823422f801e09f40b890b908265084007827d02e242e402b81ff08160e1c20984770282208c8cb81e991d61f1a085c1ff001e09f40b890b9070e104c205876503f608bc3448651260e1c94314843903d2042c1a08427029a04ec3e38eab078e032442083750aaa068416e835c868307fc007827d02e2102c11790b90eca0e1c0fd86890e4a10e40f4810b260e1944209834109be0f0c0d08375021b3a4c086942313ad0d9e3a1883c868318a411ec8eb0b3508be0b88387001e1d9422a827d2172015c241857f0c921d220ffc00f04fa05c485c83870826102ca7e8a910c4e020c42b876b00ae21a4117811103370a8c9ab408384fa42e454880570826102c041814d02764c740ce890081070e1c13e90b91522189c471876500ae1a24a7e84132842096c23b859b12a203440418ab482e3102c007817104fa215c0018361272905c62058170831f04a47074171801e017c313827d152253f400184130ec6017406e88990afe4b8a06ec0570c4e53f498e8ec3031e247a02ec76307521d1c27a8667140a46fa007c05d0d0e102c06e8171070e01740cd800f03fe00a411e41ff86b6104c3b5838703fe054c0a083671f3e0d041bcc0330f720a8c1bc436783fe05040a980cd08261dac1c3820b068300c40ca420b8ed60e1c01982a3079a0d9c1e841ff921e1092066c4130ed60e1c379844d084213d441492af01ca1f9441984fd09f21e7c053847300661ee40ff400f8826066c06e817106820f4c3b58387019a42e4212843704f646c422a800e819b223c0ea80cd041607b4667804f02ad10de3b58387084a46c40df4425a17220a43dc43f58ed60e1c379844d084213d495781bf10660f4e00c82c2868303740b880b905460a9c1e9834121720fbe09d832887a705c41c380dd033602e4151820b084e1dac02e844d08424abc80882c3054e20cc27c43cb85ae42e20cac153028206521bcc71f05cd0dce1bb8232819f0db4067419b82e20e1c0e0819a86cf05fc15643478c3a427a0e0c76b09d9066e0b880dd0382066c478834184de430c05c8177054e012c9c381a910520ca20e0c41302e20e1c0cd82d726ae10840e089d68337066c0b890b9070e104c06e876b1052088415182a70652223c31b8e4f13ae07f49f8858d21810ca63b58387084e430c0bb865f27e217d40c7803308ba168a193d19525fe2412192c65f0ae60a720cdc0dd03360172188c5f12735066e3ca819b061f3e3c2f887190c25066e6528a7b0b62273427440dd81ba066c0b882fb85ae0bde13d826f070e1dac4f183d1079a18cc0be865f0f71002632f800885cb039c35842a5890a522c3e28a7e82570e1c86180b902ee0a94153813b0ade04ac20592d081bb066c02e8171070e42e420982e501ba1dac0ef8153028206442818099012a026c9ec88b683bf1dac1c38413081642e40ea8221033a0bdc38c81d50ed6077c04d86a70bea22cc027850085ef0a9c35886b305ee15343eb80b702fe47da0efc4fd09f2013c80840dd82e242e41c380dd02a6158c8cb863324d903760b8876b05ca0e1c209840b2172066c02e81d5111e067411080dd05f6064c38c86eb0d9a1d0c5db82a7111e12240ea819d299604b43a5830b218249040bf817d02ae006407387e5021e49bc10f92b706ba176c3238887116222f43e9842b03be2e947708c4c86170ab49f88ac12711064e359819305ed0bee7278a350d621baca614221870e104c1e88f75044103762b582a7053a430483493df01b9096e85c814102a6101c1c3841308161594518859b0546096c17d829d07a50bde16d872085cb05c485c819b02760a92161c02b090e5042088c407022200ca152c427070e430c05c865f0546101c2fa419d9ce63b249e9819d07950a7696893f10ba509ae01984d10481066e02e8171070e102c3b286f30dd23664078878b087209ac137827b0f46066c3d9883329161e5416b8517112d09ae02e8d9902e2102c1c390b9082609ac14e81530282063214ec76501e210e4374878b1b321bcc0ea8301205a148c07287e505ee275a135d0b90dd2102c1c38427027622dc739935682e3102c02f805d00061ba413587a304f609bc6cc82a502e21e9c1d3876320ca161ca4e8e7f205905c602e805f02e209ac15280030dd21e8c13d8d990586104c91285490a9a003411c87b9090e082405b8f7f0ec623142b7829d039e253445a42c381e6000a152c2cd000509ae0b8805d0006017c6cc86e908161c1c1d4841304d6054c0a088b7080e39cc35782a50586131c15488c50fc90b0e73986e905520d949e9803104890aa63908f9f05cd0a963748d9902a6050420386af116e102c5078379099e166c2ff82fb0fca0394283872084d7017c374876320ca2314079878b03a610ec8d580cd0ff905c602e800300be36643748763089a0b34462878b08161f942e5872108264894811806f05c61ee41d3817080df000c3749065118a10ec1a2943f0e86113416687630f16172c9128d990fca))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec210806f1052004401580fd058501be3748d9910661e8a034c00b09ea070403780a1001e1a24034406f8ec61ba4089810b0f16074c1b283a700de0aa2034cc1904c62fe450080690f290706007800b0d12028460c8abf0d9228043ca81c117f201a623580688383002c364876300ba1c1ca1f83a90223187412e8a3a8143002c2268763002e0d6c2b190bb0282054c1d1819124de4ac2005c411002e003c050835b03820e1c13480b9084e0a8c73981ff025a04ec0fe80050c16087c00888ef12c6248c4b2800b12cd00462fa803302224bfc22b8010843f24d410ed161065507f605c82a3084e0e1c00b827d120207f4314933883ff0f2c05c41c189ea003c050801706b60d840e0812d043a0014305821f03fe28b210fc00f1735087609d8149025a0d6c1b083a304fa003c500915f0f8e194497184630ab630ac0f7821d0e9e2fe210ec79710a215f45fc41ef8d8a2afa0e0c1c10d1507ae3ba8b9a8383005c13e90c90a621d1c3a0874507160e3423a847d123e10920c9c0e50bee10e410e40a18d1602843b2801704fa215c04190b909ea223c0c9819d845e19420c9c88f0eca11f4459836702ad057e30580051402262c60c85a926a21e5a0adcee5052d033e51d861f18410286345801704fa215c3b1808305f2275a041c27d10ae2a4431394fd08ea11f443483a900f71d143df807388fa194202ec33f0e76042a00bc413081601ec02e8003070e005c0398083014220a406e80cf26ad03761c381d5064d02860018387232a15ac3b5827d04420a9c230829d20d24302041c05d0006104403d8073025a003c00b856b0ed6080c04180a1214602dc9ef83ed02bd01ce0018387232a15ac85c826f04fa01cc41492ff145501ce001915b217209ec137876b070e0bdc34682a702fa0c94860401780ba000c3b5807b070e452400b814102a6037421b4017800601cc00b40dda292000c0f5825a80f7017400181c1070e01ec9ab813b019f0a8c153832880f7003c02e815b01ba101c0c9868b0006104420d876b0382223c15d825d04420a9c85180cf00f641142a380e50be605fc2d0407b819e01ea0c9c1c1074e01740018411176e1dac06e815b038204b400780a10256223c0ea8387044206740c9871903aa223c0ce83c70c3a1d0c37586cd054e0a3c133860b299604b43b5830b079e04640bf924102ae006407387e5021e087c5db81ef08a633a2050c00f00061044133860b080e0284450825d10e6088460c8b330251070602e8003082242e412e80dd02b62edc00782670549056e06e805d00061dac1c3827d0752088415182a707de0174001876b01ba09f4110828f08220e1c1d4812d001e020c5958561176e056c34486510e060bbc30e837918563ff429690a3176e2cac44388bd05de1c0c0e081ef0dc210aa1bcc74f0a96342a0f7c88706f221e43ad865c838332640f78c7319ee14d472240dd88b201740018411070e003c20d80dd03810de65df8a4502c6332a105c00304163e7c1bc40dd8ac603747274017870e42e4137827d04f6005a22cc05d00061dac2088387010613b2229cc9918e60c5c67740698e9a01a2203ca4f0dbd0aee5788bb705763062050c60b114221cc60c84070142443422e43c78d3e28d2152c60b11422a1443980a121c63062106c74d1fc9075e4f680e312a104a615182a713d901ce0018411010642e4137827b00e60a94422405d882213d402e800f01e61a243ca83c708b10176007820d00ba428a06ec27d0c5218ac2cd90b880bb13d4007805d06ba03740eb845881bb003c20d856304fa03740a081530f8e063c32840dd875204a42c3405d88a61a2c3b1827d0c4e2a4406e805c88a7003c27a84530f2a280460c8c21062e2fa2229c627152253f40c7420d8be2083417c88c712ea12f495d8854841b114c106410b8dd2042c078445d93a6325a203c8b11142214c43986450e6a187c2be8cb6806f02647348407006d11665788c8d19c62eec5218cc908b206ec25c85c688b71d941bb95270fca03942a7851488b31fc467143c789ce0f1a229c0830d1500de01b82e6886f208c8d8880c883725ac477892312062584490896485771d3415d41858cce1ac40c286fb237d075e1e387948003075ca5b800085773a9c52a429785760a5c20d442580660354a858724878f1d3459588a110e62fa48c582590c4233aa1aec7750ee22f0a022cc2b18320114610434195f21714577433f9cea3bf43c642f9918e40e42f880e11fe507fe6018bf90016303a0cfc01f003a1bf437d830109a61ad20b8c1cf042608543c7411f8d961b1464b400f8822003a085d0210f15003e0078685001e09f40b883872172102c20981ff0216215c0cf811f0ca250443a1873d0c5208bc11082a7053a0f3c83481190f8e030c11ed3df13ad047e0cf800f04fa042c0b8840b2172015c23a811f027605dc05c844f05460ca208fc00f0c92003c13e81712172042c42b80570826055c08f8e4e833f003c13e810b10ae07fc0b88387082642e43b281fb033e1a2432893070fda1c940d082f909bd08be667804f001a02b427c80d110e9067e0078689001e09f40b890b903fe042c0cf847500ae07f613e90b9027602e415180331d56231c8af419f84fa42e43b2885708261924459410b83fe003c0b8827d0826102c85c810b045e1a2432893070e86) (ReplayFast.packedGroup 6 0x23ac27f84630b7e25ac18d80a08087002c1c38011133a18943b281a502a1004600580030022010c1248eed187646ea021c00b008600443b2800302a207540b84043800600440058765070e465c2b18255030a0592008c011074e010c047c1cf13ad010e20880690016010c27a801102a605041c3919710ae07a2021c00b001e00443b2838700061e646cc804303421a3a021c387232e18d42cd4011882207040af815104ba13d402181cf0022023c0c78c18811f139c9d2882711be023a008c00b000603dc21086f301e6366437488330021073e0ec800a8087002c0af842109ea05440e08043019208dc4eb8f8f0be21c6430c415f801607040a8825d039e13d40ec89c302bd073e0a8800b03be010c0e794fd128e457a0efc5051b4205f43d641cf82a2002c02194fd11d5010e1c387ad00860a520e0c4110381010e3b2804302fa073c21c83d48383158c0058387232e000c0a8824f03820a240e9c0c526c507062b1800b070e465c3268586834b22cc32841a18c4e22cc1ac419d8132025406480d5064506568a488ea8323000c800418fa692309a0c2c0030309063631986e9048a40b20c2c675187505c661d8165a7861e320a8d0b90017102c0054147a67a0f7207ec0fd185504ae09d81490065047e40091f882232fa461384b918050366126905081071bf437d80e480f734cc8b2852880cf019c63e86cb15bd019e36286c315a1002e2098763001617ec3c781a50426437a005c00b00f6019c041805f01b2466c77386830bb610641ad8209022204762d28bf8822329046538b8106622ee206cc08300160d6c3b1841100be2fe406c8abf17362d9c3a7838502220bac35f93f30a51044636691750f19020e03d87630216044c088834524d5002e03d800b00063b9c8cd86030105002e001800b022301ec3b180030216044c374834528821a3a041c43b068a49ac005407b80f60444615407b80061a4c088800f000601ec1ae8a77184e1ae4041811f17b62fe43a78361181e14e438b841101f9020e08880832146020c088894b00f6003c312818f02ca000c53b811d01fb0d5455f40838006044453b807b0ec6020c2088171067e0dc407e411f8c4a42d486583a511fd04760018371282e0d742a889251a1901ee00786250ec6000c37a811d288242bc03d86808223003c3b1800300be18b437a811d0d021a4ca2090af00f7044403d8345118a10ea03dc49d0dea367c31687630e02162c97187d9050a01ea08ec6f52906536a088c49d0dea519207ecabf06aa28b45cd8c2701fa300a086c261147503f617581bb1bf90376001869280d711b403540d980be309a066c6c50d862ac2050ca8d0b8a2a22037c6e9205a1abc39e805c80d3000c3474017823e2b643618afc80231c8419091110a02016445b400f80061a42005c05f07b9000e205841300060044007894b00160e1c3b382ab24f605f405c841102a2005c11087670556068493d817f03f6088c343810d01c9005e0a987f48023002c0018387055649ec0bf80b90822003c20990b904de09ec0a889bd019223bc481892312d608dc8aa40038826000c27a8411001e002c0378687002201a40668a0d029a280400b8c190c162fe43cb88710141033609d81490006002c31686f5023a367c96186010fb6162c8cc406f86c2000a034c00f140200440058411002e01a434380052176182c3cb887100de30645fc80a189f60822037c4110006002c31686f5023a367c961849d29ae01bc1c5838d0c024f4c3dc807d134d01be00583a925461ee2008c0030022104c27a4011882200444eb80a1074601ba008c0030016003c9ba8f8f207204dc3668419002e283400840a18142275c034c00300163e3c81c860d2a16085c10980690cd20362034c00b075209bc13d80688143005c00780a11832309c9ae85c4815f0ea408887488143158c208800300161d9c31686f5023a250c6cf86010716238413d81851d921e32041d03927be084c306406f8006002c00785630282054c7c0894b0ec101a62ef8954808b36fc11281470dea0b6200bc6850015004655f8c1916ce2e6c3958c268017102c20980170016000c2088387008a01a40378689010609bc13d882905860042041c0030ed60e1c00b90b904420a8c1538327033a20c444781c080df002c001876b00d2011420880170256020c17d81de80d30114005806900de054c0a0801706b6000c3b580a108220e1c0ca81910052082a037c06902a605040058003070e003c4a5818c80d3002c00190b9002e02bc231825d082202840078a8518321b2455f40458016000c2088387001e080c0348a0d0e060bbc3b58561019a0de4022825d04fa1e5c438806f1831011602280cd0016000c3b58069002e088415182a7033a223c07e883101ba070602b88f681fb002c0228003019a1dac11082a3054e06742088069070e005c07e856b053a4304834823c833b0fbc00140fd911e03f402b819c81fb223c0f68156819b005c34580a184fa215a022c0690016000c208800f217209f4022406f942e27ba034c00b0006005c3b5812b01061a2a005c411002e002c034838703f601bc210844d01fa033405083f4819b005c1c381fb0842113407e8765232e054c1d3819110ae18dc01480cc81fb1ba46cc883313590286344800a80df01a41c381fb002e002c85c868904de)) (q (ReplayFast.packedGroup 6 0x1c593808d04624c740bb946f035a0134a0f802b10b505be33193450d9a50da0b3c5bf248d036e0e080068047008c003800901b504a648483e511e9045ea7e83591096073a06dd13b0125025604a893f1849025636186b917c9008e02080230012023642785ab248d014e1b98f8e8047014c0118007011a2c9c46385f1097a4aea046c08d00121a2497e85a72765023602980070eca549c1884053964e023420c8023000e014c3b5817701b628fc04a876d038a1d2c4558e6f0efe4e3a04aca750b56143a029c08d00460024003817701c6194434485e902ce014c0d592bb022e408c2f794f2811b0234047c65101c6001a046cec3263a00242f4800702ee01dc0b740539d163a247fa808e8047008c02989d68047001c004808d004610c420b4023811a014c1ac8627000e008c98e80950d121dac0bb81290e8e0e3c862949d1d425102094c1770ed64d5c8ca82db05ba254411d8172812b189ca7e88490ed605dc9ab8747071e4314a4e93af0f5e5102046c08d000e0d643138023273242c41c783c10bf60252046c627000e023434887fb025102363138689261a21249cc800680a700240298417011a05c43448007085a10c41c78359263a189c01194fd232a17d44a8804d01a217bc1ba81a50b4105c600492da811b0d6400485e9000e02340b2d33305ba4f72046c007071e0d6498e80090bd21a4431394fd02ee46542fa8165009a05c40d540538c4e0d64003800903be4f04344808d00a63b0c98e89ed03ae037c0e593de811b002400381df27821a241ac86270f3a0e3c8ca89510cfe186c28f808c83bf00240ef8416825304a49cc41df8ff6001a0ecc7430421074e2b18477107a073e23f8477057d07062b194bd297e4ef40d9c4770b0106961e182e6834318943828193033f0e4419b419592aa00cc3a3849d0b45064e3b48efd1d8e0c1c73a881904ae2d242c794de830b158c3b58177268d024e85d844b0ac6024c41e815482e706a417383bd11c505be0bb81af105a013489e41679dd20612071c17709bd019e3b593192181014e0b78094800f001c20a8053000e002403380e3097e0f9c76d8ad50b62266a071c06700a62a1a033c053000e00241f083db00ce3b6c4c9899480cf0f6c0ca8053800e059c0338007001253f41ac89dd1452014c98e8ec3081e038c04a85ed0db2015c02693f681c70d6420786270d0a064c761931d13da038c9ea826d02e61f12033c007082a059c1ac80b10d5a019a0cac0091649064e3138e690a160a844764173809a0b9a003c041001214f40034171845a08d40734007800e1a2400489dc82bf1c7c9ea85e480cf1a243748164806f547408181ac800f002402f83590c4e53f43a5800702e205cc5c3806708ea11f40af8397006e299445d830326160bc436985ab1b661b14557406782e62e1c0b880070e821d1c004805f06b2189c3a588bb06060bc4369806714c2008c261417382e2001c3a0874700be0d643138023272a17c42cc4171800e002402f835929fa11dc23f8397082d00de50a85ab0079001e00380091331001e003800900be0d64313874b216a11fc34888bb060651c417886d30d861dbc01b87eb19b100de01190bb0632254407180d10bde23b42d0848f023200da003c171000e087c9ca400782e2017c1ac94fd001228a42f493950ec63e3c81c8a05208e001c02681b280cf019c36286c328d105c602f86271c1d057e2668d27058e1c2c28f82f4812b0d64313931d1d86025437e819f06022402004c4110826002c07e838700121da4312815f2172102c32890f308aa050c095865f2185050e157833724f64e5c0b990a08013102c07e800b02be00243288387028605c20c2d02b275254720afc15f11e1023e9e78720801318ac31480032172030c09d812b011e00220b8c0c3000605dc861844f275e4e1ca8e81b082bf057ca17815302820d6442b86510f8e102c0ca415f81fa0e1c0af4165a15e043c39093cf237d046e0058003023629e20afc649232d046e00583e91381043e38c8e7f215d03f600180fd002216ac1dd40fd80060d6c99e40a19d1e0ee204ad441215e0c0407191be802329a41ef8b58801f03f453b400b8826002c008800f0142104405c82af070e08643419375089a05dc1ad8003012a037605e8fc6812b1bbc34180032172030c04a812a819315340df40a18006002c008835b11f600a41959394812b03249eb82c32109003e06e800b070e003c00880b902ee028487980950096111c6d4946e81433e3c2f88658812b189405c82af070e08641ad87652172030c095866b0ca23e3c8af9046811f09543e380d50569010e613875711f1004620580110016010c0479375070e19948cb89d6811f104427a808f0236000c00583710022010c1588223012a08e40508049009e057c00c810f0325057e04780a1009e002c1c380110432010c73994d900ae333c04a85508143002c0088043011e02843b281518cca21a2050c00b008600441c38665232d025602180950021023e04780430022275c04ac66b1f1d023e008815108220252021c4110022010c047809580161d941c38003133a158c0c8815303a5010e04a801100864dd44eb40438006010c34940958822002c3398011070e465c31885631286010c10c8765000620640a881530b36025404d80c91b424f5c78b86610f2a) (q (ReplayFast.packedGroup 6 0x37c070870c820f1ba48a580f10f16086c4194077888201da07ec43124c903ae3b787731809017639f874300b903a60c386ae818b1e9c35140a9820e02a203cd2250d620bfc0194035806a0314005807903ae336203cc035018a01e4339821d00bd017602e943e818b09e400182f0806b03f401a8cd9018a0f6c29740c5806a33642d88b54806b00d49648a2913ba01e402f876f0e9a03141ed8a0b12120564985819301d20c0c36081b71612410c85d844b08c603aa0acc3db119d031603c805f13ba28a403580c501d20c0c0c9876f208642ec225846316024ffc075c51b072e23fc33788fc81d3456405940c58c7207fa059c54921662c8c10780b2811f1dbc458885f0eee207c3ea8887117a06ec197816307ee17240f08207083e03aa01dc37f04ca04d41cf403580f218e4062805f02b2000c0748a292292159420690b7006a023c0e4814b001a00ea0acc40b13b903a600180e8818b01e402f84cd299a017c062807901d2000c2e186c1219e15ac6f29169215903a602f80792616169c8678cd8818b010402f8079099a368c3b78417000603141ef88a7273e29c40748a4a818b105c0018a9b0d9201e402f84cd1b461dbc3a688a110e60312074c6c901d103165b08a9b24be296201ac90f0aca4334062803481771524373929724d5023e2b286771d8901e631c8078811b02ec866407980f2023400189df16ad01e6046800b0d8e000c023825d267a09e43b78ea908c611b403c8010811b51c4046815919b216c40474159811a05640c082f082b30bc4372805e811b1dbc363804704ba072c7544085872a0692023c08d00060214023800702b21fbc08a4159800e011c0468003018329bc1f489b6811b001c0238085011a0864941408d800e011c1b14085800e011c441406b8082105a023c06b02b2011c0428be10b622f2a042c76b070e001c05084ed11e101ae02389af02b2001c10c804717be16ac5e5404782b201ac02380c30816002c00190c301724ebc1a49387010a51ba023c08d00d6011c0ac8b27011e16c4608893705162ff43b9831701823022047c79517b90236363815900d6011c04694bd0bb622bc20c9399011e4fa497e408fa97e12343a586c70ede221c43c828f09220aac60485b117a90236023939480d7011c0ac806b070e046c3b786c70e961e5c43889c30ac6465c2c0861d068501ae0238166809b4b7458a4047800e05640268219009a011c08d8673211d0136026808d02b202849f6404d811a011c0ac874b02ee299c03580830bc2429c02685f10b8a30a2041c1db03da1b1c026808e80d7076c0f681ab00d6020c09b894f02c107b63b980fb0f3a3012041cc23127a020a0d5cbfb125a020e1bb80831f1d0236023811b011902fe41b8972808f05643638047070e02fc3b7874b0f2e21c48218347232d02fe0ac804711e2028686180bf069202e2047c5c51dea3072023c159008e028400382190ede1b1c3a5879710e2023c62c92f8808f056436380a10ede1d2c3cb8871035607b4023838f143e0e3c8588419115e176c853856d2576411430941eda76653e4182404782b202843b786c70e961e5c43881ab0ef2011c1558a1f0e8e084a023c15901421dbc363874b0f2e21c40d5877902ee011c533874728c20c7441685db0bde07b414841ab909e53e404740a182b206ac9f68159014210341c78159041623c450f82108143056405081ab800e06ac10cc9c7297d085e5ea8b0d262e2aba0d5c159000e085c31691970e8e06aa10bc76f105e0c5c97c40a1a7da05643bc88f10142406c0b040a191e21de40ed8177008e299c3a38745063a20b46aa80a083db22bc15386dc808f05dc9ab90b1042e0d24151804703da4fc49c385a1036201f48e3421782ee4d5c85881ad06924e1a109c31d02c217649cc42118ede1d2c1088ab300d62ae2108c76f0d8e1d2c3cb8805042609941088a971475084e588806b163108463b78135121a2fca105c76f0d8e1d2c3cb88711442282c503846d23d908263b282d483fb18b43e5415982b2063607e89dc82df0634a1f4159800605bc66c85b102b2000c2ac816f83fa000c104816f0ce60bc20b7c00306061b0413a80070e961dbc44388b11126211c10588bb00be18b400386c105a611a40b7420b8ede0c5c16942098006001c0ffc8d7261507f6001827500be07f417886ad0d0e4b2447e87950ee60c5a0fec687000623f43b7827503fa0f6c18b8b5483fb2c343b7831704e907ee45e889304a62baa0f4c76f0f2d077e06f834505c9075e2d88794839f1dbc8c041cb88d20b4a0e2c1070aa906ae2c194bb065a160205fc00b017d069631a829a834300bc433419f800623ea0cec00327c9064e2b383b283231dc441541738eea06da0b8c1911ff105b63b482f2822f1dd433740758eb601d206dc6f52675013623684691265008e1c78c9321e5001e00480230d06036c34293c1033a18943288007009a0a0c23b87bb02d9036e00380230ed21894004804d0d0a4f0409480db022e05c40c9819f0b2505c61c78431081e1f8c19a40db8012001c011804d0d0a04a49e080db02e2068482141718c4a0d6423f84770e0a1eec0a187ca81b7001c011804d0c4a2f8a026c02300121a149f6402380460134821408fa58e2c6a026c0070046013400483f303a5013606d80238012023404780090046) (ReplayFast.packedGroup 6 0x205436692612015023e0418005157e4dec07c9349060a105c0478209259d023e364876f017e023a07cc639000a1a4a047d535011d02ae36380aa816700149e040ab88da02ca052cd3505a23822032ce2105a2350201dc03b10fe019469d403b85960b041678d48800b000c00283f30075028e0dd8e328127201c886403d81ca039c94c8820807700140018083007a00ec5fc80930f3a2e6c0558c27014a300c2ae80a3045604bc97c846b0845028e0418003000a00ec5fc803d01261e745cd80ab0eea028a052cf8f0d9a001400180a481572fe409b86e5184230ac97c846b022d029682d84b725f211ac07c40938106001401d8bf901261a1c001908f00062fe497c846b0ede05a40804093800a000c049908e8147020c0018005184e30ac360874d0f2e21c48c992f88127020c001800518561dbc97c86c108d602cc2d68996807700f40028003010618e485d80a3184e0794601803b0d0e024c5cd8be3081e08fa049c005000619cc847808318421b6c821846301261a6c1e480f9135e0bac25b854901562afa01dc0830006001401e80a3184e19cc847844b2176053c0418003000a30ac36886210ac600ec97c8155112a26bc1df81068147112c85d8005000602943438041012606842078503088a028a052c03d2086118c00280030ce6423c0418c2b014a308430f875b0da6245c4378e6f10ee4474955865b031210642ed8350814b020c001800518561b0401e8673211e1dbc22585630e9a0aac0fe862d25f2064c24e92e1135e1b34052414f984230ac201814e82d31b240a7c041157d041e0c987c108f6053c2c4403d8006001497c8083181e001404185b3137d00ee1c98119142100160028083129500560bb91c7062201dc416400580761e1401d840d00760e3c00a800502ee42c4533842f0bde151c3094005807a00540e58003010618e400281db016a07fc0d5403b808200ea080c74d1dea2d2c059c74d1d521e5c1ce887110a20eba01dc015007602cc3b283770de6549c22d80e502021ed4a1140b38106072c00a803b0d0e080c31c8107080e02ca083c1b703ad02ce00186390356061c059826681df187c364820a807700541958083002a080c31c80050396000c3a6803d17f21ddc0d58185101611ac0db803a807b058400a403b965a2e8c566803b146500560f08003033607b400a844d08421f9402087950f0a1bcc3b58083060200f42358186807b041c166816e802b01040f0868703da066c0bb876b0396060c00180830e9a18e41d582110c3e0654203846b08ca11bc01e8b2d12ba257c62a8c73159a1d6c36482650eee202c1098299073e2e8c1bd838307024ccc07790b1002a2294153883308321f0c3c081690c12379a109c74d0735065604180030422187c3a68195007a2cb456686c904ca3f920cac083000616945748cdd0d921dbc0ca421199aa169463241ed839607b2105c26514750036028800c840f1dbc3698ffc83c307840e5808303ff2b3c5fc41e18c72078434541ed81062fe20f0c1cb0006020c1558bf903c22d049998bb90eea06e4020953283c316942ee40fd8eca03f20d3c1a7038a186a0e5d13b2176066ca5f849d092d061e2e28639030e0d020d2c5c51d523bd458d826515e506160d581850e9a228443981ab21c6069456c8469159906ae3a681951dea2bd20d2c2650c7a2cd48c58b2c832b1d340dc8ef51695061e1ae8186830b31942348c908107010404181950c7200640148289034a0614209804722b21a4a0c2c195030a4b6a0d2c083030a23720cac1850106000c1f941858106006401480410c720614144812908261fbc1e98046830b020c0c28195125a16ac494419582c244ea0c2c083126e454c041893701a645242d887950309061e0dc8b1a82cf0994047411b80aa0a3206ec265017f3aa49af808f8e9a1902041c0dd0006020c1f4808f0b5e29a2047c0dd0006020c1f483870ed6158c22590bb2086050423186a30b8a29ca041c08301ba000c0b380bf030e181c08d87550ede0e1c020874d1306236446a897d0d9209840ca89b1081626947548a3b0af615dc30e8737232a023c4d941958fe6410a0c3c08301ba046c3b780030082061c4e1898312fa158c364826114761874727418787d216d453641678826037606e808300821d3449d86c902ce213c2d7832b1322423c132876f0f2e28ec75488050e6e15ec1cf41678082020c49d80dd0ce6410c84784630ede06e44c885b725f103760b380838082020c00186390172430c1a4800b02ee037420590b901864fc409d80eb8d1e1dac3ee82af0329037631c80dc810718e402080bd27da020c31c8041017a1d340e581ab03b6058419580eb03ae061c4508873042e16ac0d28b1083af02cc1fc41cb810618e402080bd164e06de0b089b90d15020e31c8041017a4fb4020863902ee066c04188a5008d020e0cd804114ba18e405e81770ed61d340d581db02c2299c11881a10656062ca37939b0c1e01f42ed85f300660394153939926661064850834d115e1adc0418bea8357010431c80bd164d066e1c8819a817b02f489d869907220abc9ab40bd8ac63b6c0bb876b008e02f40b841a597e64c5c55941878c7203b20c0c63909ad058e2278162806f00dc0d7416388824fc4070844882c30aac3b5817727324ccc2f0859d063a17c42ec816082b3)))) (q (q (ReplayFast.packedGroup 6 0x5fc7b480be8037005c02980550816002c00d807700063d542088009157e104c8a1803703aa055c15a804f067a070c68d8a77059e02940cc89be806f01dc3b583870006158c8cb81531dca00da02ac0770006015413b8037052901de1c38003075209dc14280370be901a6312838704ee102c0a14067800647d2032c4131165011e00280170006011a029c069002d011e0608c18808b1d2c06740018002129468e40378e8618a43b587bb107e00ca00bc041002d008e22f8076802f001400b8023008a05dc02380e5050e038c0038065013a0684348832b0ca202c401b4047808a05dc00b8023000a0584533808700a6068402380b11102019a023c19b02ee075c023807d1149021e00b804502ee021c07c8087002e01140bb8023008e066c4528161020d01f6071807c810f005c022816103421a2c071810080e3033443140498cfa1e9c0d9404580464f0400283630d0a4be42d580f1109d008e00b832b0046030c0548017016a4f0455f80b103b605dc14382311db630aca378c03035a4a445fc86c50092157409681390f8e22c442992b30af9008e00b80870152008c03893c08047005c04380c301524f0405e8045082e0e3c21880fd0046036c19940bd81521a42043c0c301524f0455f92cf145a1dbc06e82870d06021c1b8800f1856019405e853e80cb1a0c0bb91f508fa01949ab82af0ce218ea05ec09f0d8a14d405e925519fa535206ec0a901864f043b58177050e07040ec80dc806f547c01b4105820a5472054c0c30d0a005c19580c30d1202a2083c0e3034201f2054c017018602a40cd817701c60684080807d01f308c4a3781ad0316069a03ec59302ee15d49ee807d006618ec22880f88203066c2c9810127ba51bc1188574820301f4019847501f30b8c32840a9818630ac55f8c2125f2423c36280a9135e14d40789291040d03c60e99042815301b45fc85ad137d01369a78614802f013400b8086809b013400b8bd0809b005c3ca80a90d12005c5ee80a90ede013400b868517b22abc5ea86c50e96221c0fd40a9802e02a2026cbdb002f013497e804d002e00146038689181903ae31388ec809b16c402640e594de0f9458b404d981e005c02680c3057a30ac34193c10382047206ec1a10ca215d401b404d94ee005c61580050a75005e00b82bd25fa16c400b82bd25fa047400b82bd25fa005c15e870f0a7201341b8800f157e1b1405e806d0aa102f66878d0c809b0af43878692802f005c97e8017017a01340028c070d0a44ec59340bd981e005e2d8801714ed019e0028363017a2fc200bc5b1002e030c34281ef163e30843a88539018603741c7843101fa0a3c07286cd0d9e1c9c613862700cd03763a8853901ba0d740758ffc81bb1d4429c8abf01ba07ac7fe40dd8ef20eac36686d70daa510417480f10bf60372078c75114021ddc38b881f06ae2e6c4a289491806423480581bd1ef503ae3678c2681cb3ff4389872f0e524ca206ec6270eca51046938e4d1ce610a442c83590f26527476485652639030e0028c18802f001460c8685000a306400b80c3019f1d4458f40178e1e1b140678016818730840618c2e819f02bca9940b5840602d4993838f0c4e4652061c539040d02be0c9809d10ca49a2054c00517a50286362914f266d006e00d802f02fa15bc0b187ce811f0a34a35873081071d440c8406588ea11f43dd40518e9e1d4459c40058106252c04780af0142023c209808f0822030c3b480af011e0e1c00280830c7203e420590f500ca097405480cf00a20164078856b0bd64f7c834816d0b45033e3b4838723c205c4067927a8153023c1c3830d0106002c205862d1c9e033c1af90c108be012c9c380a880cb020c002808f070e02bc06180f9157e43d485c806501ba013c02b80e514ee333c613826101d62fe2072c40b09810376061808f070e03e485c81d512aa055c06e817d2865019631c8005011e02bc06180f9217207540418387157e43d42058769001618b44de8e4f07c622cc0278a77019e09845fc90c101ca4c0c5f4846d00c903e61c3889c81e32fe46138ccf01d710145f440e5922a1a4a06ec08f21721da40a840cf82fe07d2061c0050c721a3a057c08f0822023c00580050c7202bc0618825218602e40ce8249009604ac20580b28187023c057800b000a18e420590b9018604ec0bb90c301720d249f880ea815f023c209876b011e002c1c3808301ba033c072840b061a080c55f86c9015e15ac4df8c0f145a2fe45cd8c03026221f2072c25d1286063a067c25d0106023c005840b04062afc36480ce81bb020c07c876b011e0e1c002840b217203743fb81d514ee2afc1309349184e246c93586711d920f3206ec08f0106002c2058203000a037453b8abf0d92098451d861f0b510376041808f0016102c10190b90ed60e1c00286390282158c0a991970d4618741318a77021a2afa05fc03b14ed02ce15883c3271902a60cb89be811f020c4a5804101062c7c047840f01f203743798765016600140478083157e1b249bd874d017e0c1437480f10f16208421c85db0a4612dc11480e51db605dc1668a01037222c451d816708c6217c39a812d0b8206a464e80a926d502fe002808314ee02fc5cd40dd800a4b3c06e876f01062afc0ff81b881bb00149678083157e1dbc36480dc817f534c175886f023e) (q (ReplayFast.packedGroup 6 0x2f402b8b44804f009ca45409384ca024a01dc003020200ea02cc05902e1009e01680270d323f3a00dc01b107501d600280f880d303540ef4011800a0042031c00505e1015e002928480ab45bc0574023800a008a029c00525e5014600283b680971af427540398c5a00e2021c7510d8a22c2014c029154d007e310820c803700344bc40198a6613bc8c28258802b006400a85eb0c29006600c80150c290066344817b003e176c03b800b003600643418c210096041a00fc0190085006e85980158d12014428886830032006c2a3854f0e3e1c640028053158a015c92e805f045a0a042058015279a10f44a0401b8d120194344807700aa007c34187210032056420582ad0d12014406185110c9e0e8403184a3058a001400d4063a466442c30940558c261a24032868900a2144418f864b0162348c034841707420e9c0d7858d1f5d014603180210016011c20582310012000c0838683184208b400c85490c22014420887111656015453b40638042000c0238009001608c408386830c2610442f585db184200641fc804b965601540258a8e80ab30bc1498c27022201d2028c809190600f63148650806f001413a401f8d12007a00cc01900431a2403b40198032000c0108fdf0a22186a010c6e50006102c00c82810c4e53f414a8683016e193c821843d14ca018c00fc0c117b5006631386510816104c00c8719021e393428640198c4e102ca7e93e30006104430d820f02be00f411a8046801b102c207807700aa102c2068019099a029c0108037003e210c0064019815a17ec206805508161a2405686870bb600641ca80cf24e251ac48a4019881a01542058689003e02b400c836f05c21a1caac84c501b2014406440cf881a102c96b80550e820e3c0e8805f04c6033a00cc0ad081a1a2400c80550816007c34382e105ae00342b2884303a2230c2eb803707fa038c38c834f1065038e07f87830f450036006929f09f102b602a840d08161a2400f802506d623042e8873f07fa1e3c006868701fd003694f800d09fd015602a80698d1203f202ac055014e01a407e40a7899a365c12181090d66038c0e386ed01ce20cc17e401980324524161406980aa01a4053805f0159029e207838f022e0f1421886f30eca4bc4a848abb237620cc0df9067039208cc27e84f908e6029c0198ee50799045e343840d081e03fc2a485450a9a1c7c38c8d29085e2aec0e387f9106503fe27e82f501fe4ea2056c069015a13e42318116805300a45c14117984e171460c40ad80d2015438c94fb015903c60c9877a815b10342a487190e3e102c13192d70d0e02b406785db20d5033e99388ab1cde3084613889b18ad02b62a48d29081e102c2b288c30bae20cc0e483fd069e0a84086877a80d30154205840d0136131426480250bb6173c06480ad003a0e545a1806901e2106410d87e50e4215242a684f110664b5c217843300be308413180cf20861e0462b40c9804a176c04d87410ea6102420c821b0f0e1f9434380f10e42153496b842f00be098c3c082f0815b1a1c97f840b004a55642e784b7081a1d241c7805f0bb6098c6108f9b184e15e46174055815a133426480c92ab20ffc07e868700aa1d2489b863680ab103405684cd098a100406480fd022e102c34383ff1f3601463a9873d25ae176c26284cd05d23f0c3908549232a4b9402f932704c622ac0288e6f00aa2a842d28540822f02642fe87e4822b1d9c3474051a64e01444508a61110a33d49a58ce88193102c01240ad87f610042eb85650ae202b427e84ff0a921514243801d022902b6206840f08020fec06480ad05ea00742a48545022b1c642eb87430e7e1754693878d23aa037c7ea40c98802175c2b2873f07fe0322086c6990625041e0028b66819b00145aa4047819a011a05cc5e70171040e0028302803f00c400f828c820310441b840fd881601da07cc0350229021e31186db0d7e0bac1c2808681e314ac3c493be81cb498c30c40e3839209aa06ec75d083a077206dc0050229034e381834b1cd223b2067c75f0eb62e32066c00300a5030e335834b10d5030600283ba817f001498540bd800a4a0a05cc5cf28c501463a68050816b0074a5640b39922325c9558c98814b029458680050b2102a671582c91ab10296002800307762f6a043c41d02f101f6081951c80ef00145624069872e1022033c68900cb001402bc00b158901566328c730db631aa029c005028d013e0c09511162e097c55b404b951a2a2c3508578808f00144ac4043800a017a01bc24b051a000c91e402380460f72014c26504c22c1c0018a5e8047000c4ac401ba76e29e200bc74d0349001600b801b000a430c005865e802b026c04c8042800b006c00280170046058406b80d501a600ac0138019005200548e3840f297e05740b24005802e001449c80230d0a16f2011c1291295006e00b801b0006236c4a583e911e9006e1f9801780361dac00b838721ea008c341862521e626749c982952172019c005805700ca01a40194023802e0e1c00d90f5008e430c05c82af0256102c00583a9009602ca00dc76b002e000c1cc83ab00a6104403b801b0306104c0cf819d218602e40bb825108160024772800b157e008c98181f31de607e40b587c910260faa00dc0170006014c02a80090016102c03b876b070e3d5400d83d1079a) (ReplayFast.packedGroup 6 0x14a006c009004a00140298017001a01041878081019e03e405e80db0d12027c052801900690096086812c802f019c05280350016043409680510ee60c5c01b810d0d1e019400b80250f1200140298433086a0104034406f8d92033a034c8330e421f941b6883480cb0014005805c804b019c0128463006a01942e280d480cb005c002805301221cf435240259fde002c00280530dd2009436686e90e320354028800b00ce13e401a803700fa1a6a00bd14502261d8c0028053117e0194020800500a64db43c6871b0e321b34028800b021a01a43a3839502b6005c033808f01aa00d402e87cd2692013c173807f008d005e3b9806701aa0104005810d006a0b7c00b8dbd08c612dc27c812480d30014029878d0d9a102417480d500ce03d401a4065821a0854089876300ce073473681271d9d0176a00810880a701ec06a82cd00a601ec06a80f300f6035403286e900ba1c841b2876302150176029807b01aa01bc02e80fb0262019c01a8d99021a04b4187800b0a9a39fc20b87630226042c03487450c6a03bc2c3909d027e0312077c0ef2a65014e20a805280f7010403d86bf019d01ee07e813100ce0104086812d019e0dfc00592d70c460bac3b1807a8263002c06b412f8bf60142086c68700c9038e071826501cd01263b78062806300c40864007800e0122017c007005d00fe003803e815b001c0564029800e00a2083c007020d04b60038c208167001c059412b800e2a02094c0070961049600384068247001c1014121800e099a08fc00705dd047600395368237001ca9a4117800e25a2088c007264d043e00389608213001c4854105800e23ba080c007128903fe003894a81fb001c5cd40f9800e303a07bc0071855039e0038ad881c7001c59a40db800e2fa206cc0071405035e0038b1e81ab001c61340d1800e2d9a067c007157d03360038afe8193001c48140c7800e30ba061c00719ed03060038bc8817f001c5a840bd800e28b205dc007149102be0038a828153001c54c409b800e294a046c0071425021e0038a568103001c53b401988d2006202fc0bb24d61b9c9e98f5e80af1b9c2a485e51ebd001e002800680ab1744028404da4760142024c415008e08c420780490732018c0028b670eba00d455f86c92a6e1d340264049a6e6011a01ac0db0006015a011ceb50cf21484857400780be063401a80a529fa189c02a8007010209c40118049008d01560c6803500aa02040524035814a00d4040c5ab007900d601a80bd0006036a03ec469014900be36686d3005d01d629a80a480a30144001800914d5007631a802d003a07dc03c841680e712b4052405988d60292029c00b00d5008e13f8022807f2eec1328b0a807b00245348003017d00ee23b803c804701cc0034013849a016408d85848023026c063400f8d1e00543484009857a001400094830022008c436840b002600241ef8411001e1d1c3a09453007646e2007c01108220af400280012906008c436840b002600241ef800f056e0acc01dc34b29b630ac617953717362afc8728c26801f004400280010046102c00483df04920ea4a9b8001049200fc00884110046001415e886d0076004c00483df001e079a01fc0110822104c011800500020af4436803b290600241ef879f01022afc0fc83b11b4e00ec15e80050002520c71e82cb1c3900ee0088013057a0402017d4db1841008e15e80648003000400280750021000600483df00a62c7c00483df057a019400980a917f2000400280231f1201f420584112a6e0dc4007803e8047102c208802e800300241ef82bd00ca01dc0098c2b01522fe43a78c2f0eba008c0008005102e4e5430c84110bb62afc362878108164d0a000c08700120f7c0098c2b002202a49ca800907be0af4032801101522fe43a78c2f0026252c0468023000200140618081029205143ee80af00760304205802e818300241ef8a2d057a0194617894b050209cc60c85e30d8203040b9840b173502be00483df00460514516814912960e245cd90690c024f7c36680c1037602ba061c2bd00ca00241ef80050022102ca9b8413082241a4516802f290a1e7c40740a980120f7c1ad8022811b1d9c043c2bd00261a42000c123023200041d4801080030004208801080030af45d5840b000200be15e801306e2019400483df000a54dc00780a880030af45d580f70c9e104c2058065000a3f7ca42879f1d2a034408c8121024a048c0178005014a19b400085b9095d004e00483df004600441ad801300120f7c60c8bdb00222fe4235800b00120f7c617876f08220ce455f4075801621b2009c00907be014c58f8411001600241ef8015181e0af40028abf01621a0c5ed8c2100ea09dc327925d0816002414983df145a002c617894b000a10f4a9b8b9b1c62081404380c1184e004c0468be908ce2fe203ac0090526002c1ef8c2f057a0014205843d2a6e2e6c0438c27044e0d6470b82cf0596352c0828e2a801303340048011857a01da004c2bd008e041c2098005122601d4004828504ee01242d5801080a70af402940c1800a2d6c1ef8c02816f4b9426a40af8eba49f200cc6c7003102b659a8a13013e2a62053c6b92641006e987801a81372524002809b1222241c1ef800311e5026e4a4800507b6244201ac0471db600d204cc0990136035406b8d9c80af))) (q (ReplayFast.packedGroup 6 0xe64031800b017a004606886c50ea20e643b788a10f4222ac73780430fa607a4402870f00020df41eb83d90202046c040839f04ca00d400d868506a60c5409681e325560044018401b8d0a04b43698714802700049ca80ff0655003e3a88797100a0e7c1be80d08017102c06b400781aa044400f40018082001c12e8001006a158c005800d010e004c3b3812d0c3e01bc0248a3a8017021c005800101da001c12e80350ac6004c3b3812d0c3e28ec21f809280170004003856300161d8c0094007810e000401a800f0de2011c2e280d5008203b40038673009200d475480d704ca033a003c001001e03b476d80070a5a00142b18129208600ac01990bb01f252ec01391510a3603c40148022801f158c854800d010e011c020800f000200d400e801b00923aa200ec087008e3b6c0008035000e14b4020800f269203542b1904308e64544448806b003a021436686e7051e3b9409687530c3e06248708642801f000401a800d009e00b400d80e300fa003c017402d800200d4821847308c6009c0378001006a158ca5d8117001a00ec1cb800f0fea04b2007c0d700b609940654007810e003c00080350ac6001c04d8037008e410ca5d8463004e13c42e2802d01aa19cc2a1809900721a6435a82c70ece44da01bc09b000e003c02385450a9200340158001006a410c23184f709e2171406a8da32a0201ac01b8d552a0a4ada01bc0012086009c2b194bb0d320bfc120402d8082457c34c80f92086118c85d8001006a00142b180ed0b8a035428d86b505fe095c7078022800f000400780070aa201040068035013600dc03e802c800f035c00080412086118c3398035000e00b63a6803700c6033c0e780bc801f010400780870002011c0199043004e118c2b194bb1db600ac01a9151005a00fc1cb80490fea04b4037805a807f0004023904308c600d4019806f0077048c00080351d52016c027802f8d0e04b2016c00f0002021c02390bb1db6410c23180350b8a03548a8851b0d3200cc0138563297600ac3a680ed0052048c085812d02061d9c7fe8063226e00ba014c005072e01a404287f501a5008e01a85c501aa1d34091802d0eee221c754881f117a00a401194150176030405180be806742ec0009043004e118c2b194bb1db600d400680410ec603b42e280d522a21a6428d86a3226e0e54a6c802d025a1dcc02d4023805200d45548265007e107405f400f808e410c000803508c6003c001804108161a4c08a868f0b8a0354019891a803700040208120801f118c76d8001006a158c02085c522f2048406a80230ece00cc2cc800f011e04bc85d8a931b46012400d403380022712011c035025a1a2c02d800d0ede341ca8980be801f048401a87731d521dcc09080350e9a038c03c917f10e202b48f680ce800342ec023904308ee04f40a68001000a003c02e8858801f053403b40018002011c0a6802080030274000800f008e05348219461061201dc23b86852779006e01b810300ea03ec2a8805322fe02f404f80ce801f000400781331d3214740e281b1008d003e0078047029a00dc03a8102801f011c00d8673000226742b1904308ee502404d804100e245e426f8463029a014c01d80230b42003c04781f101d1006e00084df1c1e000404d8129008e26748218477027a052c00d803b0ac62674a0484df000a53f401180330b4201ac07480d9010a0bfc05c809100f6102201dc12d012a018c018c103008a081a00dc14d008d003e2b185db0a56029429385230ee60bb485788b1110e035442388bd009602ca000c001081e000408c80050ac6003c0a5904308ee006ca7e862700660e5c04282ff1c1e0a7c11382a10d1203aa00dc0050002003c0a5806d0232035400d862b0f8e025c01d401b800a0004007904308ee05d40a581a3029a01b408c8563009a025c1cb848b1c1e0a7c2ca8597076a006c26a80310a4a047c07281291cc601cc6b9404d81aa0014000800f208611dc0a581a3029a01b408c856300760e545a6840d1c1e0a7c2ca859722f204b402680c500aa00dc030808d010602ea030c4b9013e34840398db880ab02a4066808301cd00ee3b8904308ee158c44887c5021e041405b84b900760104064403b81e61d44030400f82324f2c7f68feb0816037c05a815508fe0d64869892e8003046400285630116010401d800108f2155c4bb835927963fac81a8ef301c2403427f4001808200040018803008d000604d800f000226741d1806a801f054c0a593c0800300140078feb01be0ae4000400f800a022c08c87c70d2201943288041001a048c0078463029a002409580548003000404040938ede1ccc06680c3012602fa085c66f020504261cc810281f7040c3618036804b009401b40f58006005a079c40b021103be369812c81b300cc17f88b70d6a14940f840cb8ede0332058c059006902be174802f29b9026e76d8046810f0d6c0234055815e026c043950f01b100b605888e7016e0154016948e818b16ec26c40518ba6014205bc5d700a102c62668050814b17e402840918bfa0142047c5eb00a101fe2b5805080f70d2422140798e9a032a011c02312a5006e206801a8063146405b402b805600c2034cd5500f1019e3ba833a80cb003405840538ea202b46804025800602ba00cc4170006003a00bc00901010036002800d081e) (q (ReplayFast.packedGroup 4 0x2bca5c400b81ea035a001c01301aa1dc40068009007a1d3c06380bd0da2000c06b80a7117a003c00580168007035406386d1007a1d3c3b880090006020400a840d0142033a00ac6d101fa5374083400f826a0e643a788b110a6447409680770d0a003c01a400d800a103c0048007004603f400a811d0ea203dc06880c70eba0034077945e802b011c9b99394801b1d743ba88ab28be205436686d12972022406a4007803a005401a80f501ae002c07e800d018e1dbc01e80192522002444388ab117a2054002811d00ee0344805875d05d2517c366801f041a091c003401f802a00d400680c70ede099406783691ebe02ac06d401d820e002407a9291001a031c00580fd01f21dbc44388bd083a0374033849900fe06d42ed805080171034005401981ea00f401080b0802f001408e4009803a005c004801901ee080401a86c70049006600480cf0d96009200bd395004e0fc400f8017006a1aec06a8041008e00a44dc801880531a1c02f847100ad009e1d6801700de00d2011c41301ad007e00e80f6802f007407b8689002d007602086c5019d006e20680fc801f1d34a2f872d00b215f2005c40f00160e64000811b00360034005839900c61dbc06780770016006c0028689006a0994037800e8037006c084800a8037001406780130016) (ReplayFast.packedGroup 1 0x2001c07b8005001a002c05e80030026031c00880ce8007000c3ba801a8007002c00280d10ea2000c0048777103e004c063840d01fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36774 : (runProg 6 (evenMask 217) (s36774,get4 s36774 0) p36774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h94 h96 h100 h107 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s36774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),(R (R Z4908 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1481 94),(R (R Z5629 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2444 107),Z7362,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z188,Z3803,Z188,Z188⟩,⟨Z908,(R (R Z5136 u100 100) u124 124),Z908,Z908⟩,⟨(R Z1759 u100 100),Z5716,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2665⟩,⟨⟨(R u71 Z364 71),(R Z4208 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1070,(R (R Z5314 u32 32) u96 96),Z1070,Z1070⟩,⟨(R (R Z1976 u110 110) u118 118),Z6081,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2869⟩,⟨⟨Z540,Z4770,Z540,Z540⟩,⟨(R u57 Z1244 57),(R Z5492 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6890,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,(R (R Z4981 u32 32) u96 96),Z771,Z771⟩,⟨Z1569,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1569,Z1569⟩,⟨(R u57 Z2512 57),Z7514,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3839,Z268,Z268⟩,⟨Z944,Z5212,Z944,Z944⟩,⟨(R Z1814 u100 100),Z5768,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2740⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,(R (R Z5351 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z573,Z4807,Z573,Z573⟩,⟨(R u94 Z1319 94),(R Z5525 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6937,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z5040 u124 124),Z811,Z811⟩,⟨(R Z1603 u96 96),(R Z5668 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2582 u52 52),Z7655,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3884,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z972 28),(R (R Z5246 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,(R Z5786 u124 124),Z1897,Z1897⟩,(R u62 Z2783 62)⟩,⟨⟨Z476,(R (R Z4456 u32 32) u96 96),Z476,Z476⟩,⟨(R u71 Z1165 71),(R Z5401 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z6798,Z2055,Z2055⟩,(R u121 Z2957 121)⟩,⟨⟨Z625,(R (R Z4837 u32 32) u96 96),Z625,Z625⟩,⟨Z1381,Z5581,Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z7059,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z877,(R (R Z5102 u32 32) u96 96),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5698 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7798,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4021,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u116 Z1009 116),(R Z5275 u124 124),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1928,Z5857,Z1928,Z1928⟩,Z2849⟩,⟨⟨Z493,(R Z4548 u124 124),Z493,Z493⟩,⟨Z1209,(R (R Z5438 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2102 57),Z6834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4866 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1404 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2415,Z7199,Z2415,Z2415⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),(R Z4935 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1499 u125 125),(R (R Z5633 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2459 44),Z7400,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R Z192 u100 100),Z3822,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z913,(R Z5181 u124 124),Z913,Z913⟩,⟨Z1763,Z5739,Z1763,Z1763⟩,(R u116 Z2705 116)⟩,⟨⟨(R u71 Z368 71),(R (R Z4264 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1075,(R (R Z5327 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z6457,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2875⟩,⟨⟨(R u28 Z552 28),Z4776,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1268 121),(R Z5504 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6895,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z785,(R (R Z4987 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1578 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2541 121),Z7567,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z950,(R (R Z5222 u32 32) u96 96),Z950,Z950⟩,⟨(R u44 Z1823 44),Z5773,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2758⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z5357 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6736,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z593 u92 92),Z4819,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5541,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u44 Z2255 44),Z6976,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z5056 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5682 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z7698,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3927 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z978 28),(R Z5254 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1902,(R Z5826 u124 124),Z1902,Z1902⟩,(R u62 Z2790 62)⟩,⟨⟨Z480,(R (R (R Z4463 u32 32) u96 96) u124 124),Z480,Z480⟩,⟨(R u71 Z1172 71),Z5408,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z6807,Z2070,Z2070⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z644,(R Z4845 u100 100),Z644,Z644⟩,⟨Z1387,(R Z5586 u124 124),Z1387,Z1387⟩,⟨Z2321,Z7073,Z2321,Z2321⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z887,(R (R Z5117 u32 32) u96 96),Z887,Z887⟩,⟨Z1724,(R Z5702 u100 100),Z1724,Z1724⟩,(R u116 Z2645 116)⟩,⟨⟨(R u7 Z335 7),Z4048,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,(R Z5296 u124 124),Z1023,Z1023⟩,⟨Z1943,(R Z5862 u124 124),Z1943,Z1943⟩,Z2853⟩,⟨⟨(R Z517 u43 43),(R Z4688 u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1221,(R (R Z5442 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2119 121),Z6851,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u94 Z684 94),Z4883,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1414 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2427 u43 43),Z7215,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5637 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2489,Z7460,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z924,(R (R Z5195 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1787 u43 43),(R Z5745 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩,⟨⟨Z387,(R (R Z4319 u32 32) u96 96),Z387,Z387⟩,⟨Z1082,(R (R Z5342 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2888⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R (R Z4786 u32 32) u96 96),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u121 Z1276 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),Z6903,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R Z4995 u100 100),Z797,Z797⟩,⟨Z1592,(R Z5655 u100 100),Z1592,Z1592⟩,⟨(R u121 Z2548 121),Z7597,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3876,Z296,Z296⟩,⟨Z961,(R (R Z5236 u32 32) u96 96),Z961,Z961⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z453,(R (R Z4441 u32 32) u96 96),Z453,Z453⟩,⟨(R u7 Z1143 7),Z5367,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z6764,Z2038,Z2038⟩,(R u57 Z2943 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4828 u32 32) u96 96),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1347 28),(R Z5549 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u44 Z2259 44),Z7002,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5069,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5689 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7769,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3992,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z987 28),Z5258,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1914,(R Z5837 u124 124),Z1914,Z1914⟩,Z2827⟩,⟨⟨Z485,(R Z4469 u100 100),Z485,Z485⟩,⟨Z1182,(R Z5417 u124 124),Z1182,Z1182⟩,⟨(R Z2077 u100 100),Z6812,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z650,Z4852,Z650,Z650⟩,⟨(R Z1391 u92 92),(R (R (R Z5591 u32 32) u96 96) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7119,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3778,Z162,Z162⟩,⟨Z894,(R (R Z5122 u32 32) u96 96),Z894,Z894⟩,⟨Z1735,(R Z5706 u100 100),Z1735,Z1735⟩,(R u116 Z2649 116)⟩,⟨⟨(R u7 Z340 7),(R (R Z4138 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1049,Z5302,Z1049,Z1049⟩,⟨Z1951,(R Z5869 u124 124),Z1951,Z1951⟩,Z2859⟩,⟨⟨(R u107 Z523 107),Z4734,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1230 u96 96),(R (R Z5452 u100 100) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2126 121),Z6864,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z700 u110 110),(R Z4887 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1447,(R (R Z5611 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u107 Z2433 107),Z7260,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R (R Z4966 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1553,Z1553⟩,⟨(R (R Z2505 u108 108) u128 128),Z7495,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z940,(R Z5206 u124 124),Z940,Z940⟩,⟨(R Z1791 u43 43),(R Z5752 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2723⟩,⟨⟨(R u65 Z415 65),(R (R Z4372 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1104 94),(R (R Z5347 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2007 71),Z6716,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u28 Z563 28),(R (R Z4800 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,(R (R Z5515 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R u107 Z2236 107) u108 108),Z6923,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u96 96),Z5015,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1598,(R (R Z5661 u100 100) u124 124),Z1598,Z1598⟩,⟨Z2560,Z7607,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z968,(R (R Z5242 u32 32) u96 96),Z968,Z968⟩,⟨Z1879,Z5782,Z1879,Z1879⟩,(R u62 Z2774 62)⟩,⟨⟨Z467,(R (R Z4448 u32 32) u96 96),Z467,Z467⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z6790,Z2047,Z2047⟩,(R u57 Z2947 57)⟩,⟨⟨Z605,(R (R Z4833 u32 32) u96 96),Z605,Z605⟩,⟨Z1359,(R Z5570 u124 124),Z1359,Z1359⟩,⟨(R u44 (R Z2267 u43 43) 44),Z7016,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R (R Z5089 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5693 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z7777,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3999 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1002,(R Z5266 u124 124),Z1002,Z1002⟩,⟨Z1922,Z5849,Z1922,Z1922⟩,Z2834⟩,⟨⟨Z489,(R Z4488 u100 100),Z489,Z489⟩,⟨(R Z1203 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u100 100),Z6830,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨(R u28 Z1397 28),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2347 u125 125),Z7158,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨Z166,Z3786,Z166,Z166⟩,⟨Z903,(R (R Z5126 u32 32) u96 96),Z903,Z903⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,Z2656⟩,⟨⟨(R u7 Z344 7),(R Z4184 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,(R Z5308 u124 124),Z1058,Z1058⟩,⟨(R (R Z1971 u110 110) u118 118),Z6029,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2864⟩,⟨⟨Z531,(R Z4749 u124 124),Z531,Z531⟩,⟨(R Z1234 u96 96),Z5467,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2145,Z6886,Z2145,Z2145⟩,Z3211⟩,⟨⟨(R u7 Z713 7),(R Z4899 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1472 u30 30),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2438 107),Z7299,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z4919 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1485,Z1485⟩,⟨(R u107 Z2446 107),Z7364,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R Z189 u100 100),Z3805,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z909,(R Z5146 u124 124),Z909,Z909⟩,⟨(R Z1760 u100 100),Z5734,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u116 Z2693 116)⟩,⟨⟨(R u71 Z365 71),(R Z4248 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,(R Z5315 u100 100),Z1072,Z1072⟩,⟨Z1977,Z6313,Z1977,Z1977⟩,Z2872⟩,⟨⟨Z546,(R (R Z4771 u32 32) u96 96),Z546,Z546⟩,⟨(R u57 Z1245 57),(R Z5497 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6892,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z779 u32 32),(R (R Z4984 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1574 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2518 57),Z7531,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z945,Z5216,Z945,Z945⟩,⟨Z1819,Z5769,Z1819,Z1819⟩,Z2741⟩,⟨⟨(R u65 Z427 65),(R Z4416 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1125 u118 118),(R Z5352 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2933 57)⟩,⟨⟨Z574,(R Z4811 u124 124),Z574,Z574⟩,⟨(R u94 Z1320 94),(R (R Z5530 u100 100) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u107 Z2241 107),Z6938,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z5045 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u96 96),(R Z5669 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2584 u52 52),Z7659,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3885,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z973,(R Z5247 u100 100),Z973,Z973⟩,⟨Z1898,Z5787,Z1898,Z1898⟩,(R u62 Z2786 62)⟩,⟨⟨Z477,(R (R Z4460 u32 32) u96 96),Z477,Z477⟩,⟨(R u71 Z1167 71),Z5404,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6800,Z2058,Z2058⟩,(R u121 Z2961 121)⟩,⟨⟨Z631,(R Z4839 u100 100),Z631,Z631⟩,⟨Z1384,(R Z5582 u124 124),Z1384,Z1384⟩,⟨(R Z2318 u46 46),Z7060,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,Z5111,Z879,Z879⟩,⟨Z1712,(R Z5699 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z7826,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 Z1012 116),(R Z5290 u124 124),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1931,(R Z5858 u124 124),Z1931,Z1931⟩,Z2850⟩,⟨⟨Z499,(R Z4584 u124 124),Z499,Z499⟩,⟨Z1212,(R (R Z5439 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6838,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4867,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1408 28),(R (R Z5602 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2417,Z7203,Z2417,Z2417⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),(R (R Z4939 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5634 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u44 Z2461 44),Z7453,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z914,(R Z5185 u124 124),Z914,Z914⟩,⟨(R Z1764 u100 100),Z5740,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z4308 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,(R Z5338 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2876⟩,⟨⟨(R u44 Z553 44),Z4777,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1270 121),(R Z5506 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2226 107),Z6896,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z788,(R (R Z4988 u32 32) u96 96),Z788,Z788⟩,⟨Z1579,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z7579,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z952,(R Z5233 u124 124),Z952,Z952⟩,⟨Z1825,Z5775,Z1825,Z1825⟩,Z2761⟩,⟨⟨Z436,(R (R Z4428 u32 32) u96 96),Z436,Z436⟩,⟨(R u7 Z1137 7),(R Z5359 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6749,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z594 u108 108),(R Z4824 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1341,Z5544,Z1341,Z1341⟩,⟨(R u44 Z2256 44),Z6983,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R (R Z5060 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5683 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z7704,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z981 28),(R Z5255 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1903,(R Z5830 u124 124),Z1903,Z1903⟩,(R u62 Z2792 62)⟩,⟨⟨Z481,(R (R (R Z4464 u32 32) u96 96) u124 124),Z481,Z481⟩,⟨(R u71 Z1174 71),(R Z5410 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6809,Z2071,Z2071⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z646,(R (R Z4847 u100 100) u124 124),Z646,Z646⟩,⟨(R Z1388 u92 92),(R (R (R Z5587 u32 32) u96 96) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2332,Z7074,Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z888,(R (R Z5119 u32 32) u96 96),Z888,Z888⟩,⟨Z1726,(R (R Z5703 u100 100) u124 124),Z1726,Z1726⟩,(R u116 Z2646 116)⟩,⟨⟨(R u7 Z336 7),(R (R Z4072 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,Z5299,Z1032,Z1032⟩,⟨(R Z1945 u46 46),(R Z5864 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2854⟩,⟨⟨(R Z518 u43 43),(R Z4716 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1224,(R Z5444 u100 100),Z1224,Z1224⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6855,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z689,Z4884,Z689,Z689⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5607 u32 32) u96 96),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u107 Z2428 107),Z7218,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R Z4950 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5638 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7489,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,Z5197,Z926,Z926⟩,⟨Z1788,Z5747,Z1788,Z1788⟩,(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z4320 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1083,(R (R Z5344 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u7 Z1995 7),Z6597,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u28 Z558 28),(R Z4787 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1277 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6905,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,(R (R Z5000 u100 100) u124 124),Z799,Z799⟩,⟨Z1594,(R Z5657 u100 100),Z1594,Z1594⟩,⟨(R u121 Z2550 121),Z7598,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z297,Z3877,Z297,Z297⟩,⟨Z964,(R (R Z5237 u32 32) u96 96),Z964,Z964⟩,⟨(R u44 Z1833 44),Z5779,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z456,(R (R Z4442 u32 32) u96 96),Z456,Z456⟩,⟨(R u7 Z1145 7),Z5369,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6770,Z2041,Z2041⟩,(R u57 Z2944 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4830 u32 32) u96 96),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1349 28),Z5562,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u44 Z2260 44),Z7003,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R Z5071 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5690 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7770,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3996,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z997,Z5262,Z997,Z997⟩,⟨Z1919,(R Z5841 u124 124),Z1919,Z1919⟩,Z2830⟩,⟨⟨Z486,(R Z4472 u100 100),Z486,Z486⟩,⟨Z1186,(R (R Z5418 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2078 u100 100),Z6813,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3018⟩,⟨⟨Z651,Z4856,Z651,Z651⟩,⟨(R Z1392 u92 92),(R (R (R Z5592 u32 32) u96 96) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7137,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3456⟩⟩,⟨⟨⟨Z163,Z3780,Z163,Z163⟩,⟨Z895,(R (R Z5123 u32 32) u96 96),Z895,Z895⟩,⟨Z1743,(R (R Z5707 u100 100) u124 124),Z1743,Z1743⟩,Z2651⟩,⟨⟨(R u7 Z341 7),(R (R Z4139 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1050,Z5303,Z1050,Z1050⟩,⟨Z1954,Z5870,Z1954,Z1954⟩,Z2860⟩,⟨⟨Z525,(R (R Z4738 u32 32) u96 96),Z525,Z525⟩,⟨Z1231,Z5454,Z1231,Z1231⟩,⟨(R u121 Z2128 121),Z6877,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z705,Z4888,Z705,Z705⟩,⟨Z1461,(R (R Z5612 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u107 Z2434 107),Z7264,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),Z4978,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1565,(R (R Z5642 u32 32) u96 96),Z1565,Z1565⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7500,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z941,(R (R Z5209 u32 32) u96 96),Z941,Z941⟩,⟨(R u107 Z1802 107),Z5762,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2726⟩,⟨⟨(R u65 Z418 65),(R Z4376 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1107 94),(R (R Z5348 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2010 71),Z6717,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u44 Z564 44),(R Z4801 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u28 Z1291 28),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6924,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u96 96),(R Z5019 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1600 u96 96),(R Z5665 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2567,Z7613,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R (R Z5243 u32 32) u96 96),Z969,Z969⟩,⟨Z1893,Z5783,Z1893,Z1893⟩,(R u62 Z2777 62)⟩,⟨⟨Z469,(R (R Z4450 u32 32) u96 96),Z469,Z469⟩,⟨(R u71 Z1158 71),(R Z5380 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6793,Z2052,Z2052⟩,(R u57 Z2948 57)⟩,⟨⟨Z609,(R (R Z4834 u32 32) u96 96),Z609,Z609⟩,⟨Z1367,(R Z5575 u124 124),Z1367,Z1367⟩,⟨Z2295,Z7038,Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨Z859,(R Z5090 u100 100),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5694 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7781,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4000 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 Z1003 116),Z5267,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1923,(R Z5850 u124 124),Z1923,Z1923⟩,Z2836⟩,⟨⟨Z490,(R Z4500 u100 100),Z490,Z490⟩,⟨(R Z1204 u32 32),(R (R Z5435 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,(R u57 Z3029 57)⟩,⟨⟨Z657,Z4863,Z657,Z657⟩,⟨(R u28 Z1398 28),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,Z7173,Z2401,Z2401⟩,Z3472⟩⟩,⟨⟨⟨Z179,Z3787,Z179,Z179⟩,⟨Z904,(R Z5127 u100 100),Z904,Z904⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,Z2657⟩,⟨⟨(R u71 Z361 71),Z4187,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1062,Z5309,Z1062,Z1062⟩,⟨(R Z1973 u118 118),Z6031,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2865⟩,⟨⟨(R u107 Z532 107),Z4754,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1235,Z5470,Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z6887,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3231⟩,⟨⟨(R u7 Z714 7),(R Z4901 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1475 94),(R (R Z5616 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2439 107),Z7300,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z4921,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R (R Z5631 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2451,Z7365,Z2451,Z2451⟩⟩,⟨⟨(R Z190 u100 100),Z3806,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z910,(R Z5170 u124 124),Z910,Z910⟩,⟨(R Z1761 u100 100),(R Z5736 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2696 116)⟩,⟨⟨(R u71 Z366 71),(R (R Z4262 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,Z5320,Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z6315,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2873⟩,⟨⟨(R u28 Z549 28),(R Z4772 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),(R Z5501 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6893,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,(R (R Z4985 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1575 u32 32),(R (R Z5647 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u121 Z2535 121),Z7532,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z947,Z5218,Z947,Z947⟩,⟨(R u44 Z1820 44),Z5770,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2744⟩,⟨⟨(R u65 Z428 65),Z4420,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R Z5353 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6732,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2935 57)⟩,⟨⟨Z577,(R (R Z4813 u32 32) u96 96),Z577,Z577⟩,⟨Z1322,(R Z5531 u100 100),Z1322,Z1322⟩,⟨(R u44 Z2253 44),Z6939,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1605,(R (R Z5670 u100 100) u124 124),Z1605,Z1605⟩,⟨Z2585,Z7681,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z316 7),Z3886,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z975 28),(R Z5248 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,(R Z5788 u124 124),Z1899,Z1899⟩,(R u62 Z2787 62)⟩,⟨⟨Z478,(R (R (R Z4461 u32 32) u96 96) u124 124),Z478,Z478⟩,⟨(R u71 Z1169 71),(R Z5406 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,Z6805,Z2059,Z2059⟩,(R u121 Z2962 121)⟩,⟨⟨Z635,(R Z4842 u100 100),Z635,Z635⟩,⟨Z1385,Z5583,Z1385,Z1385⟩,⟨(R Z2319 u46 46),Z7061,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R (R (R Z5115 u32 32) u96 96) u100 100),Z882,Z882⟩,⟨Z1720,(R (R Z5700 u100 100) u124 124),Z1720,Z1720⟩,(R u116 Z2643 116)⟩,⟨⟨(R u71 Z333 71),Z4024,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u116 Z1015 116),Z5292,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1934,Z5859,Z1934,Z1934⟩,Z2851⟩,⟨⟨Z514,(R Z4644 u124 124),Z514,Z514⟩,⟨Z1215,(R (R Z5440 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2115 121),Z6848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z679,Z4876,Z679,Z679⟩,⟨(R u28 Z1409 28),(R (R Z5604 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2423 u43 43),Z7204,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z4941,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5635 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2463,Z7456,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R Z5188 u124 124),Z915,Z915⟩,⟨Z1765,(R Z5741 u124 124),Z1765,Z1765⟩,(R u116 (R Z2715 u100 100) 116)⟩,⟨⟨(R u71 Z370 71),(R (R Z4317 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6513,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2877⟩,⟨⟨(R u28 Z554 28),(R Z4782 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),(R Z5508 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2228 107),Z6898,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,(R (R (R Z4989 u32 32) u96 96) u124 124),Z791,Z791⟩,⟨Z1590,(R (R Z5651 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u121 Z2544 121),Z7582,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z3874,Z294,Z294⟩,⟨Z956,Z5234,Z956,Z956⟩,⟨(R u44 Z1827 44),Z5776,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2764⟩,⟨⟨Z440,(R (R Z4432 u32 32) u96 96),Z440,Z440⟩,⟨(R u7 Z1139 7),(R (R Z5361 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6755,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R (R Z4826 u32 32) u96 96) u100 100),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1343 28),Z5545,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u44 Z2257 44),Z6987,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R Z5061 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5686 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z7707,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),Z3979,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z982,(R (R Z5256 u100 100) u124 124),Z982,Z982⟩,⟨Z1905,(R Z5833 u124 124),Z1905,Z1905⟩,Z2825⟩,⟨⟨Z482,(R (R Z4466 u32 32) u96 96),Z482,Z482⟩,⟨(R u71 Z1175 71),(R Z5413 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,Z6810,Z2072,Z2072⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z647,(R Z4848 u100 100),Z647,Z647⟩,⟨(R Z1389 u92 92),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,Z3443⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z891,(R (R Z5120 u32 32) u96 96),Z891,Z891⟩,⟨Z1729,(R Z5704 u100 100),Z1729,Z1729⟩,(R u116 Z2647 116)⟩,⟨⟨(R u7 Z337 7),(R Z4076 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,Z5300,Z1044,Z1044⟩,⟨(R Z1949 u46 46),(R Z5866 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2855⟩,⟨⟨(R Z519 u43 43),(R Z4724 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1227,(R Z5447 u100 100),Z1227,Z1227⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6856,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u44 (R u28 Z3081 28) 44)⟩,⟨⟨(R u94 Z692 94),Z4885,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5609 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2430,Z7227,Z2430,Z2430⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),Z4951,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5639 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7490,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z5202,Z935,Z935⟩,⟨(R Z1789 u43 43),(R Z5748 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2719⟩,⟨⟨(R u1 Z392 1),(R Z4322 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,(R (R Z5345 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u28 Z560 28),Z4792,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1279 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2234 107),Z6906,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z802,(R Z5001 u100 100),Z802,Z802⟩,⟨Z1595,(R Z5658 u100 100),Z1595,Z1595⟩,⟨(R u121 Z2551 121),Z7600,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z298,Z3878,Z298,Z298⟩,⟨Z966,(R (R Z5240 u32 32) u96 96),Z966,Z966⟩,⟨(R u44 Z1836 44),Z5780,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z459,(R (R Z4443 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1146 7),(R Z5371 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z6779,Z2042,Z2042⟩,(R u57 Z2945 57)⟩,⟨⟨Z599,(R (R Z4831 u32 32) u96 96),Z599,Z599⟩,⟨Z1352,(R Z5564 u124 124),Z1352,Z1352⟩,⟨(R u44 Z2261 44),Z7004,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R (R Z5075 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R (R Z5691 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z7771,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3997 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z999,Z5264,Z999,Z999⟩,⟨Z1920,(R Z5845 u124 124),Z1920,Z1920⟩,Z2831⟩,⟨⟨Z487,(R Z4484 u100 100),Z487,Z487⟩,⟨Z1195,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1195,Z1195⟩,⟨(R Z2079 u100 100),Z6817,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3019 57)⟩,⟨⟨Z652,(R Z4857 u124 124),Z652,Z652⟩,⟨Z1393,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),Z7139,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3458⟩⟩,⟨⟨⟨Z164,Z3782,Z164,Z164⟩,⟨Z897,(R (R Z5124 u32 32) u96 96),Z897,Z897⟩,⟨Z1744,Z5709,Z1744,Z1744⟩,Z2652⟩,⟨⟨(R u7 Z342 7),(R (R Z4140 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,(R Z5305 u124 124),Z1053,Z1053⟩,⟨Z1957,(R Z5871 u124 124),Z1957,Z1957⟩,Z2862⟩,⟨⟨(R u107 Z526 107),(R Z4739 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1232 u96 96),Z5458,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z707 7),(R Z4892 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1469 u30 30),(R (R Z5613 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,Z7295,Z2435,Z2435⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z754,(R (R (R Z4979 u32 32) u96 96) u100 100),Z754,Z754⟩,⟨Z1566,(R (R Z5643 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2507,Z7503,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z942,(R Z5210 u100 100),Z942,Z942⟩,⟨(R u107 Z1805 107),(R Z5766 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2729⟩,⟨⟨(R u65 Z421 65),Z4392,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,(R (R Z5349 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2914⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z4803,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u28 Z1302 28),(R (R Z5520 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6925,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z5020,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1601 u96 96),(R Z5666 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2570,Z7634,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z970,(R (R Z5244 u32 32) u96 96),Z970,Z970⟩,⟨Z1894,(R Z5784 u124 124),Z1894,Z1894⟩,(R u62 Z2780 62)⟩,⟨⟨Z470,(R (R Z4452 u32 32) u96 96),Z470,Z470⟩,⟨(R u71 Z1161 71),Z5391,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z6794,Z2053,Z2053⟩,(R u121 Z2955 121)⟩,⟨⟨Z615,(R (R Z4835 u32 32) u96 96),Z615,Z615⟩,⟨Z1378,Z5576,Z1378,Z1378⟩,⟨Z2310,Z7041,Z2310,Z2310⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z5098,Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5695 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z7788,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4004 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 Z1006 116),Z5271,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1924,(R Z5852 u124 124),Z1924,Z1924⟩,Z2839⟩,⟨⟨Z491,(R (R Z4505 u100 100) u124 124),Z491,Z491⟩,⟨Z1205,(R (R Z5436 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z6832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3031 57)⟩,⟨⟨Z663,Z4864,Z663,Z663⟩,⟨(R u28 Z1402 28),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2404,Z7179,Z2404,Z2404⟩,Z3473⟩⟩,⟨⟨⟨Z181,Z3789,Z181,Z181⟩,⟨Z905,(R Z5131 u100 100),Z905,Z905⟩,⟨Z1757,Z5714,Z1757,Z1757⟩,Z2658⟩,⟨⟨(R u71 Z362 71),(R (R Z4202 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1064,(R Z5310 u124 124),Z1064,Z1064⟩,⟨(R (R Z1974 u110 110) u118 118),Z6057,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2866⟩,⟨⟨(R u107 Z535 107),(R (R Z4755 u32 32) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u57 Z1239 57),(R Z5471 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z6888,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4903 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1476 94),(R (R Z5625 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2440 107),Z7332,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R (R Z4924 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R (R Z5632 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2454,Z7369,Z2454,Z2454⟩⟩,⟨⟨(R Z191 u100 100),Z3818,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z911,(R Z5176 u124 124),Z911,Z911⟩,⟨(R Z1762 u100 100),Z5738,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2699 116)⟩,⟨⟨(R u71 Z367 71),(R (R Z4263 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1074,(R Z5325 u124 124),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z6383,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2874⟩,⟨⟨Z551,Z4774,Z551,Z551⟩,⟨(R u121 Z1265 121),Z5502,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6894,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u32 32),(R (R Z4986 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1576 u32 32),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u121 Z2538 121),Z7538,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z948,(R Z5220 u124 124),Z948,Z948⟩,⟨Z1822,(R Z5772 u124 124),Z1822,Z1822⟩,Z2757⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5356 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2936 57)⟩,⟨⟨Z583,Z4816,Z583,Z583⟩,⟨(R u94 Z1331 94),Z5532,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u44 Z2254 44),Z6950,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R Z5052 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5671 u100 100),Z1659,Z1659⟩,⟨(R Z2586 u52 52),Z7697,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3922 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z976,(R Z5252 u100 100),Z976,Z976⟩,⟨Z1900,(R Z5821 u124 124),Z1900,Z1900⟩,(R u62 Z2789 62)⟩,⟨⟨Z479,(R (R (R Z4462 u32 32) u96 96) u124 124),Z479,Z479⟩,⟨(R u71 Z1171 71),Z5407,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z6806,Z2064,Z2064⟩,(R u121 Z2963 121)⟩,⟨⟨Z641,(R Z4844 u100 100),Z641,Z641⟩,⟨Z1386,(R Z5584 u124 124),Z1386,Z1386⟩,⟨(R Z2320 u46 46),Z7070,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,(R (R Z5116 u32 32) u96 96),Z884,Z884⟩,⟨Z1723,(R Z5701 u100 100),Z1723,Z1723⟩,(R u116 Z2644 116)⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,⟨(R Z1017 u92 92),Z5294,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1937,(R Z5860 u124 124),Z1937,Z1937⟩,Z2852⟩,⟨⟨(R Z515 u43 43),(R Z4668 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1220,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1220,Z1220⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u94 Z681 94),(R Z4881 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1410 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2426 u43 43),Z7210,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z4945,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u44 Z2472 44),Z7458,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z5192 u124 124),Z917,Z917⟩,⟨Z1771,Z5744,Z1771,Z1771⟩,(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩,⟨⟨Z386,(R (R Z4318 u32 32) u96 96),Z386,Z386⟩,⟨Z1079,(R (R Z5341 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6515,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2878⟩,⟨⟨(R u44 Z555 44),Z4783,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1274 121),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2230 107),Z6900,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R (R Z4990 u32 32) u96 96),Z795,Z795⟩,⟨Z1591,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1591,Z1591⟩,⟨(R u121 Z2547 121),Z7587,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z3875,Z295,Z295⟩,⟨Z958,(R (R (R Z5235 u32 32) u96 96) u100 100),Z958,Z958⟩,⟨(R u44 Z1829 44),(R Z5777 u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z452,(R (R Z4440 u32 32) u96 96),Z452,Z452⟩,⟨(R u7 Z1141 7),Z5363,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z6761,Z2035,Z2035⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4827 u32 32) u96 96),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1346 28),Z5548,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u44 Z2258 44),Z7001,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z5063,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),(R Z5687 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),Z7713,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z984 28),(R Z5257 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,Z2826⟩,⟨⟨Z484,(R (R Z4468 u32 32) u96 96),Z484,Z484⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨Z2076,Z6811,Z2076,Z2076⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z649,Z4849,Z649,Z649⟩,⟨(R Z1390 u92 92),(R (R (R Z5590 u32 32) u96 96) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2336,Z7106,Z2336,Z2336⟩,Z3446⟩⟩,⟨⟨⟨Z160,Z3775,Z160,Z160⟩,⟨Z892,(R (R Z5121 u32 32) u96 96),Z892,Z892⟩,⟨Z1732,(R (R Z5705 u100 100) u124 124),Z1732,Z1732⟩,(R u116 Z2648 116)⟩,⟨⟨(R u7 Z339 7),(R Z4116 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,(R Z5301 u124 124),Z1046,Z1046⟩,⟨(R Z1950 u46 46),(R Z5868 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2856⟩,⟨⟨Z522,(R Z4732 u124 124),Z522,Z522⟩,⟨(R Z1229 u96 96),(R Z5448 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6858,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u94 Z695 94),Z4886,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5610 u32 32) u96 96),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u107 Z2432 107),Z7258,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R (R Z4953 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5640 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7492,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z938,Z5204,Z938,Z938⟩,⟨(R Z1790 u43 43),(R Z5750 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2722⟩,⟨⟨(R u1 Z398 1),(R (R Z4370 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,(R (R Z5346 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z4797 u124 124),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u121 Z1280 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2235 107),Z6920,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),Z5002,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1597,(R Z5660 u100 100),Z1597,Z1597⟩,⟨Z2556,Z7605,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z967,(R (R Z5241 u32 32) u96 96),Z967,Z967⟩,⟨Z1871,(R Z5781 u124 124),Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨Z461,(R (R Z4444 u32 32) u96 96),Z461,Z461⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,(R u57 Z2946 57)⟩,⟨⟨Z602,(R (R Z4832 u32 32) u96 96),Z602,Z602⟩,⟨Z1358,Z5565,Z1358,Z1358⟩,⟨(R u44 Z2262 44),Z7008,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),(R Z5086 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5692 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7775,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3998 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 Z1000 116),Z5265,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1921,(R Z5848 u124 124),Z1921,Z1921⟩,Z2832⟩,⟨⟨Z488,(R Z4487 u100 100),Z488,Z488⟩,⟨Z1198,(R (R Z5432 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2081 u100 100),Z6818,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R u28 Z1396 28),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7144,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3469⟩⟩,⟨⟨⟨Z165,Z3784,Z165,Z165⟩,⟨Z899,(R (R (R Z5125 u32 32) u96 96) u124 124),Z899,Z899⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,Z2655⟩,⟨⟨(R u7 Z343 7),(R Z4144 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,Z5307,Z1056,Z1056⟩,⟨Z1963,(R Z5872 u124 124),Z1963,Z1963⟩,Z2863⟩,⟨⟨(R u107 Z529 107),Z4741,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1233 u96 96),Z5466,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u44 Z2138 44),Z6885,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z710 7),(R Z4896 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1470 u30 30),(R (R Z5614 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,Z7298,Z2437,Z2437⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4980 u32 32) u96 96),Z758,Z758⟩,⟨Z1568,(R (R Z5644 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z7513,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3837,Z267,Z267⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨(R u107 Z1808 107),Z5767,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2735⟩,⟨⟨(R u65 Z422 65),Z4396,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1113 94),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2013 71),Z6720,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z4806,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R Z1313 u30 30),(R Z5522 u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6934,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z5038,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1602 u96 96),(R Z5667 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2581 u52 52),Z7652,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z971,(R (R (R Z5245 u32 32) u96 96) u124 124),Z971,Z971⟩,⟨Z1895,Z5785,Z1895,Z1895⟩,(R u62 Z2781 62)⟩,⟨⟨Z473,(R (R Z4454 u32 32) u96 96),Z473,Z473⟩,⟨(R u71 Z1163 71),Z5397,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z6795,Z2054,Z2054⟩,(R u121 Z2956 121)⟩,⟨⟨Z621,(R (R (R Z4836 u32 32) u96 96) u124 124),Z621,Z621⟩,⟨Z1379,(R Z5579 u124 124),Z1379,Z1379⟩,⟨Z2313,Z7056,Z2313,Z2313⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,(R Z5100 u124 124),Z875,Z875⟩,⟨(R u65 Z1703 65),(R (R Z5696 u100 100) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),Z7790,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4020,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1008,Z5274,Z1008,Z1008⟩,⟨Z1925,(R Z5855 u124 124),Z1925,Z1925⟩,Z2848⟩,⟨⟨Z492,(R (R Z4507 u100 100) u124 124),Z492,Z492⟩,⟨(R Z1207 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),Z6833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4865,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1403 28),(R (R Z5598 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2405,Z7193,Z2405,Z2405⟩,Z3489⟩⟩,⟨⟨⟨Z184,Z3801,Z184,Z184⟩,⟨Z906,(R Z5134 u100 100),Z906,Z906⟩,⟨Z1758,(R Z5715 u124 124),Z1758,Z1758⟩,Z2659⟩,⟨⟨(R u71 Z363 71),(R (R Z4204 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1067,(R Z5312 u124 124),Z1067,Z1067⟩,⟨(R (R Z1975 u110 110) u118 118),Z6067,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2868⟩,⟨⟨(R u107 Z538 107),Z4769,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u57 Z1242 57),Z5472,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4907,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1478 94),(R (R Z5626 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2443,Z7334,Z2443,Z2443⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36774 ok36774)
