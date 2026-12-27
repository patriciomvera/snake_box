import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s33685 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 126456052383911) (lf 8043744298613848326220) (lf 126456052383911) (lf 126456052383911)) (node (lf 42336231399437) (lf 7969876227838769135638) (lf 42336231399437) (lf 42336231399437)) (lf 128108541542568)) (node (node (lf 1140957193) (lf 8855491081263790243864) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 7010438362724686807048) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761491) (lf 7969885240535582031904) (lf 1761491) (lf 1761491)) (lf 974931)) (node (node (lf 5972893719) (lf 1035922479140896812) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841255) (lf 7453151215494289850380) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7231979457584931782704) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 4228112407) (lf 8634103146174271488052) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 6493974571253223391252) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7969930297422576746566) (lf 7047258181) (lf 7047258181)) (lf 3539285))) (node (node (node (lf 188423) (lf 1008923970718318603) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 8486484175180238897236) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 8560262110191096102934) (lf 6376005711) (lf 6376005711)) (lf 876589)) (node (node (lf 14026940553) (lf 112160655638556) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 6493992579054663139336) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 7969741127546529169444) (lf 52232775720983) (lf 52232775720983)) (lf 7986798679)) (node (node (lf 119307280490633) (lf 8634085127377715462188) (lf 119307280490633) (lf 119307280490633)) (node (lf 434201) (lf 6493974566855176880140) (lf 434201) (lf 434201)) (node (lf 6510338139) (lf 7969930285327948841008) (lf 6510338139) (lf 6510338139)) (lf 3195179)) (node (node (lf 6509830173) (lf 7896161326730020814902) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 8781442893991406600212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 8781650092559614853200) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 128104447385737) (lf 125358687682646) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 8560145018799807512602) (lf 16040714439) (lf 16040714439)) (lf 132507192090855)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390276241) (lf 7674701293364533772296) (lf 97318390276241) (lf 97318390276241)) (node (lf 118211661586583) (lf 7453340380972290916390) (lf 118211661586583) (lf 118211661586583)) (lf 3260675)) (node (node (lf 120409073885339) (lf 8633913994989921583156) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 7969786150348663422988) (lf 104466155389082) (lf 104466155389082)) (node (lf 1004422578034032798) (lf 8191246185913173721150) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506491)) (node (node (lf 2617548835) (lf 7896125300132025040954) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 6493974572352735019030) (lf 48933703852101) (lf 48933703852101)) (lf 135805726941383) (lf 3441003))) (node (node (node (lf 139275) (lf 8265060162915189489688) (lf 139275) (lf 139275)) (node (lf 102266259734699) (lf 8855491123045232099428) (lf 102266259734699) (lf 102266259734699)) (node (lf 132505178579089) (lf 8191147090228696973344) (lf 132505178579089) (lf 132505178579089)) (lf 62129856716849)) (node (node (lf 118209782161559) (lf 112161460944936) (lf 118209782161559) (lf 118209782161559)) (node (lf 102266796671155) (lf 8191291192222633558024) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106505241) (lf 7010555475006696325162) (lf 48934106505241) (lf 48934106505241)) (lf 3244303)) (node (node (lf 88521223397517) (lf 8855392017465150701620) (lf 88521223397517) (lf 88521223397517)) (node (lf 516145) (lf 8191327223218675843084) (lf 516145) (lf 516145)) (node (lf 15101272273) (lf 8191246189211708604484) (lf 15101272273) (lf 15101272273)) (lf 3424585)) (node (node (lf 125356406571173) (lf 13690830920) (lf 125356406571173) (lf 125356406571173)) (node (lf 99740291233317385855918090) (lf 7453277321781414592534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 57731273269289) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 1080962874132037643) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 8634085144969901506636) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167947789) (lf 7674737329858134196246) (lf 5167947789) (lf 5167947789)) (lf 61030076604459)) (node (node (lf 2214731785) (lf 8633832917002489233436) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 7969669054559328321544) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 8560199065293870940192) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1666396739890462770)) (node (node (lf 2214797321) (lf 8043699245025388494892) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322663) (lf 8559955859918876213260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 8191210149419573297200) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321)) (node (node (lf 10805829783) (lf 8855491096656953032756) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512800755716) (lf 7674566191972782178324) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474425509) (lf 8191327255104513048646) (lf 128108474425509) (lf 128108474425509)) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 16107044875) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670217) (lf 8634085149367948017748) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 7010483408616565243930) (lf 7449731147) (lf 7449731147)) (lf 827469)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 7231871349203642138632) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 8560081973902582349860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 972865490711134356) (lf 125355869110316) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115739) (lf 7674566187574735667212) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376054815) (lf 8560262124484747264048) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 88521357631641) (lf 116560447045686) (lf 88521357631641) (lf 88521357631641)) (node (lf 127008023109831) (lf 7674737328758622568468) (lf 127008023109831) (lf 127008023109831)) (lf 108203214782563847118569510) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 7822239225953552613400) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 8634085152666482901082) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 7453376403172240179226) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031)) (node (node (lf 116560313417877) (lf 7896026211044618059816) (lf 116560313417877) (lf 116560313417877)) (node (lf 797232803100295312) (lf 8781505937789120135176) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571270) (lf 8781505954281794551846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 119859250954395) (lf 1053941275965325364) (lf 119859250954395) (lf 119859250954395)) (node (lf 516155) (lf 7453340366678639755276) (lf 516155) (lf 516155)) (node (lf 53332689952801) (lf 7969930293024530235454) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 55528894275619) (lf 8855401027962940342330) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 7674566193072293806102) (lf 48933166948361) (lf 48933166948361)) (lf 9076870068535266394310) (lf 3162479))) (node (node (node (lf 385055) (lf 116558433779736) (lf 385055) (lf 385055)) (node (lf 128655344124075) (lf 131956831289446) (lf 128655344124075) (lf 128655344124075)) (node (lf 1080978823360118928) (lf 7674701306558673305632) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16175194345)) (node (node (lf 117659959230615) (lf 119858042454056) (lf 117659959230615) (lf 117659959230615)) (node (lf 3557072917) (lf 8781623031379431981064) (lf 3557072917) (lf 3557072917)) (node (lf 53332287234073) (lf 7969786166841337839658) (lf 53332287234073) (lf 53332287234073)) (lf 3162391)) (node (node (lf 87971467575444) (lf 117659824472116) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926021586976) (lf 6493929535256949604372) (lf 175926021586976) (lf 175926021586976)) (node (lf 1013431976446263456) (lf 7969930296323065118788) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244363)) (node (node (lf 56628540203047) (lf 14362001480) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 8781442895090918227990) (lf 129206509478091) (lf 129206509478091)) (lf 62129453998121) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 12482723851) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 125358016593996) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260804) (lf 7674755344256643710998) (lf 114362968260804) (lf 114362968260804)) (lf 130857656139978)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7010483398720960593928) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 8781587015776552484896) (lf 119311307530389) (lf 119311307530389)) (lf 1859795)) (node (node (lf 88520954929301) (lf 8855355984270085161004) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161190) (lf 7231799293808627335180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 7674728336952530599984) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 12819095707) (lf 8412553067204515938358) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 6494019607249497178132) (lf 125908377247941) (lf 125908377247941)) (node (lf 1044961022799544484) (lf 8781650087062056714310) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440987))) (node (node (node (lf 79791760605869319544422404) (lf 8855139800492854706200) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448523) (lf 8191075029336124031002) (lf 14027448523) (lf 14027448523)) (lf 62129856929895)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8560036922513145774088) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 8781505953182282924068) (lf 119311441748167) (lf 119311441748167)) (lf 210014640652350)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 8781370831999322030092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162911) (lf 7305793463174249873470) (lf 123710025162911) (lf 123710025162911)) (lf 3375413)) (node (node (lf 123705863938201) (lf 123157516910646) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259987013) (lf 8781587009179482718228) (lf 57729259987013) (lf 57729259987013)) (lf 131407277777095) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843385361) (lf 7969741125347505913888) (lf 62127843385361) (lf 62127843385361)) (lf 1080995317913796782)) (node (node (lf 47832447000599) (lf 8264979106917989695528) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026295952) (lf 8191237149027105013768) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061472918) (lf 7453376409769309945894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 18143888236557) (lf 8265060178308352278580) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 7305793435686459179020) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 8191327250706466537534) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227973)) (node (node (lf 88255274414894044227608580) (lf 125356808634426) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729796874249) (lf 7453232285785140805654) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902) (lf 3342703))) (node (node (node (lf 1302673) (lf 8265123213309972791320) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 5903588682303826657288) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8781505950983259668512) (lf 5839167571) (lf 5839167571)) (lf 16175194289)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148162708) (lf 5903624713299868942348) (lf 12148162708) (lf 12148162708)) (node (lf 123709622509721) (lf 7969849217236121141290) (lf 123709622509721) (lf 123709622509721)) (lf 3326231)) (node (node (lf 1302559) (lf 8855419039062914973748) (lf 1302559) (lf 1302559)) (node (lf 1859781) (lf 7969669061156398088212) (lf 1859781) (lf 1859781)) (node (lf 15504023779) (lf 8191327254005001420868) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 88859811120685952419553286) (lf 15033172040) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15772278987) (lf 7674701301061115166742) (lf 15772278987) (lf 15772278987)) (lf 13282160193960348811304) (lf 3441023)))) (node (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 131955086458956) (lf 7046766631) (lf 7046766631)) (node (lf 114362968211596) (lf 8191291199919214952470) (lf 114362968211596) (lf 114362968211596)) (lf 1071985919098699946)) (node (node (lf 11879456909) (lf 8633895967397272535068) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 7969714090555602108424) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 8560289137286418513952) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023543)) (node (node (lf 119307817394327) (lf 8043744281021662281772) (lf 119307817394327) (lf 119307817394327)) (node (lf 450613) (lf 8781325796003048243212) (lf 450613) (lf 450613)) (node (lf 120410617757850) (lf 8191246178216592326704) (lf 120410617757850) (lf 120410617757850)) (lf 3260711)) (node (node (lf 14966841503) (lf 12214403126) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512367419398) (lf 7231916391796985692180) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 61029942616135) (lf 8781695125257353756746) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 10201727113) (lf 8264898033328603856920) (lf 10201727113) (lf 10201727113)) (node (lf 128104984289447) (lf 8634058128869695373398) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893198023) (lf 7305703371390492999706) (lf 13893198023) (lf 13893198023)) (lf 7449960527)) (node (node (lf 46732801187861) (lf 128653330300956) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 8191147077034557440008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 7969786164642314584102) (lf 135804250415303) (lf 135804250415303)) (lf 1966304)) (node (node (lf 85231410240267290920763402) (lf 8633895980591412068404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 7010555458514021908492) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 8560172060188781084734) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309881)) (node (node (lf 1008894837821505688) (lf 131953610063926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535120453641) (lf 5903651740395191353366) (lf 44535120453641) (lf 44535120453641)) (lf 128108608413863) (lf 3228009))) (node (node (node (lf 94568470151309) (lf 1008889885857742872) (lf 94568470151309) (lf 94568470151309)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 7231916398394055458848) (lf 123709085573325) (lf 123709085573325)) (lf 1076488969238724782)) (node (node (lf 84023517546408279848181766) (lf 1008898681950765096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 8191246156226359771144) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 8191327237512327004198) (lf 48934106603593) (lf 48934106603593)) (lf 3260685)) (node (node (lf 1279039888305635340) (lf 112162266251316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015844192414) (lf 8191264172823892541452) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025179297) (lf 8781650082664010203198) (lf 123710025179297) (lf 123710025179297)) (lf 3260743)) (node (node (lf 125906229502117) (lf 963882476215304264) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 8781415873493153955862) (lf 1663051) (lf 1663051)) (lf 57731273498697) (lf 3424627))) (node (node (node (lf 1695903) (lf 8634103130781108699160) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 7010429355525432049672) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 8191237162221244547104) (lf 14430150867) (lf 14430150867)) (lf 132506789224625)) (node (node (lf 2214797335) (lf 6863008545114027376684) (lf 2214797335) (lf 2214797335)) (node (lf 4228309031) (lf 6493920523659648335884) (lf 4228309031) (lf 4228309031)) (node (lf 1008925627905638552) (lf 8560181056392919564330) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293467)) (node (node (lf 6375612447) (lf 8634085131775761973300) (lf 6375612447) (lf 6375612447)) (node (lf 1728715) (lf 7231817312605183361044) (lf 1728715) (lf 1728715)) (node (lf 1892579) (lf 7674755370644922777670) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 127005875314855) (lf 15704342600) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 8781505945485701529622) (lf 1679437) (lf 1679437)) (lf 132506789404841) (lf 810733698323546123))))) (node (node (node (node (node (lf 155653) (lf 837768490630152203) (lf 155653) (lf 155653)) (node (lf 1035927981531660455) (lf 117661435084876) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5167996941) (lf 8191237156723686408214) (lf 5167996941) (lf 5167996941)) (lf 131957033582760)) (node (node (lf 2214731789) (lf 128653061865496) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 7231799291609604079624) (lf 96768634421388) (lf 96768634421388)) (node (lf 1794259) (lf 8191246169420499304480) (lf 1794259) (lf 1794259)) (lf 974899)) (node (node (lf 2214797333) (lf 1080958476085690412) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 7674512144379207122956) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7305766433879904206896) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 6375596055) (lf 8855464075059188760628) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 7010483405318030360596) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 8191291226307494019142) (lf 57731139018789) (lf 57731139018789)) (lf 3359063))) (node (node (node (lf 319495) (lf 1053962166686400523) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 8634058127770183745620) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 8781623039076013375510) (lf 7449747535) (lf 7449747535)) (lf 925797)) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 7969732104954111623176) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8560036937906308562980) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 119307817394313) (lf 123156845821996) (lf 119307817394313) (lf 119307817394313)) (node (lf 335897) (lf 7010483400919983849484) (lf 335897) (lf 335897)) (node (lf 6510338135) (lf 8560226095687728234544) (lf 6510338135) (lf 6510338135)) (lf 3244331)) (node (node (lf 2214797329) (lf 8043735279319965663286) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 7305793440084505690132) (lf 14430101703) (lf 14430101703)) (node (lf 65427854647335) (lf 8560289168072744091736) (lf 65427854647335) (lf 65427854647335)) (lf 3440993))) (node (node (node (lf 352267) (lf 8264952076524132401176) (lf 352267) (lf 352267)) (node (lf 128104984289417) (lf 126458199326806) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 8781505947684724785178) (lf 16040845519) (lf 16040845519)) (lf 132507192090831)) (node (node (lf 98966516727957) (lf 819747495990444072) (lf 98966516727957) (lf 98966516727957)) (node (lf 132503030833321) (lf 7969849198544423469064) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068487) (lf 7969849215037097885734) (lf 135804653068487) (lf 135804653068487)) (lf 3318163)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 8560081960708442816524) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 8560181067388035842110) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 7010483406417541988374) (lf 57729796874309) (lf 57729796874309)) (lf 135805726941351) (lf 3457387))) (node (node (node (lf 385041) (lf 8412634115505134338072) (lf 385041) (lf 385041)) (node (lf 128654538801323) (lf 128658162139236) (lf 128654538801323) (lf 128654538801323)) (node (lf 132506252353681) (lf 8781442900588476366880) (lf 132506252353681) (lf 132506252353681)) (lf 7584161873)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 8560226073697495678984) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 7231916403891613597738) (lf 53332287332425) (lf 53332287332425)) (lf 3260687)) (node (node (lf 86322065875085) (lf 116560312827956) (lf 86322065875085) (lf 86322065875085)) (node (lf 516129) (lf 8560262104693537964044) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 8560181070686570725444) (lf 123709622460577) (lf 123709622460577)) (lf 3457353)) (node (node (lf 1368103) (lf 14227767368) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 7674638250666331865110) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 62129454227529) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 954865381221548043) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 123158993305676) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 7969885235038023893014) (lf 114912724082885) (lf 114912724082885)) (lf 13355938164155175485482)) (node (node (lf 3288473609) (lf 92369446043676) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8559964864919107715080) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 7969930276531855818784) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023651)) (node (node (lf 48930482233353) (lf 8265060173910305767468) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 8781316788803793485836) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 8560145030894435418160) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (node (lf 14295867589) (lf 8191075026037589147668) (lf 14295867589) (lf 14295867589)) (node (lf 128108474179749) (lf 8560262136579375169606) (lf 128108474179749) (lf 128108474179749)) (lf 3277145))) (node (node (node (lf 79790579942186610048679940) (lf 6198808653873847435288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 123159530176596) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 7231844337501482516506) (lf 6375989319) (lf 6375989319)) (lf 827437)) (node (node (lf 1543675923) (lf 8634058096983858167836) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7305658325498614562824) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 7231979450987862016036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805122822326)) (node (node (lf 972861642219094152) (lf 126455380754476) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576050203) (lf 7969714092754625363980) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 8781623053369664536624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 123705863954589) (lf 8412679167994082541622) (lf 123705863954589) (lf 123705863954589)) (node (lf 126458200178887) (lf 8781541973183208931348) (lf 126458200178887) (lf 126458200178887)) (lf 131407277777123) (lf 3457381))) (node (node (node (lf 80999653353768227677749252) (lf 7896026202248525037592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957384) (lf 123159932829786) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843418185) (lf 7674737332057157451802) (lf 62127843418185) (lf 62127843418185)) (lf 131407411994831)) (node (node (lf 954862087519273109) (lf 8043600163634562908200) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1080961229026328744) (lf 7305793433487435923464) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8191327264458147414166) (lf 7305793449980110340134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 119859250970779) (lf 1080962874132201524) (lf 119859250970779) (lf 119859250970779)) (node (lf 516151) (lf 7674701295563557027852) (lf 516151) (lf 516151)) (node (lf 53332287299617) (lf 8191291221909447508030) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 55528894275589) (lf 117660227125306) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 7969714098252183502870) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266394278) (lf 3244399))) (node (node (node (lf 647199) (lf 8043744270026546003992) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 7969849211738563002400) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507192074449)) (node (node (lf 963870386419859607) (lf 123156577386536) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1387137825643986964) (lf 8781695088973470040072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438467608) (lf 7231979454286396899370) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227927)) (node (node (lf 87971467575436) (lf 8265123228703135580212) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630405) (lf 7231799298206673846292) (lf 1630405) (lf 1630405)) (node (lf 1859683) (lf 8191291225207982391364) (lf 1859683) (lf 1859683)) (lf 3293515)) (node (node (lf 88858040197222780681601030) (lf 1008926169741606984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 7231979443291280621590) (lf 14698520779) (lf 14698520779)) (lf 13282160193960349040712) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 123151745351687) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 126457528238156) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 8560199059796312801302) (lf 936861435992506508) (lf 936861435992506508)) (lf 130857656139946)) (node (node (lf 5436219409) (lf 8633886960198017777692) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 7231844327605877866504) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 8191327234213792120864) (lf 119311307415701) (lf 119311307415701)) (lf 1859763)) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 7305586270103599759372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122060489244874) (lf 7969876242132420296752) (lf 122060489244874) (lf 122060489244874)) (lf 3162407)) (node (node (lf 14966579355) (lf 8486340043499488362550) (lf 14966579355) (lf 14966579355)) (node (lf 125358554316997) (lf 7305676346494193844244) (lf 125358554316997) (lf 125358554316997)) (node (lf 125909249589412) (lf 8781695123058330501190) (lf 125909249589412) (lf 125909249589412)) (lf 3473755))) (node (node (node (lf 79791760605869320014209030) (lf 85772107743256) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 8855491114249139077204) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 7010510430214329516058) (lf 14027448519) (lf 14027448519)) (lf 7584211051)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 8560054936911655288840) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881991) (lf 8781541981979301953572) (lf 122610110881991) (lf 122610110881991)) (lf 210014640521278)) (node (node (lf 50029859676187) (lf 7527091336166825705524) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414162721943142426) (lf 7010501415318493364236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099727) (lf 7453367415764194721854) (lf 122610245099727) (lf 122610245099727)) (lf 3391797)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8191327227616722354196) (lf 40136939708425) (lf 40136939708425)) (lf 131407277777063) (lf 3424615))) (node (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 131956025983066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 6494019613846566944800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 102265856147496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961228892078224) (lf 8560172030501967134728) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798001593970114710) (lf 7674737338654227218470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 15944730714125) (lf 8412634130898297126964) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 7674737324360576057356) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 8560262132181328658494) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162439)) (node (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 7969741119849947774998) (lf 57730333745161) (lf 57730333745161)) (lf 9076870067985174806694) (lf 3482023))) (node (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 5534689829625983565832) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 7305793446681575456800) (lf 6107603027) (lf 6107603027)) (lf 132507191877809)) (node (node (lf 13745439023113) (lf 131952670539816) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517749035156) (lf 6051198665889813790732) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622493337) (lf 8781505956480817807402) (lf 123709622493337) (lf 123709622493337)) (lf 3162395)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (node (lf 1663175) (lf 5903651739295679725588) (lf 1663175) (lf 1663175)) (node (lf 15772459235) (lf 8560262135479863541828) (lf 15772459235) (lf 15772459235)) (lf 3260753)) (node (node (lf 88859811120685952352403462) (lf 1080989262411497544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 7969849206241004863510) (lf 129207314800843) (lf 129207314800843)) (lf 13282160193960214593576) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 1008922871206674443) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 8043744303011894837332) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 8560226081394077073430) (lf 1695823) (lf 1695823)) (lf 925803)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8191075019440519381000) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8781695102167609573408) (lf 117112082825364) (lf 117112082825364)) (lf 974951)) (node (node (lf 119307280507017) (lf 117659287601196) (lf 119307280507017) (lf 119307280507017)) (node (lf 450601) (lf 7010456379322219577356) (lf 450601) (lf 450601)) (node (lf 999919527894007962) (lf 8560181059691454447664) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863)) (node (node (lf 8191210140627843104918) (lf 7822338321638029361206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106405347334) (lf 7305703368091958116372) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 8191327260602071187536) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 11275468937) (lf 92369177608216) (lf 11275468937) (lf 11275468937)) (node (lf 128104447402121) (lf 119861129461846) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 7969786158045244817434) (lf 14966972619) (lf 14966972619)) (lf 7449960495)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 8560081958509419560968) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 8560081975002093977638) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 100067638165556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 7231916387398939181068) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708973726) (lf 8781532989073698357310) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359035)) (node (node (lf 1008894837821505680) (lf 918836583665827898) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 7010456384819777716246) (lf 57730333745223) (lf 57730333745223)) (lf 131407143526599) (lf 3309929))) (node (node (node (lf 112160656195725) (lf 1026904284635660312) (lf 112160656195725) (lf 112160656195725)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595533) (lf 7305703374689027883040) (lf 132505178595533) (lf 132505178595533)) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 1053934678895558696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 8560181037701221892104) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 8560262118987189125158) (lf 48934106603545) (lf 48934106603545)) (lf 3293453)) (node (node (lf 1279038238836817932) (lf 8265096207105371308084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 8191291194421656813580) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321425) (lf 8781695118660283990078) (lf 15101321425) (lf 15101321425)) (lf 3293511)) (node (node (lf 98967590600869) (lf 981896874993221704) (lf 98967590600869) (lf 98967590600869)) (node (lf 58829979623499) (lf 7010555464011580047382) (lf 58829979623499) (lf 58829979623499)) (lf 57731273498665) (lf 3473779))) (node (node (node (lf 1695919) (lf 8855464059666025971736) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 7674512142180183867400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 8560172043696106668064) (lf 14698586323) (lf 14698586323)) (lf 16174948529)) (node (node (lf 48930482233367) (lf 100067101294636) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309015) (lf 7010429357724455305228) (lf 4228309015) (lf 4228309015)) (node (lf 119311374647448) (lf 8781541985277836836906) (lf 119311374647448) (lf 119311374647448)) (lf 3375389)) (node (node (lf 2080595991) (lf 8855446060660679245876) (lf 2080595991) (lf 2080595991)) (node (lf 1859787) (lf 7305604288900155785236) (lf 1859787) (lf 1859787)) (node (lf 1925347) (lf 8191264204709729747014) (lf 1925347) (lf 1925347)) (lf 3424597)) (node (node (lf 127005875364007) (lf 16107044936) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 7305793441184017317910) (lf 44535388921925) (lf 44535388921925)) (lf 132506789388457) (lf 954848888546885643))))) (node (node (node (node (node (lf 286725) (lf 1008905279020367883) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 8634058123372137234508) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436448837) (lf 8781532967083465801750) (lf 5436448837) (lf 5436448837)) (lf 131957033566376)) (node (node (lf 3288473613) (lf 131951596797976) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7305586267904576503816) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8560181050895361425440) (lf 46734814781461) (lf 46734814781461)) (lf 811091)) (node (node (lf 1677893641) (lf 11543314476) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 7969660049559096819724) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 7674701315354766327856) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 7231844334202947633172) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 8560226107782356140102) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 119860995244116) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 8560289131788860375062) (lf 5302214727) (lf 5302214727)) (lf 925773)) (node (node (lf 14027071633) (lf 8634031075386093895708) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8560027915313891016712) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 7010555471708161441828) (lf 52232641470535) (lf 52232641470535)) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 8634103141776224976940) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1405152774043533336) (lf 7231844329804901122060) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510338079) (lf 8781587024572645507120) (lf 6510338079) (lf 6510338079)) (lf 3309867)) (node (node (lf 6509830169) (lf 8412670160794827784246) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 7969876226739257507860) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798918) (lf 8781650096957661364312) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))) (node (node (node (lf 614411) (lf 98966247473176) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 128657222615126) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8781650092566125297862) (lf 7969876230037792391194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090799)) (node (node (lf 116558702772373) (lf 7527091329569755938856) (lf 116558702772373) (lf 116558702772373)) (node (lf 132503030833297) (lf 8191210127429340741640) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 8191210143922015158310) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 102265185861787) (lf 918833285130944564) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 8781442889593360089100) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 8781541996272953114686) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 7231844335302459260950) (lf 44535120437257) (lf 44535120437257)) (lf 131407143297191) (lf 3506539))) (node (node (node (lf 647185) (lf 8855355973274968883224) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 131956697071716) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1080987069898670284) (lf 7231979448788838760480) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7584161841)) (node (node (lf 100066162573463) (lf 8486466136592473571368) (lf 100066162573463) (lf 100066162573463)) (node (lf 3557187621) (lf 8191327221019652587528) (lf 3557187621) (lf 3557187621)) (node (lf 53332287332377) (lf 7305703380186586021930) (lf 53332287332377) (lf 53332287332377)) (lf 3293455)) (node (node (lf 88521223348365) (lf 8043744285419708792884) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 8781623033578455236620) (lf 4228259873) (lf 4228259873)) (node (lf 15101272225) (lf 8781541999571487998020) (lf 15101272225) (lf 15101272225)) (lf 3162443)) (node (node (lf 56628003282983) (lf 981902372551442504) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214411) (lf 7969786155846221561878) (lf 13893214411) (lf 13893214411)) (lf 62129454227497) (lf 3187075)))) (node (node (node (node (lf 9518673074317735018500) (lf 1053944574500093963) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 22542605918217) (lf 8634103159368411021388) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 8191246163922941165590) (lf 114912724082829) (lf 114912724082829)) (lf 131407411962027)) (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 5903651732698609958920) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 8191291205416773091360) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023635)) (node (node (lf 5972959257) (lf 8412634126500250615852) (lf 5972959257) (lf 5972959257)) (node (lf 135801968320663) (lf 5903633720499123699724) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 8781505959779352690736) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 8560009907512451268628) (lf 15369609413) (lf 15369609413)) (node (lf 127558718603460) (lf 8781623065464292442182) (lf 127558718603460) (lf 127558718603460)) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 6641530511643681980440) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 125358553464916) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 7305631313796454940698) (lf 7449731143) (lf 7449731143)) (lf 630829)) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 7674593206973476683784) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 7674701308757696561188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7449862207)) (node (node (lf 972865490711134344) (lf 8855491092258906521644) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414164371814629418) (lf 8191075021639542636556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 8560289146082511536176) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 7674755343157132083220) (lf 44535120453701) (lf 44535120453701)) (lf 128108608643239) (lf 3506533))) (node (node (node (lf 81000833945388945089052676) (lf 8043600154838469885976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881915941000) (lf 125358956118106) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 8191327230915257237530) (lf 62128917192781) (lf 62128917192781)) (lf 131407411994799)) (node (node (lf 1237015) (lf 8264961092519480180776) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 7674728314962298044424) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571222) (lf 7674728331454972461094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681)) (node (node (lf 1286173) (lf 12080185396) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 7969849200743446724620) (lf 516143) (lf 516143)) (node (lf 1585320401457315920) (lf 8560226103384309628990) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 119859250413626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333810761) (lf 8560009908611962896406) (lf 57730333810761) (lf 57730333810761)) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 647215) (lf 8265105198911463276568) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 5460866824533992112136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 8191210140623480274976) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507192074417)) (node (node (lf 117659959279767) (lf 125355600674856) (lf 117659959279767) (lf 117659959279767)) (node (lf 99517816152213) (lf 5534689831825006821388) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 7453340383171314171946) (lf 123709622509781) (lf 123709622509781)) (lf 3277079)) (node (node (lf 86321998758028) (lf 8412697181293080428596) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663173) (lf 7305586274501646270484) (lf 1663173) (lf 1663173)) (node (lf 6913040483) (lf 8560226106682844512324) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 14630469704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 7305766419586253045782) (lf 15772262603) (lf 15772262603)) (lf 108807456308923179341512744) (lf 3383707)))) (node (node (node (node (lf 1409392645) (lf 131948912115719) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 8855491109851092566092) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968260748) (lf 8781559988681230073878) (lf 114362968260748) (lf 114362968260748)) (lf 130857655943338)) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 7305631303900850290696) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 8560262115688654241824) (lf 118761551708356) (lf 118761551708356)) (lf 1728691)) (node (node (lf 119307280507029) (lf 8634031084182186917932) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107986125593821334) (lf 7453160222693544607756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489244826) (lf 7674737344151785357360) (lf 122060489244826) (lf 122060489244826)) (lf 3211559)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8781415872393642328084) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 8191291228506517274698) (lf 127558718357668) (lf 127558718357668)) (lf 3490139))) (node (node (node (lf 92919001391241) (lf 6641584554839210524696) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966989007) (lf 6494019610548032061466) (lf 14966989007) (lf 14966989007)) (lf 7584211047)) (node (node (lf 46731190542357) (lf 8634112140179386712092) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703085) (lf 7010555456314998652936) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 8191327236412815376420) (lf 135804653084887) (lf 135804653084887)) (lf 210014103650366)) (node (node (lf 50031738724379) (lf 8264961099116549947444) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 6494019602851450667020) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 7674728344649111994430) (lf 122610245099679) (lf 122610245099679)) (lf 3424565)) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852103) (lf 8560262109091584475156) (lf 48933703852103) (lf 48933703852103)) (lf 135805324288199) (lf 3457383))) (node (node (node (lf 112711552868493) (lf 918817891968155672) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 8634103170363527299168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 8781415878990712094752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1080995317913600174)) (node (node (lf 84023517438318590189256710) (lf 918826688061177896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 7674737322161552801800) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8560199068592405823526) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 18143888187405) (lf 8486421107193269551156) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 8781541968785162420236) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179345) (lf 8781623061066245931070) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 125905692598437) (lf 128655343566906) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 6494019608349008805910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841) (lf 3359091))) (node (node (node (lf 1695889) (lf 8855446045267516456984) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 5682263782215928414216) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 7674728328156437577760) (lf 5704933395) (lf 5704933395)) (lf 16175145169)) (node (node (lf 1677910037) (lf 8412526040109193527340) (lf 1677910037) (lf 1677910037)) (node (lf 12148048020) (lf 6124985642184786214924) (lf 12148048020) (lf 12148048020)) (node (lf 123159866687700) (lf 8560172049193664806954) (lf 123159866687700) (lf 123159866687700)) (lf 3244315)) (node (node (lf 2214846487) (lf 8412724202890844700724) (lf 2214846487) (lf 2214846487)) (node (lf 1728711) (lf 6493947549655459119124) (lf 1728711) (lf 1728711)) (node (lf 1876195) (lf 8781623064364780814404) (lf 1876195) (lf 1876195)) (lf 3342673)) (node (node (lf 100617059377319) (lf 15301640264) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 8191210135125922136086) (lf 15772377291) (lf 15772377291)) (lf 132506789404901) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 1053958868151468043) (lf 4630814725) (lf 4630814725)) (node (lf 3288670245) (lf 117661971955796) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 8781587010278994346006) (lf 5436465227) (lf 5436465227)) (lf 876645)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 8560009900915381501960) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 6494001601647080685604) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 88520954912905) (lf 8634058105779951190060) (lf 88520954912905) (lf 88520954912905)) (node (lf 450585) (lf 7231817308207136849932) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 8781541988576371720240) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1318945) (lf 8412634131997808754742) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858438) (lf 7674638249566820237332) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273252903) (lf 8560262142076933308496) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 11275534473) (lf 8633850929201975492632) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 8634085150467459645526) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714443) (lf 7231979445490303877146) (lf 16040714443) (lf 16040714443)) (lf 7449927727)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 7231979435594699227144) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 7231979452087373643814) (lf 122609976631495) (lf 122609976631495)) (lf 3187075)) (node (node (lf 102815008792731) (lf 8264979113515059462196) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 7305703363693911605260) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708908190) (lf 7674737351848366751806) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391803)) (node (node (lf 1008894837821472912) (lf 1080966172667084858) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933166964745) (lf 7674539171474529533974) (lf 48933166964745) (lf 48933166964745)) (lf 131407143526567) (lf 3342697))) (node (node (node (lf 112161729937549) (lf 10201137176) (lf 112161729937549) (lf 112161729937549)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 7674638256163890004000) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913489)) (node (node (lf 100615985504407) (lf 1080956277062434856) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 8560199052099731406856) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 8781623047872106397734) (lf 53332287348809) (lf 53332287348809)) (lf 3326221)) (node (node (lf 1279039888305586188) (lf 8412670159695316156468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015575691422) (lf 8560226075896518934540) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025113761) (lf 7674737355146901635140) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 125355869667493) (lf 1008918473160097864) (lf 125355869667493) (lf 125355869667493)) (node (lf 12175256455500821782538) (lf 7231916392896497319958) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 62129454243913) (lf 3506547))) (node (node (node (lf 113261375897744) (lf 125354526933016) (lf 113261375897744) (lf 113261375897744)) (node (lf 96768634470564) (lf 7969660047360073564168) (lf 96768634470564) (lf 96768634470564)) (node (lf 1745107) (lf 8781532972581023940640) (lf 1745107) (lf 1745107)) (lf 1085498367650955440)) (node (node (lf 1677910025) (lf 102266124582956) (lf 1677910025) (lf 1677910025)) (node (lf 3691307031) (lf 7231790286609372577804) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687640) (lf 8191327239711350259754) (lf 123159866687640) (lf 123159866687640)) (lf 3391773)) (node (node (lf 4228112411) (lf 123157382692916) (lf 4228112411) (lf 4228112411)) (node (lf 1017928978064261316) (lf 6051252713483388846100) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 1876069) (lf 8560199086184591867974) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 100067236446375) (lf 8634031101774372962380) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436448843) (lf 7453367393773962166294) (lf 5436448843) (lf 5436448843)) (lf 131957033582820) (lf 1053928081825431563))))) (node (node (node (node (node (lf 155659) (lf 1053941275965161483) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 119860458373196) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7453376400973216923670) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 5435957261) (lf 8264898035527627112476) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 7674521149379438624776) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8781541979780278698016) (lf 48933972254741) (lf 48933972254741)) (lf 679987)) (node (node (lf 5972893717) (lf 7822338316140471222316) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 8191020978444014092300) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 7969849220534656024624) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 7305631310497920057364) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 8781587036667273412678) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424599))) (node (node (node (lf 1122313) (lf 15704342539) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 8412724220483030745172) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 8781695096670051434518) (lf 6375989323) (lf 6375989323)) (lf 925741)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 6494001586253917896712) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7969786163542802956324) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 8855464070661142249516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 7305631306099873546252) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 8191327243009885143088) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 8634031089679745056822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 8560172037099036901396) (lf 15503909063) (lf 15503909063)) (node (lf 108203214755541699262988326) (lf 8781695132953935151192) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795))) (node (node (node (lf 1155085) (lf 6863008534118911098904) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 131955757547606) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1712209) (lf 8560172040397571784730) (lf 1712209) (lf 1712209)) (lf 132507192058063)) (node (node (lf 116560313385109) (lf 7822239234749645635624) (lf 116560313385109) (lf 116560313385109)) (node (lf 132503030800529) (lf 8560145008904202862600) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068439) (lf 8560145025396877279270) (lf 135804653068439) (lf 135804653068439)) (lf 3178761)) (node (node (lf 119857371906203) (lf 1008905279020531764) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 7231979437793722482700) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 7969903271426765963326) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 7305631311597431685142) (lf 57730333745221) (lf 57730333745221)) (lf 135805189808295) (lf 3539307))) (node (node (node (lf 253963) (lf 112160387203096) (lf 253963) (lf 253963)) (node (lf 128655344107691) (lf 128658296356966) (lf 128655344107691) (lf 128655344107691)) (node (lf 1008921229322190992) (lf 7305766425083811184672) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 62129454063665)) (node (node (lf 117658348617879) (lf 117659019165736) (lf 117658348617879) (lf 117658348617879)) (node (lf 3557187605) (lf 8560262102494514708488) (lf 3557187605) (lf 3557187605)) (node (lf 48933972287513) (lf 7674638261661448142890) (lf 48933972287513) (lf 48933972287513)) (lf 3522835)) (node (node (lf 720662262378037388) (lf 8265105214304626065460) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 401441) (lf 5903633724897170210836) (lf 401441) (lf 401441)) (node (lf 15101206689) (lf 8560199085085080240196) (lf 15101206689) (lf 15101206689)) (lf 3195211)) (node (node (lf 56628540153895) (lf 1008923970718318664) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 8560081966206000955414) (lf 120410416455883) (lf 120410416455883)) (lf 57731139051561) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 1080966172666970123) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 8855464088253328293964) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 8781541974282720559126) (lf 114912724033677) (lf 114912724033677)) (lf 131407411765419)) (node (node (lf 3288604689) (lf 8264952078723155656732) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 6493974564656153624584) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 8560226086891635212320) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023603)) (node (node (lf 5972893705) (lf 8633995055385167888428) (lf 5972893705) (lf 5972893705)) (node (lf 855784546461073558) (lf 6493929530858903093260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 7305793455477668479024) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 10671579287) (lf 8264979114614571089974) (lf 10671579287) (lf 10671579287)) (node (lf 15369674949) (lf 8781370836397368541204) (lf 15369674949) (lf 15369674949)) (node (lf 127558718603428) (lf 8560289158177139441734) (lf 127558718603428) (lf 127558718603428)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 8412417942723020161048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 8634112170965712289876) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 7674566195271317061658) (lf 7449862223) (lf 7449862223)) (lf 1957999)) (node (node (lf 82814444134824463330082835) (lf 8634085118581622439964) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 7969741112153366380552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 8560145024297365651492) (lf 122610110882003) (lf 122610110882003)) (lf 210014640652382)) (node (node (lf 972865490711117960) (lf 128654404042796) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414164371814629402) (lf 8560009903114404757516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 8781695110963702595632) (lf 123710025195679) (lf 123710025195679)) (lf 3326257)) (node (node (lf 88521223381137) (lf 119858981978166) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166964805) (lf 8191291198819703324692) (lf 48933166964805) (lf 48933166964805)) (lf 135805726957799) (lf 3359079))) (node (node (node (lf 81000834017446539126980612) (lf 8855256894083166552088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 8191093047033168429088) (lf 62128917192777) (lf 62128917192777)) (lf 1080995317913796814)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 7969876220142187741192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 7969876236634862157862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 18143888236565) (lf 8043699249423435006004) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341815) (lf 8560145011103226118156) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 8781587032269226901566) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 123157785346106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 8781370837496880168982) (lf 48933703852041) (lf 48933703852041)) (lf 9076843046387410583718) (lf 3309935))) (node (node (node (lf 81605370723245044590002182) (lf 117657945423896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 5682227753418909384712) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8560145022098342395936) (lf 1728595) (lf 1728595)) (lf 16175194321)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (node (lf 12148162724) (lf 5682263784414951669772) (lf 12148162724) (lf 12148162724)) (node (lf 119311441764505) (lf 7674701312056231444522) (lf 119311441764505) (lf 119311441764505)) (lf 3293463)) (node (node (lf 87971467526284) (lf 8634058110177997701172) (lf 87971467526284) (lf 87971467526284)) (node (lf 1728709) (lf 7674521155976508391444) (lf 1728709) (lf 1728709)) (node (lf 7181492323) (lf 8781587035567761784900) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 88859811120682653817520134) (lf 1053965465221333064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 7453340372176197894166) (lf 129207314784459) (lf 129207314784459)) (lf 13282128667113555558440) (lf 3408255)))) (node (node (node (node (lf 2483134469) (lf 13690830855) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 128656551526476) (lf 2751782921) (lf 2751782921)) (node (lf 112713499443340) (lf 7969930271034297679894) (lf 112713499443340) (lf 112713499443340)) (lf 129207784521898)) (node (node (lf 10805715085) (lf 6863008536317934354460) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 7674566185375712411656) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 8781623044573571514400) (lf 118761551708308) (lf 118761551708308)) (lf 135255098540210)) (node (node (lf 88520954929289) (lf 116559775957036) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 7674521151578461880332) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489179290) (lf 7969885249331675054128) (lf 122060489179290) (lf 122060489179290)) (lf 3227943)) (node (node (lf 14966579351) (lf 918834384642572342) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 7010555462912068419604) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 8191327257303536304202) (lf 1892455) (lf 1892455)) (lf 3539291))) (node (node (node (lf 92369178460297) (lf 756688305114120216) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318121824393) (lf 131955623329876) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040730831) (lf 7305676349792728727578) (lf 16040730831) (lf 16040730831)) (lf 7449960551)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703081) (lf 7969786148149640167432) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 7453250308979743342630) (lf 122610110881943) (lf 122610110881943)) (lf 1974497)) (node (node (lf 50031738740763) (lf 8412535051706494795828) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 8781415867995595816972) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 7969876249829001691198) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277113)) (node (node (lf 725166411895472272) (lf 128655075131446) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 57729796874311) (lf 8781623037976501747732) (lf 57729796874311) (lf 57729796874311)) (lf 135805324288167) (lf 3178857))) (node (node (node (lf 112711552966797) (lf 963853888912949272) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 125359358771296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 7010555469509138186272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1080995317645164718)) (node (node (lf 84023517546404981246148614) (lf 954855485617012776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 7969885227341442498568) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8781559997477323096102) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 1279039888305635348) (lf 8855355988668131672116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015844192430) (lf 7969903243938975268876) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101321433) (lf 8560289153779092930622) (lf 15101321433) (lf 15101321433)) (lf 3227975)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527523827993837576) (lf 7453250300183650320406) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 62129454243941) (lf 3391859))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 5903624711100845686792) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 7969876233336327274528) (lf 6107619411) (lf 6107619411)) (lf 16175145137)) (node (node (lf 18143619768329) (lf 98967589650476) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638552) (lf 7674737340853250474026) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277083)) (node (node (lf 4228128799) (lf 8486511179185817124916) (lf 4228128799) (lf 4228128799)) (node (lf 1859783) (lf 7010456383720266088468) (lf 1859783) (lf 1859783)) (node (lf 15772475619) (lf 8781695121958818873412) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 127005338443943) (lf 15435874376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398221003) (lf 8560145016600784257046) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 128108608659625) (lf 3539327)))) (node (node (node (node (lf 73735) (lf 1080980466318344203) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 8412697198885266473044) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 8191327228716233981974) (lf 5436465223) (lf 5436465223)) (lf 876621)) (node (node (lf 11879456905) (lf 10469572636) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 6125057697579801018376) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 7010510435711887654948) (lf 52232775721031) (lf 52232775721031)) (lf 974903)) (node (node (lf 119307817394325) (lf 119858310889516) (lf 119307817394325) (lf 119307817394325)) (node (lf 434217) (lf 7305604284502109274124) (lf 434217) (lf 434217)) (node (lf 53332690034775) (lf 7969903263730184568880) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 2214830105) (lf 112162400469046) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848774) (lf 8560081965106489327636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 56631493189671) (lf 8781623070961850581072) (lf 56631493189671) (lf 56631493189671)) (lf 3375457))) (node (node (node (lf 106507) (lf 8855211858086892765208) (lf 106507) (lf 106507)) (node (lf 128104984289445) (lf 123159664394326) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972615) (lf 8191210137324945391642) (lf 14966972615) (lf 14966972615)) (lf 110620845065368920025317422)) (node (node (lf 117110136316053) (lf 8264952085320225423400) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 7305766411889671651336) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631447) (lf 7305766428382346068006) (lf 122609976631447) (lf 122609976631447)) (lf 3252619)) (node (node (lf 120407194837147) (lf 8412553066105004310580) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454618) (lf 7674638245168773726220) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926440472734) (lf 7969885257028256448574) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955)) (node (node (lf 1008894837687255184) (lf 12482838586) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 57729259986953) (lf 8191048005539336503318) (lf 57729259986953) (lf 57729259986953)) (lf 127008828350631) (lf 3391851))) (node (node (node (lf 112161730035853) (lf 7822338305145354944536) (lf 112161730035853) (lf 112161730035853)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085556881) (lf 7969786161343779700768) (lf 123709085556881) (lf 123709085556881)) (lf 62129856913457)) (node (node (lf 118208171548823) (lf 11274879016) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 7969930263337716285448) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 8560289140584953397286) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 88521223397525) (lf 8634031088580233429044) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 8781587004781436207116) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321377) (lf 7969885260326791331908) (lf 15101321377) (lf 15101321377)) (lf 3408201)) (node (node (lf 125356406538405) (lf 1080976068271767624) (lf 125356406538405) (lf 125356406538405)) (node (lf 12175328513094859710474) (lf 7305703369191469744150) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 62129454243881) (lf 3539315))) (node (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 5903633718300100444168) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698602707) (lf 7674737335355692335136) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 48929945346057) (lf 1026915279751938092) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 7305577262904345001996) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671256) (lf 8781623050071129653290) (lf 123159866671256) (lf 123159866671256)) (lf 3440925)) (node (node (lf 6375596059) (lf 8486529193584326639668) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 6125039689778361270292) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 8781560015069509140550) (lf 6778806341) (lf 6778806341)) (lf 3490133)) (node (node (lf 126455515512999) (lf 116561923440716) (lf 126455515512999) (lf 126455515512999)) (node (lf 44535388921869) (lf 7674728322658879438870) (lf 44535388921869) (lf 44535388921869)) (lf 1080992019110461608) (lf 1080949679992307723))))))
set_option maxRecDepth 524288 in
private def p33685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c38147a58f4e1e923cac7a70f291e263d387888eff1e9c3bf47c38fa61f0a3dac7d30f691d8e3e987628f571f4c3d546c18fda1b023d7c7ed0f5d1d163a287d08f7b1d143de479d8e8a1e723bac7450ee91e6e3cd87ce8f771e6c3dd47398f361ce2388c79b0e211e663e687988f171f343c547378f9a1cda385c7cd0e151d3e3f3874e8e1f1f9c38746898fbe1a223eac7dd0d111b9e3ed86888d831f5434440af8dce02ba006c6c100191aee35d800c9c5f008c7174e3f815a008471f4dbf814236fa6e4c0a51b913c060508dc29dff025401c4efd855a39ca77dc1890222039277cc5730c2d3bde0c4811701c93bd608b86e29d2f05f401182ff1d2d3bce0c685409d5b084c7564ef18a7a14fc777c47f0a313bb605284689d5b022c7564eeb85fa1c6a5e8c2f905f62f4248cc52312311bce3f286f281e302ac07880d29dd3062403e4ee7854e1962772c2090e4d1b8e04e803880df1b8c0374ee389e200e2770c0a71dbf10cc03e4ed9814e397e21a807c9403129c50048979cbe013a375c34b112d1b86121803a8dbf007c037801f0dbe1b843f287e10d8e1bac0158ed901a53b7633084549db715642674ed9840e0bdc0fe4ed78ea61b1a721ce4300dd38be1478e2e9dab029c7684ed38eaa1d9e3f387669da30a6c03e4ecf842e3b3600f806f0dbe1f94363802f000a38c2765c2c500f939160378e4501a91d5e03786e10fc21d5c1cc4ec9853a01f2735c17d008239aa763c54308ad3b1617f871a9cd702b417f8e6a9d8701d41684eb3811610947594ec1883a3afe00f83b907353aee75d806e9d7b1db422a4ebb8dc21b2c0174eb9803e03dc06a4eb78c120f8a6e0c5491b813ad636587709d670efc758c01f1cb53abe36f806e9c6338c40f64ead81fa1c6a3ebc7e90fae1a22755c67905a13aa600f820d002200aa753c0f70112084c144871a9c9b007c00983cb005938ee2a484568e37007c726879b0e3607ac00580051c75393600f86cf0dde3932721ce4303e13a9633c82cc9d4709ac16446f59c8e1bd2392c79b0e493a860cb8e9f896e039a3a8c7e10ea11d763a2875c9cbf397c0374e9d84ee076a6e0c06f08ae370436f4e9b803e0204025802d1d331b2c36b4e97815a034a129c32b04a53a5623b851f0a0d3a4e14f835a9d23010c1294e8f8fde1cf63f4873c9d1b0aa41ad46db8e4a1e6c36d4e8b813209e41644e89813209e402c4e8780e200da742c29d03f93a0e3f7878f8fd21e3a740ce470e451b96372806e8ef31e243d387f48e771fa43bc46c58d8a1cea73fc195062939f634e85230d6539ee0c8835e9cf30b641a7832e9cef045c01e4e75923e149c48d4e73886e01f2738c4430a7939be04a80589cdb01c402c471f8fca1c7a38bc7e10e2d1c2638486cb8fc21b2a735c02100de391406d4e698fda1cea733c0a50ac606f2394c36d08311c86390872905711b563f386d48e4f1c9c15c4e558086008c0e28e5504aa399638a8e638fce1c82721ce430e2d39860118e549cbf1b7c3f286d28d871c6c361875b07353976370806e9cb701bc1cd86e11cb31f843ab4e578e361e6c3ad4e55838a07b2729c0ef0071394625383a09c9f03f471646bf815a390235ec021011608a407e806f0dbe1b8435e86bf0d8e1bac726c02b0006034a394c7e70e51392e218807c9c9339140374e419c8201ba723c7e10dd539163758e438fc21b82720c6e31baa034a396c6c30e591ba63f286e89c6f0084008808901ee38b6015806f1c5a1b1a37bc7cd0ded1c4e71b87129c7f05ec0694e3d8fca1c4a3a9c7e50ea51bb637687cd0e3138ee069802b1c731ba471bc7e50d8d38d608b80389c671b0c38d47bf8fd21efa718c71b00de1b0c3724e2f838a07aa393c06f0e4e38b63f286de9c570aa40fe4e29855207fa1acc1d705dd0d5e1ac807706ad389e07083149c4b04d40ab47338fd21cca711c0bb1c39388605281ba9c3f1a841cb84a89c3b0b6c1784e1b80f614fa3a3ce110a9d1b1636287469c331a7c3594e178182125a70ac2dd05e1384e2a68e118ef21fa43d04e0f835e02f40b44e0d88f213bc705c0bd092d382616e8e07817e0bc2702c4dd072e36323ecc7d90d11380e37f877b8fc61dea3c6c78d0fda1bea700c7950f4e1d026ffc7771bfb1fb43c64dfb81460b226fcc4a91bef1ddc3c1c7ed0f0537d613183408e6b1f8c39a4df3854e098a6f8c2a504c137be15182629bdb0e44208446d87de1042232c46500ea11b26f5c4d91bd311c42444de7867e0d0c6f2c2a504c5378e04f823d006d37866f08c81076e322a6f0c3cd077631fa6efcddf15be0edc56b4ddf9bb62b8c1dd8ad49bbb0ae438987e50e4d376e1e683b515b5376604e811d0071375e3ac8dd58f9a1bb26e9c2dd05dd06fe05281be9ba3110c03e4dcf86de0dc406482ed0d2d373629085509b9702740dfc123007106e60df8071037137262ae843508d5371e03b81ba9b8b027c11e803a9b87090401d4dc18fca1db2268c2a10cad132e268868d099514ee0c681b68a6f14ec03c85369b7f10cc2354dbd814200ea6ddc0a100711ea63f487a89b731a5434681f9062936de34a868d031e06441894db58b8a36c23f5c7ed0fd536ce16c8347065935666ac8d410b4233126d8c2a3040936be28f8dad88ee14126d4c4dd089236a26d5c44b089e282a6d4c39707a9) (ReplayFast.packedGroup 6 0x101c5a45043a08615142a58c78a08735c42a48c76a083064419c8144a07f1a6c358503d8146062c03e503b8146063403e503988820eaa81bc679086611a281ac29b04e60982819d01d08fa0312817d02f1576085c65d5031813a00da817c22b042208a455844c38902130c1bb86969c2f13b423c8e16a05b0ffc1fd8afc9ee73dcc1cc40ff960a03fc576502b9d06141a814c0a5012e2c0a7c4c41f07723e241cf46db84de012c36d8e90a04f1714102502582f602b409c4e999d32012a811c2a500f9408619b8356a03f02ac0568aee9c8b0084722501d8af2406e3538696a03301d40398654a02f0a1c0e1826d04a9405621685990735404e03a803aa023063c076500f8966403621f83aa9c9305d472480d8a0170ce46f842d381320172165c2d300e60b2a804c2510c6633ca803c2df0679401602b816ea0071fac3574bd385f62f4a800c47109ae122a7fcc4711ff13ffe2918e7d1ffb153c7fdc7a50fe93fe626b8e7d09163fde3bd87f09feb0d2c70c4ff381760bc27f8c47f0a291bf637e87a09fdf0a941ae4fed88f612527f5c05705053fa604d805c9fcf1a4c2c94fe58a42153a7f1c47b092d3f860a082dd06853f7e23d849a9fbb03847edc6a909a53f6616d8fc69faf1aa41894fd588f212627e9c6911fa30dbc2c64fcf88f2125a7e6c1411f970fbc28c4fc98722164a7e3c6a901c20c4a7e2c1d91ba53f0e12e83429f8315cc3084fbf86920cc27dec3ef0a253eee1bd86969f731cec2918fb78f4215327dac6a901c213bc2664fb3828214527d8c47d0929142629085089f5f11cc3c8877b09153eb6152835a9f57074c7a34fa9888e15327d3c47b0a253b2e15e8eca9f4b39a41984fa3836606ac03e415b8172056a7d0ce690df53e7e12e86129f3b15cc2c74f9b84ba0cf27ccc2dd06793e5e16b83329f2b030417a4cc1808200fc5f7c1a102b12f465f78bd105fa3302231c43508c601f27c9c4730a1539ee15283391cf53e46011875b1cb238cc72e800903d930fe02284290f4d1b9e3da86e68e531ca41fb4bbf977e05ec7c84bbf977e2eec0c18c3e977f06040be8185177d3cd60528f349f2305fc0be8bf49f1f1b543aa4f8d877e3e2e1cd8f899dae00ba7c3c28d05322ce27c2c43f030e12f47b7850d036614e27c1c18d014a397a7c0c021094e1f7c6eb80da9efb005401080831efa03c47bfc6e90da53df60aa804a9ef7004c045822d079600ba7bcc5770c213dde04284010032013a7bac01307660e6c7b9ced700592fbe5e88bee8a6714cc23f85129ee3063c0a24f6f8a1a051a752c23f1d493db617d80d29ed70b24167866d04911c1e0258707034d1b8604f86e09ed315d40f04f6783020bfc0694f6588fe14b42894f6381ca03b425b812e9ec3021c00c8407009d3d7e1e685f09ebb1b1c0174723851e071419582ff0e453d6e25080da9af735ec210842b1af135ee6ca841f1af516ee2dd85c10d2d3d660c581b69eaf0ddc1ba86969eab1c4c0f64f5385fe3a5c37681ea9ea3085c7174f4f886e195a7a6c47909293d2e0c5835a8e471c8c12b4f4983823aa438981ea9caf395c0f74f4785b60bba755c0a71d553d160ca807c9e87003c1e28407005a3a640264f418da21dd422b4f3f832e039279ec2fd01a53cee2b9858c9e731adc1684f378146159c2334f358aba06ea799c35d05be0d0a798c29f03323b626e8c1991ba13cbe321807c9e5b027c01c4efd832a3bf2795c1a7009a1c1e36a87069e53110c7854f2785ee07c2792c2890b36197c31f4dd1855a374278ec43f1e39395e72b839e9e470bf471f8f218dda07c275aceb508a53c7e21a853e9e3b13141d547098e12069a78dc2fd1c7d3c6616b832c8bff196c2ff4f17880e013278ac54b034d00366ea800c9e2710cc2334f118eba0e62787c3cf00653776144859b0cbe37740f64f0d894e036a75ec7a71d793c2e156865686ab0bdc1aa4e378d9600ba391ce370e453c260ca80e49e0f0ab4782c44100f91c86143872104a93c0e156835a9d7f0bf475cce2f0dda38fa75bc7890fa93ace04a803a9d5f02b40b986d70da6391c37980d302720bdc753c32706a93a6e04d840f00b939ae17b835c9cab0dc41b786969ca300ac71c8e3e9c870ab41ae4e3b814a119a71bc7171c5d38c607b8e3e862f039c3548310861f0c3c34783169bbf1b0c0f84897807e225a6edc0231c611fb60118e428fd3011475946c3804a1b0a3f3c1751c6d094e02182528fcb108471d47e3808a3ada3f0c2951cd51f7e2138e508fbb00fc74d47db8baa377a078c17501e11f660ba8eb88fa705d475347d1883e3afa3e7c28f1ca91f361e78dda805f007c017402b803e00aa018c01f006100b600f802c8067007c0194139808204e20f5c02303d5013e01f804e84ab010c12a413b808204ea1cec02507390e6e012839a809700fc02543df808a0f7a1ccc02507310e8601283a0873f00941cf41ef804607ba0f9c02303e507b601181ec83e3008c0f840db8042036a06ac02101a9035e01080d681b3008406c40d38042034a1eec04507b90f8602283e0809b00fc02642578086095a1f1c04507c51f263f187d88f671f8c3d947878fc61e1a3b0c7e30ec11bf63f486fc8f731f843dc47a78fca3aba35dc7e50d751d963f287c88e971f943b240af8e9602ba3a4c74b0e911d0e3a587428e07)) (q (ReplayFast.packedGroup 6 0x18dc7024ee5869e39e45bece8f0d6125764ae861d12bd2d9e05c81a117122e2c5b38b8116fe2df45c1842100420a2c0498ee4a29f29ac3118a62975f0a9c32a448789aa2ebc2a2854b2086121c5c54baf975e35ac2a38c74a29b3efc4a050d9930a18744c550d789ae25a27b1c4e312992ebe2438baf0a8e2e224c4c4e51089260e4c489810c36260a4c4c6230c3a2622025c28b00951c1e04187069e57065c7b14eeb81063caa59cc2171dd52cce59c8b32a08f008c8234f89811a3e2282dc4ef20b53e060c18f809ea70a547a94ddd842a3772756c2891d59435622390d4a1930efc864509fa1ae4362829c17f213d3d6e0c18f5aa08b0044822504d885a413278bc0871e2d40de0539036a07b0a7c81e4cb788e232da7b6c18d20a53a960538ea49e8706047b647e5810e3d0a129c29104a51f8e04887e48fbf10943f147dd804a1f7a007c00f0fb9452e11981daa20710748815031824640c2287c1930a1d43e604c90f8a1cb0054872411183120442813c2ab204d3dbe0cc8e429e6b063479a40f1804203c209cc193027137ce0c98f6e8c1b18346f95149854609828a3c36d093545162d090a2a287050428b51418282145434a8342a27f01040218f96a27b110c89dc2a700f944e60a09106a26f0b7c18851358d3a1aba101c29d040544ce3ab80011ee53e2e7c581eea2631a4c2e7512f81ee1742896c1f10e2600aa895ce39005944a634a8314a24f0b7419f512584623a12891c43d054e183c32950a39f16428a890c1c1041607aa88fc443223b066429e5097838a425a53ed0b1151203d453e4a73a1620404083c10714e5446e05380a30ad144462f19110a233178c2ee8a5ea22f3d5c35486a7201943561dc90e6a19b1a9c2b885c88bbf237c2ef89f68fb743343ed47cda19a2b8c3e68ae6a19b4354866511581723fe2889c9f5222317a447645d78bae178c4fb4e99801e3a62887c3bb0b3a07bc38c871d1baa1d7406c806b073d44360e0829503d5442e04a805aa21308fc139858b03b9441e23d8514a20b064c0a2510387f60f7274cc0811d3200aa880c109011200aa87fc01d0786160c1c4450f8876143c29e50fd8af60fb43084f3981463ce40de4651832a0d72327c64f00f6194287dc25d04f91bd611c829d03fd04ee37a813aa1f309d402c4b7194fa03f45b850f789b6137c51546f78b421bda87ac3ad15c143ce0b0805aa1e311cc24450ef8e761e842a950ed88de134a795c0151e5543ae17b8e7aa1d3060c06ac4a701a9439e87383c507963612873cd5d07a2358a872c15501060132795c1551e552a5e348849a952b2a4c54b83ad1529438e1d68a86a1930edc86450e185fe1f4a86fc635069640fa86ec68f09a53916045821305121e9c72286c7000600aa86dc3bb078e2b2a86cd0d91abe0f4c6b150d987920f2c6c550d787660efc1de8d72a1ab0ef41dc83bf1b39434e0e28dda9cc30a3c7304f49841a3d2282dc6a920b5434656d83af15a5417682e85a48e131c2475450cf991a0ee464150cda19a0f3c1e88d8aa19b36041e98d84a1971d6472c8dd51cba001c06a50c987622b3255dc6910d16133a558cabb1561174614a8ec48b9b174434585cca18f2bc4862c17515d9430e8618c2d02a62c9a861c155029e2c7a860c6e901a5412e1f78610951b0bfc14a8e4894ef015c20c4a7582f6412a538ca7114ee29b40a88a7494e343045388153151943060aa814f14dd42fe1748586a17b15b475b50bb9c22123a7c5c0051f151d3e009802d07121d3c36450b988e2387a85bc209041a2ada53fc10114fd42d607c8a72a16729fc07a8a76a163042408280fd16cd42be801879ea15b0d2c5fa4abb84122aea7f3c1d91fce0bba855c5710b9d3ade3508eb71c3d42a611b8036a14f1d641dc8398a14b0a246ed4eeb81fa3baa851c6c303d9428613482df067d38de1d783988df3070437bc29703d91b6e71b87708db31d443b4450d8b724152195c07500e6196209cc50d0295012e195826f009604e4001800b0db5012e37c86f70e4a1b6412980050095427e281813a8db70a1c36d509d82f602b406d509b8042060c3725099830202ac07a8f6c822304440735097851e07ca84ac3e70a65424e1918321118142460a5816a82b3141c3c68158a11f11e4846c6a90d2d422e07086a908fe144c844c37309a5421e0c59022a10b0fbc20b508386da1632840c6a9099141fe1f48414a0fb10642b08494a0f71484282507980ae09fa83bc15d1c06123283ac1d905013d567aa802e998b331458b83fb162133161ff840117fd2fd65fa82fd198941ce3f586b0a0e317e4102506f8faa1dfc244506d8c5e1ac2835c69305dd41962768fce967309c41368b3896672ccc1378ca49bef11cc2454ced869e419265bc6a301a2136c05a84ab1bee122a5ebc25107b633b45eb82ff196d41a6007802a8b5716ac34b50658a3a38627c6c4251f192c6e58d90651706054c5914b1b963630a2833c5210a0d2c6e5bb8155163541960a7815115f5418e15181fea0c338e4069505f853a08c40ff505d8cfe1a14254505b81c211e4267905986d6125282bc78f0f42153a82ac23503fd414e2ac853e8d77008c0e086baa0a310a4827c5a1074141362d0839ea09702b47224c3d98ca054461e5049808a109c3d35047852a061472e5045841a07040e64b4987f6) (ReplayFast.packedGroup 6 0x14248c7493f94a2093c45c83d913aa24de09a8f931c023e5a44cc2a704d10cce1f5845d06663144448c79306f60db444c479386f6420a199d157049e0f644ae89410c3a24fc4b68891026a3e4c3c987970f861d0c3058331066639e44bf834505aa24dc3538310928325044b78893171604d43cb874322992e2e4a0896f112604d47c9445d88ba2e2c51b90a18c3628d2702c4f109912e2e702845d07d61f245c54a9b81c2132a3e4c25917060dcc12783d90f92186c52888b908e602e454d848b0eee1fac6fe8f930a0a04c42938a451ab229cc53385710d4a17242fb91529ab30d141a590a1136d2a6e26a8a9b14ce15c44fc84e709b2220c52286a5099617242e980e10bee07f254dc4d5017211cc34d86350632454c4db81d5153604c485083450d621fbc39d878f091a14141bf85270b262914348868b09912a6e7c987970f2a1c0c3fa815706c629ca3e4c37307b229ac52987c514d20c7c18c88f31ab226e23e2c69b0c6e182c3e287c3068a45d23e2c4730ade1a6c30587c10f8a1f243ca82d515363e4a702c45d18a135662fb90cc996f063c0a34c51931a313e30d898a98631a1c2454b8b88ba2e025c1c43d0ca92e068b8914e953704c419f4a498342057251cc4e31f5e269a447c527111d28be34d86350d5d288e05382d092d70d4c1894967817206845c5488f872e3642444c31f1111210e49a884312ce223c4ad896b0a4e32da50fc295167111761f2845c93df0c7c47649a788e641ea3edc48909520eb42a647cd8fb61f324d2d07b1bfe12224c0ca2b12f3278c5188e05143925264a489f1149628fc52c84d90a4e18dc6d24949a2aa25e4290894892f335c46c48d271b36324c57283ad011e06943a74949915a445451d493992de224c4bc89490a4206848678a9a88bb24e422e48ab9156296a4afc319134924e61b6895e88bb0db41bd845d115f163444cc59304ee373222ec3eb115e0db41bc83731272071c13b8899114611740ce90d901920db412c8419088e1184843833f21420b544d3861d14ae187451691631301269e27a8a3513de45544c0c5530f421ccc17583190172226a451c98104b201f4843818921ba0cfa44cc27708ba03241b6837b04b20dcc4c0807d0832436444c861d14ae187406489a71146287c0d08521165a30c40a98b8a934f18741b683730cea22cc0d080b9171a2e1c5c283b113e9226652d889906a622d418c89a6916b22e40d080b9171622ae2908a509133096419f90a10d1e19d433785c9040a22644d38a23147228ba44ccb831156226445a8a398a420d2c6ac498188c2106249cc8af06f209641b98283008e015403e86b7127206748438189067e428434784d321b2260430e8a570c3a46545164981946a296c37fc6ff117124e61f5837306f20dec1b680c9115e0a0c206825900aa01f435b817107f224e41a2833506a63d144c08a390c3a295c516865b22ca2e046d885c30b6e19f251cca5b146a196c1fc8697117202e40d08b7f1ff22e2c6d885210d4a28e24c0ca2712de224c4bc89810a420684627858518f124e612c90a11272314430e8a5722a2228c50f8a491349314652d8c51134e288c52488a49273289c4b7889312f2292449c51958c3a22cc37fc0b902ba1bfc3bd900122ef0c644d64b8191662dfe05c81a117162e1c5c28b8116fe2e242108025075a0a248b5c0931d794596269917aa2a70c7c4785151970622ca628cb83117122be1b688af12bf09d433d8418915f0fac098836d06f622bc4af8c511dce459251eca3d024a454c53e8868947b04948a88a3d14fa21da8a8c12522a22e0c419516588ba0db430e8419088e28b452b916722c931464af813118a13b9e2c68dcd8cea1062628c45d06da10642238a3514b645848b5495f82620db41bd895f0832289c5b3c6750b19292629081a1069631b2513c61d130920b68a8882c906b04940d0848722a2314454c8c5f042620d24afc45d06da0f644af896f112625e47c9878f0f42289a22ec45d0e51289e0d08419088e3732457c3eb028e061c0c7817106720cec09880c906da0dec1bc83d904d6011c13b840d0b26056435b88af0f1b18745148a2711461e3450f4a299452056c4594a298df637f47c98a4c915f1a5c4578a23114a28a43c6cbef0f1a1422457c65b115e19f445c8a490b6e36c43548b8309ea27ba457cee7203a170c3528a49115e22641a591769493056c5b386fb149237f47c949758f1a056a0acc6b7232a257430e896d112205644ba519592be25bc449897902b311cc0d0852102b1464e30e89d0a32303b4096518f8d6e28a28c6c3970b49182e2b786370c15462e1a489d0a31302e4800518786fe111c20c5185819a12aa8c1c7770fd629ca8c0c4d913f145fe18c89b2a2fb0c644db517b94ae22cc88a8a40a2f328d452d91779172445452251758fe61ac28b9c5f705a145c630e9168974b22ec05c8a3694e718d481f4a558c3a295a51eca7310b2136443649ef915e29544f78a3d01720e1426c8ba49c930084724516f946a45b630e8a2ca2d7456c45c51698c3629928b3c4e313e945968ad88b2a2c7138c30e89f4a2c3138c4fc515f8cee163a701c0b922ba380c247515d8342055a8adc0b922b306842a986fd02ad455e1518268970702e40d08b8106c22e0a8aac4e309ae27a28a9ca7310d145462728a7c9c0b))) (q (q (ReplayFast.packedGroup 6 0x93c3a783d91142282c50980b90c161f043e3877b0e0640048ae8a0302623fc240fc5710bea163a40ec45d1037187c4ac48118ae217d484147478a461d1c800480788ba201c407c61d101b18a450b480788ba298c30f8a108ffb1a942e447fb85be40723fcc61f0c3a254a3a7c14106f2145222ec061228204ce099857d00c20fac1b983f902b21adc3fe83450e9e01c437f87f9032a0de41bd836d0192117420c85930b1a1ffc0ea8e2b0bea19a427a803b0ff645e44a486b70bea19a427a89808e9f01841f581330ffa1d3c35b878d00e60af41a881bb04fa0754064880710170c644d448079006201c404c31f11d5201e2908967100b0c6444d4803863226ba3a7c7fd026601843a7834305be0d7415e827d03aa2006460831b12751ffe33b8e890b291ff609986b700c205641f58373067a0d0434a869305be051c8cf80c9031e117403b836d0b2610642c681d51d1217d482a8eb309ea28f43fdc12512c6210c41a882c8f1b051c79941338d6e04cc8b7445d88ba06440ca90dd0685117619e83410d1e063c269413380c204cc1f5836d02b21064023837906e60f6486c878d08b91fe60c3818b06811e363c68345032206541a1868f09a618748bd478d868204c430e8a2888bb018422e86ff85be0d4c19e445d86f20dcc22e8345032206541a1868f09a645e222ec36d06f20dcc19e83410d1e063c0ac84d30832296c02386ff034222e2099c06107d60dcc32d83d907f21d3c1a0834305be0564721835d00e60af415481bb04fa09fc33e836d03be032402382410266257451a861d12bd04ce3c6845d116a18745148041116629340998b7e8f931a6c52f478d944e24e23a7c3eb028d117652a8a5a86670c7c445415b86860cf40c8814682b3103433d827e80c301841f58159114a46540308159114a11720acc3eb00c205648ca815908ba01820acc3eb00c20ccc867882315362072030c33300c205643a786b710121e340ad87c88f1b186c3ff415b808200fc0ad86fb0c3639a489f880e8e9f093c3a7878d1036202c3fd913f1f4233023c6c801008200fc0ad86fb1cd244fc408474f8082200c3a783491f4a1bea3a7c7f9198220120acc041007e201c3fe881d101a056c7d0913e80c3056403083eb06660f6435b874f0f1a1f2630d881e8f1b01841f586b707b20ccc3a787c910111d3e020803f1046201c3fe881d12ea3e4a0acc33302b245c441341598d6e018619983f907d60dcc0ac857d0f1a102c206837b0192164c2c68f011b9a42f47cb8061008200fc58e8b1f15de29bc1d9874f016e02cc3fd4f9788161034218837b0b1a37347cb846aa17b201c404c61b10111e360ac837b06da468a0accb8107d60ccc020803f07b205643c688269f2f01c40a349838d6e46b41f588a309aa0f644c1861d23263e5c4598a57026a46724c1c3eb1146262c8d691a71132455c1b989830b9a17e48a9498389aa27e452d89d514c629145288a670a460b5c23b90bc9147260c02b91ad06da11f424d80bd20fa13f44c1805706da11f483e86b900ae11f412c837306da29dc218846100fa04f4451816a930711f44c18391092a453c279919a911f18dc447514f930622bc35c4983a29e260c35b9170a353149c282498388fa260c35c514fa352453a8d6c47d234146a623e86b72351469e23e91a52341260e4c191a9234246948d351ab864221f28d3c61d144e096427e836d07ca126c08f81150242469c0cd835322fd46a61f5898304b20f648d084d51ab1469e03e8ecb00aa118405451a589de466e06191469ab322e45288a5b03423564290854f0f421e7c3c787eb20f61a04359498388fa0fac8cd91a113060e4424d8147018601c403c837b09e611ac8d1c59304ee10624c1c3eb233e466c8b88982a3430db424a4983a3361ae44c191a109e645328d0c495081615a28cdc3eb115e466a8cfc187028d466e35b813107b2466c30e836d092a135452b919d9166293428485210342415a457c39106f622ba8cdc6b702620f641b6849509aa296c45c81a114a214242909056a333178c4fc51978072092a8b1c07901c92e2e06f84ca86670fac19991631716465602b918f029605b40b580c703621ae28c7c07704d145d6152916d83220d6a7dbc78f1f6d459618f88f2a2c70ccc5c5845c926f04c40b5445da2c624dc12c86b908ba186c1908884a2c724dc12c86b9229a117602b81b108ba15848a8c36d14ed11760b5845d0ad14536190888297170fac19988a51716433e867916d0c3a0f648a686b714ad45362398521134e1e443c7877b0f42458c4e250cf914a3e5e30e8a4c97170fac1998a51146a2a6e1b986b7146711cc1ec8a5b0a4241ec3c887950f1e1dec3fa87a11fea26dc4bf89c58a9e122c0ce80b1200925fe26a84e509ae220c54d8a4488bb10c422f845c92df16342c981d50c0525b634f834b0d6125060d4807c926f436462888a5871a224602b8dcd06f616323a0c7f50d5d117609e807c86670fac22e824f07b20ccc44888a5126e1d0430d88ba8e83186c4eb81351f2e1d043ca8f93146d24fe35284c8926f186c52948a587d6117419988a51172224412783d913aa04d47cb87410f2a3e4c8508a32914b0fac52848919122229430e8a2d1122229430e8a4d11660f64127861d126e2742452c24f07b2294449f89c5114a04d47cb87410f2a) (ReplayFast.packedGroup 6 0x202a48ec91d0c5a28124e2cded082e19d42c686910d2627146f349838a4e44d24afcb7f0b1924b621b846a8e631cc421d850f0a7a01dc0cc8df48e630b8c398450b8262142a492c4772351243e23989a48e8f135c3a348af8d3618d429190029127224c3128627121d224e50a862d125920365358627125d1fe63fc86270c4624923fcca610c5624b2398c1590d710dee0af814682b31adc398815906f624e2305c0e509a50dee3fc860b0e620db41bd83f7086201d41b981590b26075401d8a5114b6285c4fc84490a421ffe6b58d8307662b823fcc73102b2201c449473182b2262c398815900c2182c3fc87ff1306253c8be47ffa17a1fe6398815914a91cc60ac898b0c1620340308391083227bc0ac83d9100e29dc3ff847d115e126c24a827d0162253c0e3837b018613bc355869705aa0bac3988dfd0ff1182e35b815900c244e41f5847b0a2a04c430548a386720c42305c36d08f6126c24a80b109aa182c52d48918cee0a0a305ca17117227e40aec44922b1056635b8159103605641b6837900c20574305849a8dfb0c84439460b817a187c190886682bb056445a860b02b20fdc21e843106da0de41b9806112be12548d2861f140e280c4f0888f142505663058e8912fa01847cb88a302b2224486c415982b225cc290889508fa0db40d084950936106426a80b1008e153c37e815c9f2f3e5c744ce89217a401a867c0bd09f942f603088a302b24542847c34b135d401e4038a269d1318747444fbb81320162744c60b00c23a24451847d129e45fc1b6849b129e02c424a815908320f644f787ff04fa071c1bd80c309de1aac34b82d510060bac39887eb1bfa3e94452850508ee290a7d2c5270a4228fa457c8af00c13a264038a0c94671a9427e49c582c6126a4bfc4490a9922461c8889092a70b7c8474811879a0f1c1dd8d5c8f871a4c19e470188f64682305c06108f61454098913914660fac35b897f12a620441ec8e890e021bec3e187eb0c3e284c31b860b12da40fc12789c5133d3e5e31088f69ec717ec2ca4f338ae217d42c64e89a2ba02c48a34d59864220ca5b3c31911f528e6352869694670fac45a413385be0d4419e406180c204cc51a48238d1e173a406c36d06f62d9a099c061101a208c0998c3093df15c42fa838d0b19203630e806114591fe652d8a451b5e2942202c4711475018635b8061080a201c52a440580c210141bd836d0b260754243d153131510160308a63101a1014030848711720dcc5198a5080c31adc03087f9100d23d631089228f7f15bc239878f0f7e1f5c7c988f50c1527161a29006934f0d8c2a747f980c21fe409989538c3e282a3fcc40506e60f6409983f7086210f41b6895f0ff2269c29087950fea229430f8a12914b18dc34d86ae8ff3293c50389ed0c6e0e042248d6e82672294099478d83f2254a030ca270f1a22d4099806120f20b0c30e89ee8f8b0c7c474478d880a0f643fc813312e625f423989a70a421e443c7877b0f423d8c4e24487890e201c3e28a55090f10140a6813307ee01ec03c84310f1a1f14064814706da01d41ec86b7037635642438a5a91eb093c47a47c5829a1f140998807029a1f140998a2692ab025c02c494f85be0d0c37f81468f8b10143e280b907b21adc30f89e1140e28e450548f582620b541a1478d828e1e323e2c14d080a1f14099880711e91f161ec8373029a0fdc03d8079086210f40a3861f0ff2253c4af89550f8a093c3c6c78d0681380e3dd875a9bcb148c3574a9b8ade18dc8c6440595361014660ca351863188448b47db8f4a1e243bf869d0fb52a6e2028c31153622e4310888c8fb711c429187da986305048a085150d2a379419f4b7f8d26379a54dc6b715352c7e3538314953730c42028a9b1246188452d4a9b8172101418c8a9b16fe13542719155163e26625bfc1a10c421d1c4db8b7f14892a6e0d080b9120a23ec2718a9b163e1d1c48d4c31880a23dc310898a96ff2a6c58fc47f06e6420254dc4ff211613d2537c077036d2956531862b125d28f661882ea94531aa407084cc944f1874506c6211251260616382bf00f923d630e862111e925fe30f88a092eb0de47dd49678c3e1884489495f8bea207c2e6867d219a44924aec0a705912226449861d1111254e35391369127224c3158629121d224e492862d14192226310861f1219202e497862d142d201e1bd836d0f83164c2c685fb03b511764058962880b101451a845d080a208a3a7c3191361101635b84050f82201c3408511901225f2202c45d0e9e1f0440386810a2210144448892880b0dcc4c58a17063226dc16f897f068604c4701840522b514463e0874f100e14443408333112914463e0880708ba1442340c2c303aa09f2288c3731036187c18c899f05be1a041a184d509ae14448408a028d0302e416f8343067a252428883450f021fdc88a848b14061a043548fdb0d621a5c0708637064215c443f49498e061d240d08343067a04c41a28bef06d2011c158827e9273203453148b58c3e187450848438136016a413c4c9104e134a41ac319133d1f0622e87c1146a208e30f89fe8f8311743a787c11316285c45c80b9104520b67ed9081104f038427f48238d6e296c0d0916113f20e0422490ef091d2076126910b05051f06403845d0f8220723e3c31f11c11f0630f88110d6e)) (q (ReplayFast.packedGroup 6 0x1c44ad48c386fa1a5440081e7862239fc1ad400f836609dc37f81d90c1e096c0a6857304d6195c0ff807500f210dc22184411f5a079c2c6836f071e00ec289814b12ee252c07789351fba13d400787cd0bbf177c4fd400f89ea42f43e68ae7001e2d8a0f3c07903b2162c1be8a770d1a1a5423e8483090225dc18881e7119a0c7c18c88cb118623144648933118d233618f8319119925961a78bf4929701e403a80c7037a059a499c51f1c25079e0f3894b12ca25145ad8d951a96100c1a5893292ef052c848816d0362031a0d9c5730c2e06cc84149478fd61ad20d9c5730c2e10f40d9827d0cda251a0d9c1b30b1625dc79986b892ef15cc30b843d12ee19a432b497b8a42255e51289ed12ae281a4bbc1b30c8a1ae24b8c1d9131925861a48a7292af11248eb494b92e225ec4a5896122c6255a0d9c5730c2e10f435b89470dfe07540d9897722e7459418f862511c125de0ec89590c4a26324adcfa300fa014484849518a62038c26941b380ae41e41f782a105a201c40d99090928f0a042c7827d00a20a848b984d0926b076440048bf918217a44a641e7917e25dc4a3895b126a25444bd81e70702112c66651d78702138c6b446ff8ae609743098617087a0de41b6858d0dfe164c0ec81d510031f0440051d5931a0adc46051d38ae609748e8c3ed0c2d473e1a1833d027a390a37fc25d05be1bfc80e833d06a23c2c03e866d00a209fa8e6ca070c4a294a26dd1cf239a139c26d89e88e5310541f28728a39f287443484e113c5473642e84d910dd472e1318f9895072ffc54183b917f547262678f3f0991471e35b87f8a38b40440b451c3828214628e0c1ab02be3fba8dfc3b9214546f634d8a42a377424c42251b980e601c41ae51b78bb229a28dac3db140546ce14f835ca3631fe48d3c6b70e610e1e1c391a6a31b18c48c651af8642258a255c69d09561aba8d6c69d0d3e26b2815c69d0a4e11dc81586aea35301d42a051a7870a27828d2c47308ee2872530c45f08b201f2449c89314c1468e1908876a3430e2c24d44ab8ef212aa803c6a51ca91a1e3438506942b285480346fd8dfa25ca8cecde702be0bc2398c73123374574506ca0d14c546563548e26a327120451cc579147145e67fc89e8a2c3120480e515d8c561874497474f8e9e25f241ac83512b1200e4018972a2b7024c330828d0e4d419e0989066a15f0e542e45073888e105280dc69d08ee149c81586b29ffb3ff435947f98ff2186c310861d124d3736857854e93571a7434f89aa9233148448c486b8a42148c4354c31813a05ba55cd15b2035282626684cf087e14f2351c6a30955257e03a853e8e63257c398814122f127f67fc891a921713a44f1490980f2119a483c1d71ba523d68398776912710ec1fb47bf83ae16423c8c4810d2d1cc63988a5b11ea1cc63988791146a1e443988c308f23224c4af879114a211cc8b086b905ba14844fc892f22e217d42fd86750cee299c478869b05661efc87887770fd637f4359890912411efe2fd852106fe37342088eb307b2379c4fe850f078a2ae23c8c95f11261ae43c88621123d1e462908621120a138c3c885f50cea24ac34d88a50fde1cec3df890721e124260988345224d241e1ec837f08211e4627182dd1bce04c449087910ef643c41bf8dae9127242c398890712be0b746f3813111264584528847314120b748ae848a912724244af82dd1bce224c09884730a4224843c887950ef61fd4452917d09c6458c244837f1e66284a8bec61f13c145ee0588e1ca2f30b746f35171871a36ba8b1c5211c253ee62718fb91bd5457605882f09c270e0422484e31c2643c28adc7910ef643c28accf570b9d3fbe1a18fef067d45560a082df1bcd454e14d833ca0cf02c40b44fb78ae216424fec521134b3edc83d491588e60f6c27183811349241e483862d0c3e2452483c9fd0c42241a4afc95f1015406e23985069bff05a40b6809700b912fe25f8696941337fc490491d8ae2406a484c91d0c3e1884484492188e6419a485c9210c3e18844854921941218b4490514f871a164a272d0ef09ca139c4f851479362138c4cc495f8d720e344af513f949611cc5155139929a25f42718962a26b1f3487bc94d064221723e0c3190f8143be43b885d09c621a27b4c31f1075257e7b4895f0cea201c2084f698e62050409e8f690a7a143c21a84109ed3018420886750b1a3da42ca50dd93e2296c51f8a59072e18dc6c6497989ea28ac4bc8a3487cf10d41f38410a19f10ec29f50bda19e455485e50d9a19e455443490f71439433e51589f109b228fa85eca1d09ba278a4a2c44d089e2512398c38f0e61401e422831d1275400e24a90cf09353e5e2e785c903ee1952744c2dd01820bc24b2c5230a4225926d7c5750b191cc635c87311b5e15d42c685fb08f2126c06089531001383e0ce816e9beb062c0b44deda02204926d7cdaf09fa3ec26d7c0bd1ad711f424d4b7f96fe352c2a58c6c96ff151c2a28c6895c331ac6a485491aa129861b983f714ab458c2694a1586320c844284a0582d205b404b81bc938b02f40b68e0f00b91f0618f88ce8e631cc423d81410a320db41718de70d261f041f5889292cf147c7db8dae8e631cc41c8880a9127224c30f86210c36244235fc0210d7d1cc63988967101b2034310861b1261259e4e2880b92ce) (q (ReplayFast.packedGroup 6 0x24648e6c099071a017248cc919119a3a6c33e8eb31c8a231c45e506ba0d6163a8dfc57322bf185c3228260a26b15d42c750ef8ae6076c2c7491986da162c48c8f47138239fa48cc38d12313a360cc8e8c9233233402e807300e201d404b835b0d6e0e3c288880106de07fc87788270a26246463050ef900214fc4e48f689f73241449184e3122d236e4918521123d23361b688cc836706cc30948cd919a09e42c5827703b2014402b8eb31df21adc7ee838f0a220dfc27a836b21de19f4223846700f607fc46388db11ce3ee44bc50ef9c8a231c46d87cd086e119a46dc8db0c3e23527eecfd310023f741c788278d520dac4134fdda05e19f41c7902f10023acc1b58fdd09fe44d2817c43508cd3f767228dd11391331e6858ac70426331a722c2ab03fd24d629b8519027e14fc22184350cf9242e0118e44919b0db41c788cc8aa711242a948cd919a40bc2ba858f0cee1adc1b5827d20c609a403b807b054a242c073830f1cfd242e27f893502c6031c7788f47121524d617a8f689217039426544e589ca43bc4858a2a919b233413e857522bd233681788cd00f609a2466c935017a11f424b84f3126a02f4759847d092e38348318b7d0a2601444668fdd02d204948b1c0dd02953f7608c9087061d2df629b8c6d0a7d24d68318275205e015c49a80511d660dac1b7826900ee0a1415286b708ce2df428c851302c614fc4e488cc996b12d4263812696fb14f44e0880116fa3f7485e8cb52127144481fc5211b4b148c51d4cb59b4a32d46938d971b1233645728d9b08521684104808b237d40be49a8d0986da3f02636c13f035205a249ac935113219c413e49358ae619a42c7401b88ee149c70f400f801e15cc00d86690abf0e3c2c6401b801e1adc32081b304b618bc37f8573126a16342c78fd303aa076413b81ff0abe202481a837f00352ece4ac897d12c625cc4a68bb31c25006e4008f6912e202c4691848f0eee1fac00d834506c20d8c18789c90222317a4b8c16f02da06a40a5455f86d613d42af814b032625c440049358cd2003a404d1391a46202418f84e311bd1ad62408a2880371ad481f8a4f0a422962007c1b30c1e096c2b9800f03aa163c2fb8657086e110c3bd801b1187120c289477b80ae105200dc1b30dfe096c007857303aa163c2fb865700f23eb42208443086e164c103824f0c5e09ac00d82750dc208e41c7837f029a052c461877b126a45cc073830f09b640ba49ad0bd205e42f418780e701de31b45728e9916c11dee265877b01ca45cc4e0902f227224d43f7873d128a3c6460fc31913292726070830e938302ec17a477ba1021aa434a8310803706cc37f825b001e15cc0ea858f0bee195c03c8fad0882110c21b8593040e093c31789c91b6208ec1c78f4705ee052c1b7877b2102006c85e917309b5006e0a586b922e6039c063801b17660c84079477b86fe13545be856502d202c460f84fb1c4631845d9877b138227323bdc3491e321cfc3a1877b0fee123c81f8a30983f1aa4278909296fb13fc7ee84f49393163c2fb8c1f0b250cc61a48b7d0661270629389c90c4a270260fc07506fe0e3c6848c1f22c645cc35c51bba2720c648a3d147135145ce0d88568a2c71354817c9350fde1cf481789a91b66271a49ac96d126a44ce34d89b4a05f1cf439d90f1139a36cc4d7493592da24d43584d0980f2052c03a8d09183f00e41224bb392e6149c4b440f390e6149c437401b983e32d46938c4d1b362b945d9801b012603cc7284d09848a0c3c089811702d131b67d291cc90e30d841b18c5e90db0d24196486b90d621c4293886c98c331841b0836718d93186684836318c123160129132801f003c4628801119702ec73f400f919606cc307800f0ae6163c2c9824f0c5e1bfc30188c50b5e40bc1c79093818e424616d8e54a05f388c1b78e550a260b5428e902f063e252c469502f9296250a7b4d1bb21263da273fce7f06360c7441d4e7f90a20c8c46748cb8ae6003c2c988c50162163c0d9825b0c0616bc2d985b10c960dfc31786ff06de0e3c72a82db018e1ae47d1895b119601c406e803b061e04b41a284d51a46123c3bb87eb0d621a746cac8e7063e25a2691c8e3063e258a4a2c34b126b0d244ca48c58ae6003c2c781b304b6180c2d9864b118a014449a89450d7125de09f851892e3038c7ed4951938e27344e189cf1c2626fa4a5c349065a3a3c35a494580fa3e8c0b489418322063c18748c584b6231249ac00f119b0bd440048c9935e267c4d489991c2626c2463d02f045e08ac10c8aa6918b05bc7d186b8918705ac2b286b8917f06bc4a0455f82da2314063400f8abe15cc37f81b304b6183c00788c30b1a0e348b981d9117e25c2462c16b023e05b22afc1b30c1e1bfc81a82770ae6096c007864b118616341b5838d06de231431781d9118e170c0fe8e55060a0c041c788c90a261ae42af8f650aae233449a831f11be238c26c88e6926b354c1b18c94919b07648ea8969129a258c26c8d28919307644648fdb0a3a232c4668809063e237c47488e11267384c47148cd83b225c44be91d5128a348a465c95112b5232646484f5217a354c1b08d2891933e8c0b5813111920c7c474902b11cd23264b4902b12e5231e1b585cf0d4e2002462c8c508ca156c28948c383b2162c2d985af0b62230a462c46508d2) (ReplayFast.packedGroup 6 0x1e46354879091b70a0414182bd04d1003e0078fc091b30e3c79942018402480c100816111b20e4483d83910d223b9a46cce8b100f18b43e3420182c2269440588070d6e236446d8951040123668a38e2309c908062b9880711b60f9484186690c2619d40b086b7126637c4130807700f6080468491a912f614f446c48db900e1adc46d49a58aea0e347734807900e1adc40448078d6e201a3e3c7c712b1201e0b085111a46201c4d28fdd090d269687783d907de223c2398521121e461c4d2488f8f8a25ca403c8071015208e4118510900f223c40383e4a40b18b447051f585b64072877d1f521dd223e3988807111d480e0609201871e35aa8ffc6410c2547f634186b29a1347f427f493386da0f9246dc8db1e66190468448db85ba058446d91ff0ae624cc2c686750cee19a410084191f820dcc1f891a923f625ec6b88d9b1a4e362415983ad11bd24ce1c691ed06da0dac1b78ef91f82470c83186690cde46a490082b311be23844748521126548066948d211a2e32e42ce83b713ed236e90089230ae6163433a86690402106446d5201871a248c46d83f506de470a6bacd751a6d47fe7f984fea3fb02ec4b851fb8a7a143c8fcc199067d23e61a5834911f147de1a4832ea3eb3f043358414a3e702ec0de4d759ae21ab46ba51f186e61732846c47f21190b2603d82c8a3df0a6c1508612a3db15cc33b867121063f028f5c29b04c1451e8a3831b128d24260388908a3d3063c07351e7827a059a6abcc6f1a9a15246ab42c980ea0b2278bc0191e2d2dc65b8810501ea2a228bcc9f122f2278a8f2c18f01c946d60c8814a95cb2d845728d710fca366a51dca3b236a2912709c07b04c135ee2138d7a93fb0a9413448db9226247c48b88db1c2506a6304825482c305840d489fd23c303048ecc49b239f1a5417851cd862a0c448d2c19501cd41ee24d80bd1ed127f60d48f69017a06a40b08d6a92af15cc0d941a982c23ccc0d486b713fa0b746d78dd31fce0bc42c4873102c619d489386691fce08041a28ff309fe39fc7e083d921fa232c5d991a9239a1fbc3c78957234a41ea8e6c6b31cfa3e9451d51a9a352248a465c481119546a63168a0a9193423c1a589b10a422322709ce13120927f60d486b702c227f437f91a9237b15d42c951a990020b7c288805704ee0d0c0a08822a2671a54349837ca1bb1acc70c913293fb1adc4fe873083531adc0d4508180e246a27eec6211d153a76477831f130d3a2e45e831f11ed2ece34e91bc93fb15cc2c9858d1d3a2eca4bcc0e1232a38a47eb4915a19e146240dc4a714e90f962b991d88353206c0b085750b1a06a433a86690402202c18bc3eb082108061fa8fc08353206c0b085750b26076c2c68f331d16099c10090bd09020c5c1f281a911960d5a0d4c0531d6606a485e88cb85b6423218bc1db00ba01c40a58dff01761392100c1db062e08041a283571c460b6c70e80b10cea19a4208837306f21a5c35484ff12f243744fe8ff90c422912100c31707ca099c0ed88cb07ca014c75989150353080473f80bb0cd219dc157807d035205a40c78124922b388c70e84ff02ca19d433b8411122a0dcc1bc908110d60c8c7d288e89197232c29e43e588b60f9420848cb80ee065c0c9818d03fe05a418788ca862f076c02e807300e224640ff814b1bfe02ec1768e7f062e0c3a745c81b02c215d42c6895100ba01cc1308bb38cd2184a4a8c57507da476248acc931aa20d9469348d992a20d246a848d787622b5a202d1a5080a289240dc57502c2164c13b81b303b2015c40d45358a6a209e09f85149037121c413831f1035209e30f88e09047348c2438823063e25644a6891512e5208e47488df122a23820b0c38f104e1adc1b68161103e208c13b8731118f19047e048238ae217d440f836d0d6e3be4398805700a209e47e991e106d61fec32491cf03fa208a0b0c36d104e1adc0b087310ae63f04322861720c62ecc16e86690b1e3a2c1788ff30162058c27f9127068a3a6c759836b071a39543e6805d23721aa446388e711ae3fe446c4bb3904e1adc0b0873106da223e7e0866921dd058641386b71d66015c0288575111e163c0ec827704f23f7440084f505be0d0c0b08163025e3da2447c8270dfe162c6e9805706de0dac1b686b710020b7c72a86a9090e470c334853717660c7c47788df11d2223c473517d827a0d4c0d480dd0335251e46f88e309c623aa466c8df11d6112447048278d6e209c1358e9b119a17d48f191cd0cfa19241b78571128e3fcc48e8e7e928f1a3c16d8946904f209c8be8e9b119a17d4759890506d61f328f1c1db103d45f646685f5103e09e4028805723c2191c23382770ae206cc759836b0f9a45f44fc4827871e209a8f0c5f50cfa119c03d84330b9a43340fe4827919a15c42fa881f09ea1a94413827901320b24324829d0b95209e46684f50d4a15c42fa84ff103e209c0ec8e231d3619f4324894783fa0dac2e74827919a207c0ed88cd09ea1a942b885f509fe13541bf805700a23f4c1b585c90b9e18bc324864703fa01f441381930352147429a81690162348c4a8848f0692251c3bb51df939e148c4e551dd929a0c7c46f48cd86da23328edc5231b2947668af8fc0a3af0c7c47351d58692271a48cc07300e20d6a466c38d119a09ac02e807304c23be440548cd919a))))) (q (q (q (ReplayFast.packedGroup 6 0x30ae21983aa963b2c7466a8d7d0b42366258ecb1d19a2166466b4b1d8b3a166c6bf4153963a054c0a78b24963b2c740aa8c2a96f72bfc5c3815116f548b62f38a64a4470044911522b845a00ca914c01100592a2607c8109021a2a225dac3bd077e2ed2913c501028d48960bb8bbaa447087c0155221814e11a247fc6270c4623fa90fc07100f211a25b6c3b916d942d616c832e8207040c0ce90b121694876211842d16a51c8e57d8aed15de2bd43918af6997f0bf465f4f158b1a077a5bfc0911e292b865bf8ae085470a8c0fe521b813e486614e82d0940b28140c48168a42f02740de40eb81d648560388038a427166c37c871d0f7a17b2908cf910735483e31386210c7d451e2b89146a41b3bfc122520b81c204b2904c0bf05e9481e20e8454a3db15e41d385cea3cf0b6c4bc51a9818238728c3c6950d1e1332373c6e70b4945e62bb85caa2c7093c78c47f38f6a1fca8a3c5f70b1d44d60eb8f46a21f0fd428950ef9b62091a5f7c2d917de0d1c37d8e69065d2df605e8e0d16f938067008506a1cb26d418c8986a19b097c12c87309dbb024c76e4ebb803e3aea865c1db1c2a37c27a8c2fd1ea138de20f84a31c6d429e05081991cbd41fe151807ca0f710941cc4f0d83063c327bfd0e51efe03c25d7c0a10aaa40ba307c60f175d40fe04d840d00b540ee2b98612a01b1cec3af5007811600ba7eec5771f3d3e9621681c10d853a5609a8e949ee70b5c1974f6b8c0e194a65fc2fb197d3d761d98d6c9dcf1a4c34583149d5b0b5c36046bb80221aec7ae4e418e7637a270ccf9f04ba1f0a707c5c51c8937b670e81de9b4b0bf47564d7b8a3a35ea6bac057082d33f630788989863128c8874a8d80462a325dfc0211c812d361508f6a8e1302243844ae58042432a53ec2f922191b0e2d086c30ded29d61e280130059285e07b90a7077237543ec80031ee525060208a74926b15347fd86b292670b0c0e9824c91b7074c17748c7817e231a46bc0a51ce523262fd858e918f13cc24b489183a6374a438c2a12075153e0d0854e908f211c5358625142d211e30d861f143120b62908e188ffb01dc03c8654801f003c2fd87fd03ae41aa411d09f159e235c57347fd801e17ec6d7838d0095157e1d486470ff9012e00785fb0096075489a4095812a0172025c04b10150b862ba855e82c3372c0b7404b801e012c2fd85730abd04fe038805c8097003c2fd8fd302c23ccc40f857107e6420c46386b706d61cc446d82e1200e012c28c8513027e24d429f82310c8e1732025c4f5237628543988357029a208c02586470c9222fc186404b8a6e13d48dd83570cfa24247f480ed02962efc574804a904713d450a82c7057e08f4118805d0b9a191c33988bf0f9a208c0588890861b21c4683836718d5058635b8160810b0dac2c6404b96c233f46938c4d1aa2021402541e78162383a0b0c80b105a003c2fd8fd30ae612ac2c6858f21063f0430b836b0c8619140b090bd23da211c49a82df228639540f390f7018e0c344848fe91c7636ec0738a7d02ce21ac451c33918c10c363e680391dfe30c20f3c8bf03ce04b4186824a912323248bc416182c22694423cdb1049628540f3c03500ba119c0f34161858e3b4411e86730f9a43dc45f8160905b202c27a84ff001e17ec2b984ab21063f0430b86430c8a47b441689a51b6120b645f824b0fca00d402e91e700f9208e6f6816690131a4c34583128fcb048412547938692211a255c57321060f921f9c5fb0ae207e41b58200858b06641ad42018d4e173a0f3c8bf02d604f403e80350151058606f812c801f0584100800f03b2374c0ec88908367342413f400f801e3da405e9200801f003c2fa880104023ccc0b08fd306d61fec8668d090ce209fa007c00f22e205841008677050616242c58ee680c30e3420b400f9ed203bc400820104d605840a681e704fe0a0c83180610d6e2024007826911b601cc03b807b054a0a9c33a858b0076272427a853f0fc9003e0b082011ed201840f3827f20c61adc141880104b60b140078fc10cd23f4c0d9851922da2722162c1e70402058413f906300c2096c2b98f690d6e2004141814d06e62d34841882d0cea162c16288bf02d645b418783f522c50b1627a88090a223da4077807507e600ec81f8ae480c308040b081e704fe3da435b86ff04b201841628fd31ae90b160b082011ed2079c13f86b70dfe096483188011266018416f82830cea19a42c4858b058a0eac45f837d02d61a3445142c5858a40348a18822858b0df422284830a6d01865a6806083cf20041008161058a0af43c988910d6e09cc6e2905f12ae369433b867b0ce212ac2c686930d16079a255c8011ed20dac25588bf00fa25040b544ab90123da44008079088a0d6c28e89c9061e13d406687cd13ee27a44f189f90c6e11c42554da59ed220041b98b4d105a13d433d86770f9a47723c9c2010d6e1bfc33b8fd30f2635d68e188229a131904324826899bb19ec20a4b65830e052a416c82d0d2a25e25a6c43b0a1e22fc0b54ae99f4a369452549a585be1e424bdc45b20fd236e81a826900e601ec15388da83673f4c2b981b3210640d400789350a251f963f2897a91b7119c33e48919122163c2b988da8fcb2b946ba86ad169a35243f28ac292f734ac5748cdd16ca084c74c495189020df2499c2df2329) (ReplayFast.packedGroup 6 0x49e2962caf9043e024c14692930cc2418c15c826d15ed4b0e0088f8ca58303b457652bfa51a2bc2853c23303fd3c3621590a7160d3bd62758b028ca3194477a8aed0dc22be47868af504764aee04e803a9e1b0a3421692af0b420bf40f8871d1caf1d741d04e359c6a2bb26f1d07b0ca3127432884a3256917ae046802e89d74ad4112d2b909d62c2c3e58599202a197457c875b0f763d7c1038219044a17ac57a8af30afa1e2e6f6912489d74ae420f84eb07321274251865195da062408b80e689d7027495c841f0eb21d6c72c8dd51c661dc4275865115f24aec95e4651813a0a84438903d00fa3ba45838afb030e2bb480f82fb1e1913ae72c87710eb638cc3ac878b013a4ae420f807b08862c1c24f8545257a2be427580ef0202378c01b8aed15e6081c11b8af50b3a29f40e08e5715f60bdc32852bd8126199c22b52bb8a8a2c1c0c6807d050a0a9c1558af715ea07142ce821503d94ae61dc83b514da4ad66e58b04a0a708dc01d5025845e00c229dd157064e0ce4577901f20a638fc8128b0701de03e40a6853b15e10b268698af7256a29b41b38af9053e027c95c8aef00821fb46ed82fd03822bb45798f45047a09cc16452b9853e434c57b833922d9434e02190d2a56b008c08492b5249a010c02082f715ee4ade73d8aeea51705c40bc8175160e4a2c57652b58f4e376c3638005220149360f887ed1c7a000492652b3a55e0a5c2d0842d0c5e078c1ca8f0101422c242e6882525660eec01c8b051b96046c5788aed011e05d417e87eca5673c04584865f255e1684958c42d0be21edc3a9839aa55f0854104821316122bcc53692ab1e022c0a956ce5907354aae3e58b09255229b46e1809d250d4aa6049829704264a9e1dc8cd0a54b0db457e4265811e05e413252a381423742853c41f214e2c0a950c40b15f91e6e3cd8af71cc21c743a2863f22b7182494d479b887e0664152902306720274578817515da3dc493d82608e57197c2cd82150512008c0048005038a2bdc152826304d209ac19c82b915de1cac72c86cb202a00bc57f8a6d22b62c1c217817f0f35456e152843f0332429c8118b03013a108c8ad817315e13c967928df1885a10a46eed29b15fd099632f859b042a0a243cd80430082002457b8aef1bba07b419c82a504d61c7413287450c0e18fa3cdc2890046376c3728727038a1e6c1358af70c7e402c6f88607066a379a292c52508ad4a7e1b98afe9eab00040048f54a53b165c0c6843f0b8a16c457a8b090512085494a8f8300fa2c0c04e8a6d07a24a6494dc37316014a66022841d1d9936966d28aeca52b0ab4907c36115f53b1657680ff1d891f2e1158661051a024c94a82b90b32107c94c87cb241d4a66330828d01264a5415c8599076e1ee431585eca52f08cc0ee5295876e1cac72c9014a5272be41468661040e024c1dc929316124a5494c872d057209ac1b0836715f62bc40c59296a5331d6c80a529799a22bd415485990f7617b42be835b1c2a078294acaf92526009c1265293851a024c10383b919a22bd4330841f046a2bcc008802f0d9e1b443968775057218b476e529196124a3e370928d86ce2be2945c4b7086a4a262aa853ea50f0d9c57852858d5a2bea941c65d0cbe2c0c57c829f1dc14a06262927f8d5a2c1a93ec423011a08a43308f4100653b6e76d84d28b5716bc2d5527b80a205ba92bd257159e0ee46b45257875a0ecc56f4e81818a387254cc86706422562431c62d10c5264e161925693230d2c1a4899089730d2c1a48992896312e425886968e43024c3904a7f94fe2a6407e8bca94ff043c53f425384a63a0484e4bad8b8a40e2200d27b175a1004581527b880e0fec580527985163aea36dc08d0db6327293bc0f701b149d60ba84a301b149ce20f854b076a115a903c0ab177d45e607084f4a1670fec64e86090ede1d9c1ef4c9d87f6481a553d06320be0a02552c143224d2a863209178910f0d0c0c8833c907306b42b4482b905606940cf8886905720e40d0882a953f2a945538c9d153e2a945538c9d154142c60a88706954f2a941108227041e2a9a54fc215153d40ae09a902a9fef3fdc8784103a162040c859527187720eb4569526f87863602936d083072549ae0eb9146a4d31a3c34985c8a1cf07e412550c38baa0efc8734c9d843608b41138c9c96f7430c5bd51318d1e44c22c1caf30b062bf2933c151034d49960fc82c30bf2091a931c1d313812a5e1c88a971f9149861408ed10505497e24191f8a4bb097487d925b8502496604c805aa4af074c13e5255a47e374a929c5d306e61842928c5d30bf9493e0e0820d03dd4936363802aa4973b5c018474d8ea61d32207c40f00b549260a38feea48f22c405c8a2aa48b28b48b38a56816f229c05b8894a4870ea426552418aee184a91fc25d03b948f61608282a477014414152398ba638ac1808696a46f11ec8fcc519220a144a8c6c1d50b1d32ee1c8849490e3110c4384ca987de450a651c19323f12ac62ee918c954b328c5588aa49947328c109820d1951328e651821f197548d623c92338d52038426746d987be1b641c44fb588f23ed26fccde908e237e2918c0e1025547fe2bb91fea45f19b489151458c823de26ccc2f91b31377e15388d69b330a540f84d7f8b3a0a546ef4cd78d4a47b266ac233060e38aa668c42d2289)) (q (ReplayFast.packedGroup 6 0x9ac58184eb15fe11047ad903d22062bdc57d8187038a0bfc1298aee83c71ee457f81e30ca11ee604e87b915ea08ec01d47b9a026194657d909b2575078e3288b0b037e2bd495d824104862bcc57c81e3086e082458145f3a2422bca0dfc09d00760aa40c5809d040e08dc11d8af9161217cc03e8aff037e10dc77a41bf961613ac2cc865f16063e0c0df8431160e2c1458083bb093e41ec70185f08be702740c582a900fa10cc58184411616197421f8b07083628ec57c822b01264ad41e6854508ae1dc43dc85f31ebe165c85392e4947702740c582a900fa10e4580843f160e1104219823724363ce46fd8123022e1adc5538b0515da10540dd8f4b24863de4250816d0672450451d4f219e420362809d01303c54bd632e8f5ea5e70f2c977c36b15f9456e0c5920e9eb7110404e9087054e2bec03e8ee9052a06340c38aed160e0bfc80f8f5b0dde38cc8908af31e0e08f41398dfa9eb73d6c95a509b84863c1e1b08af883c702740c581e315fe194458582ad00f9078e04e908715ee370c57992bb04862be414781c1040e078c0c592ef03d61c5473190171e0e456c5855013a1362bd411d9012a13710e4219843f083602740c58f071616426c3708af8a1370a5c04e8dc3160201145838b030422024c57981c103c6027401c811725de2bb40f58e3321354bc62ce859b15fe3c1c58552ef813a2bd417e8e349dfb023c578821101262c0c031807f1cc207c40f68af703822bcc17c82fd15f62bb48438efd08662c2c9598afea13b0d9457841f383e61bb484e516b8cc245aa976c9f914b6138c51a52e78d4a1cbe1d384ce8e4f2bb41838afa8443010c2e28aff004a16cc584807f00ea01c403992e714da028404e910316062bc457c841f0cce0a1c13682210e4e0ae40bc872f160e1dd474f927316094b9e0e181c70b8a2bfc2d98b090b2e01fc00883bf044e00bc7c686c70d922c04973870f15f209b40e7836d0b054b9e0538b030ea6165c97392eb8fa22bfa974c30701d94b9e0538b03002216e458483d10bd6165c0e386c70d9e38f43dd92dd15ea17142dc8b0b1612089c1e8865d0bda4b961b58582a5bb070c147820d03d94b6605392dc8e271c4c0174ec7814e2c0c96c807f013e29b40518af125ca2bd402180731d8e2bfc0ff8205040e1f9c1488afb24530c041848f569d8f028c578809f14da03dc0ba8043003e029c581807f00ea01c41dc8a17094e48a424e8b070d8e1b4436587a70eea377c1498afb16163ca432d8ec70a7d4b960ba828f16714b8e07780f71d4f03945764e91850e09b47538e90a583127425392c0a5c31d4c37492e105ee0c1c57680fd01b14b866da8db115fe165c2d9839f25bf0efc58452db898a2c1a6e0c4211b814b5659c8af4a5a71c646ea82fd01b14a961dc8f8b2513165c2ce86570cda2c22881c09f00f942961dc83bd160615545825049a14a2c1c824849f160a046457881791c7a0c2c17b80ef003e01fc1b18afb060e2bd410b80330da21dd488187a7001207aa881c07f00ea01c476a8b030a921f8c3128452a14b2c1c824849f160a04649445049960e0c2c00f807f254a42941dc8b032052029c578910315f205e458080452092425c14492c915f54a96583875301de01fc03a8073036a2bc40bc92a5073e23142cb863d16161adc32b52a5836a4a2657883b92511440e85283b325494296070830b0ea64294578910325132c0c053928ca20715244f350a5a05204641dc8b05093e0e6229cc0a71606028c578807f00ea01c457e902d14ea0f1436386d10e961dd488184530a02150c2a48539160d425e0bb828b0f4d3c3657c8229033a009c054812f01de01fc039910124460014579928b0b16429457a82351bda07f276bc3bf045e0e6c76b80329bbf010c1488e5c8617037407782f708360c2c5369289160a4b6c6ef8aff085a4b545858af5055601f26efc0e108360eac1859289025e4b645818b0514da019406e80ef05ee377c5858429085e2c045838f0d1f0607ec57a4ddf8b2e377c2e285b115ee2bd45849097042e0f4c9695289a5ba0c2c536806500da106c07080dd01de44b457f842b25122c1a896c2f706d630ac57e85970d4e3d5c009830515ea085c8964f0d9e1a2c1c94f80270836111c07080dd01de0bdc96f9289025d4b7e750902925aa2c12786c42b253d3b56144828f15f23b5457b430b822e4b4457d830306163d5c57f842d1e1a0ab458552dba5b604bc05092dda5b22c0a96dd02925b3107c96bc41d1bb94b56032806d08360ef42168b0b00fa0a9c1508af715f2071410981eb25a71c4c01952d186c62bc2750c1191d414b3e01580131caa2bf2966c0ef021e3a8458250a9873616748548af4a42f048c2ac818d242d3a7e0b8817515da046c74f52cb960a046c75052c9860e2bd2963c4430ca9378e95c8af1076e4a42104c20903820a240498443087a2c1c5808de3250d3bde576811b1609378e022841f004a4ae46f1875b1cb238cc72e81eb03060bdc77b8aeca4f34ae40128af90126087c008802f0d8e1d4c71e927915ea0a240e092a903d62c2c17b8443087a2c1c580904920f6060c0bf849d15da40445775279a5722be4049821f002200bc367872d0d8e1d4c20d87d10b2e4b145858443087a2c1c580804520f61274253849f15da2c1408c80e523d20c1c5778afb02fa) (ReplayFast.packedGroup 6 0x29b4829859115e2062c57d818d160e00dc14882528b2329b401b80f70b220a44585459194da03dc04481711be2404c79c8001000600445df8af3051a0a4c2c88af91dfa2bda79cc0f7006e404c04481711e7200ac00390609e73414c00f803702e202248098e511c5a2bbc14c819115f5198e378875d073d00de10380710cc603bc01b905314d9198e10380710076198a72bc22b15f12eb6103883780e200ea331c07714da20dc5848bad20aa198a5d6c837161216cc5858bad15da06540cb8f5a975b20dc58485b3161616e457f842d1e72395c5838199031a2eb45784e5795fe129c2cb817105ee383e06c8e570de120de1178a6c852301dc0ff85b31612383c57f8071052200dc53683bf106d426e6eb80d885232c2403b81fd01ba2bb484d84a7160e06640c68af105221cac946509b80ee07f406e8aed16120bdc0ff859702e20364378875d0f7229b41df839ca10f06240868af0a0a704245788189207b03f4576503182122bc22c1c4a7073d078e0f1818b15e2160c07b86df90e229b20f1cafb03c61b7a42dc85b15e12a9e36386e91e851b7e53680fd15f61b7c578818d24fd1b7e57d8291161208e442d458390e20664583842f03222bbc020901f02e201dc53680890b06206c36f8afe8b070a342c18aa6a0270bdc79cc07703f93c1e17d8afa975b081c53686630b230a445848a6d011201dc783850d20aa2bfc2cb85b3161610b47ba8afd0b1637b2148ca6d045e2bec17d8591161629b4044817105222bcc0088e5100562bbc36381930dd22c1c93b849d094e2eb457f42918b222c2c536808915f63ce457f83bf052200cc58386c703261ba4718ce3115dd3d7e1b28afa8b2329b4044859115de064c7add27f15f53ce657d85c520be216a148c08902e201c403b83bf094e10ac4628a1705320a2c1488b0316162be457b867304620b3613982cc8b232bec2c18f3915fe10b42c84f3995f6160c2c88f2588524a6a783cafb224a216e1b28af88b2302b4020817105f62efa2c1c07900e201dc2ea8a6d00c60a4c14c828d15ee2bec57c9087032a06440cc8af115da2bbc80f8b0701ee3bf45798011044e00ac72886c705ee1ba410290e915fe04942df836b15fa16442c183cb10b53bf6892835320691b7e02086df1deb004c9774525852e086c20d843f086610e45838b0316020f44046852525313ba62cc83bf24960e7a110c29316160a1c57c82211d8d39de73b8afb1dd22bdc0368063050a029c7648ee1086e10c457f8b0b160216643958a6d1dae0a8c892820725862bca76bc30715da03f476b4e7785160a6473b4ee9850e0a4c73bcaf91616029c21b8ec89c6b0efc10d859d1f15380e5788dcb860e36fe1b18afa8cc7088c57943fd883e00441e885eb0da21dd43638753011a0ff4585865d0b32115c7c48ec1160210ec2918b0687fb107c00883d10bd61b443ba808d087a2c0433183fd08a9194e103823b047208d42d98a6d15f22bcc3298aff1b7e01e493c92869b7f0aac32b4d7f860a3952329c0110b66111c1b5865315fa181c1e285eb0d8e1c7c3a5901715ee448c5808401083a0f7a618c65d0cc22a9e584823915f1194e15584410ca51ee63dc8a3b813a4a1a164c09d15e20b242ce92908593070404e8af1012203e40ba81ef0e32375406c82c906ce129c14b8af9160e2c2c04f8dd091af070437b912103de2c2c1428289086e4a2457c4871846e4a323dccaf90e57027c8294723813a4a3c57844eb85f60704105829503d61c6438b8dd51cba089600380d283e7027496841bf85f62bb204ec11703e602742758afe813b045c0df8afb013a0894583818d087e3b2478345f18aba14fa112c117037e2bec11282538d5a2c2a112c1171c1e045c0f9c1bf15f6078e11b8f06822f4ad42f88253040e2bd40f18b09013a045c57e83c7044a2c0c21b872b15fe07cc57b9087054e2bec7c18ee9160e2bb421582ff1afd07ce2f88225160610dc1298207013a07cc15087b915f107ce57a81c5051e093c21b88d71f063ba40f942258be2094c1038af503c62c2404e822515fe11047ad8af7051e0714438807d1dd206340f9c18b030e2bb45838afb15de1c8c25082ff03e6181c2cb865890e317c415682a11e0e2bea395c09d1c6a027401c8af50be23d6c57b844104a6081c07787b915f23afc1508aef030e440a08bc1e316121b8c57a811715da0bf41b58aff0b3a0eec25189f7133227a489891948be3078c584872b1b962c142f883bb0f6d17c60f18b090e56372c58286e315ea045c57682fd04a603bc10385f115e6070461887b786d62bfa2f8c1e316122bd4585859b052e094c103823d15f2197c2f8472b83c62c2457a8b0b0b360a5c129820715fa28ec6e58b05078e21c411e8af90be317c43db8e3d0eca36640f68efd15f61cac3038f2494772bf40f18b0915ea166c1298207013a196c32e865f16062be411e8af30b061be438e875d0f7a28ec5828123242e158c5838dbf085e2bfc1d890a894770f1c2f7425395ea02741298b0b006e078c584859b052e048c08b8b0515da086417e81f10e3a1ef46de92f5160521c657985832425094e1298af909d62bfc22087b9813a456c328d29500f913ae0f18b0920622c141128dbd1605094e04e8253024600da129caf5160a078c5848871160e0a8404e8e7715da12841688dfb0ce6))) (q (q (ReplayFast.packedGroup 6 0xf14977411780de2c0c08b8421160e066457d818d25a1045e0378b0303c6065c08b8af103ca29b41648afb032a2bb407c819115de00dc57a82fd1e361bbc1b38e3315f2371457981c1041607ba164c11725a107a601b8af500de2c0c0f181e902e20a5417f8bad0fd907a60458aff008a4a6a0f2c11715e201bc58181e3006e2bd40f280410002001c577818f03222bb457d80f722563d9a0f2c06f1606078c0cb803715ea05c40f28b0904363b3414a8afb032a06446ee8aed15de00cc36386e91e35079608b8af100de2c0c0f1808b15fe00dc57a81e5161616c41b58afd03d20a54147828915f62bdc57c81991bba48bc5838a750802152475a41e980de2c0c0f18197006e2bd40b88ece83cb01bc58181e301162bfc01b8af5004605c482982971cba1b2c53a92ee822f01bc58181e3006e2bd40b881170312062c5368aed143e2bea0f1c08d012221c20cbc597032e29b404e8af101162bfc0378b03006e2bd403c807107560dcc1b58375093a2c042098039008a40b407780df15da2a3457d819103322bbc28d8b070a06276a0cbc08b15fe00dc57a8171032e0dcc1b58b0115fa011400982171d75065e01b8af5052a07a40f28afb1bba38e4718408b806e2bd40458aed032a2bec14a806f16060624578809103c629b41dc841f03e616840cb8b0a83e7085c851419780de2c0c0458aed03122bc4048818f15de01040b8803715ea008c0ca8afb052a065c58381e314da0ee46e0865b00f201dc2cb865683c7022c57681e3023648520f1c06f1606022c576818915e2065c5838549160a15a40f183b5093e216406f89e683c72c14045908715d9022e0378b03083e00dc57a817101162bc404881e3094e2c1c0cc819315f62bbc80f829505fe01045df80ef01ee485453641e380de2c0c0458af10122107c0f18afb03222bbc0f980f9128107ce01b8af505122be40f18afb00de2c0c0458af1083e024450b8a6d006e2bd46e28af304160bf416441e380de2c0c0458af1083e024450b81f2811701bc581841f006e2bd408b8187031a062c5368aef160e2bec04684a70fc101be01b8af500de2c2410c84eb03c62be40458a6d006e2bd42f98aed032a2bec53e8dc515e517ce2f9808b14da027403880cd025200e22f9c4eb03c62be40458a6d006e2bd403c80711b8a2bcc53e81c115f6065457682fd03d607bc46b82970b2e2bfc58583ab0ce63b8c23544eb811629b404e8af1006e2bd438c8dd509d62bb407c8f1b15de06446df44eb832a2bec04581f383e629b20f1c08b01ab28ec536406f811629b404e8af1006e2bd406a8af90512023c03740d580ee090c755406f811629b47808af3013a2bc401b8af500de03e45768195031e065c40d8afb15de2c1c38b804103c6411a037c03715ea17cc58381e300de01040038aef031e06445768afb01aa0bfc27545f38be6065c57645f383262bbc0cc8afb006e2bd417f8e9709d71bb401b8af5011629b478085f280df022c5368f0115e600dc57a802302e201bc3728dd51c66206c2758aec903700dc57a819515f60be489044eb811629b47808af3006e2bd4011817101aa407c0c884eb15f5035601b8af502e23cf2045c03715ea022c57d8195032237745768aef01aa375478d40d581aa2c240458afb03322c1c6ee819103162bc4044881b15fe3a945778041006e2bd401181710d9a3aa45798e4d00dd3a96213929a9c9b00dc57a8077051e0a24726481b81162bec0c88aef0082062c578808903322c1c0ca8aed203e377406a8b09006e2bd40b880770856129c874890b1036375457c828f0d9a2bdc75486df15e5022e0458aed03124b42045d053006e2bd417f829502e2022c8918af101122ce2045c03715ea1bbc7198217006e2bd417f80d5161205c403b85d1221a38bc0458af31c9b2bdc57c86df84e63a9206ac03715ea086c06a808915e206240c3818b15da2bbc57d82ff20a6448c7a98dd5000a1b3490b41bf8ce611aa06ac6df006e2bd410d8171037e2bfc2ce83bf24220a5457d8ddd01aa38e671c8032837f414c0df4ddd8316065457880f715d906fe1b98b01006e2bd410d81bf160e1b7c6ee8e4d25dd3776022803715ea1b1c36586e9208e2bec0ca819115da3c6c57746df806e2bd410d8065037e0a4658381e38856109c6ee41bf806e2bd40b88197033206345768afb225e2bc201bc037037e2bc404e8189207a29b20dfc2910dbe042401bc0370dd2078c57d92d1031206fc8914efd811e022c438caf1013a29b20f1c0370dd23bf4148819501aa2bb457f81e3204e2c2a129c253160d03560b8819503220664576901f01aa2c1a01bc2910d8e00dc4388a6c806f0a4401b8b09047208d457c8af30116488a01bc291006e3dec57c823115e6004490b4f7b81163dea77ec2911dfa29b48548231046a2be4584808b20261b1c7bdcf7b242648aa809cefd052242a4536823115f20bdc80950a99dfa29b414882f7006e2bcc00890a915f208e458492170d8e1ba47189140a42f00c41e59213877e456e3db8afca2832bec17b86e925a2448e0c4818715da38fc57750a99dfa29b400882f7006e022c01586c720271ba49078e31831606540c88af11c622bb27adc09d257d3ce61d58afe9dfb0a44438c09d10e22bc2148c29103122bc441bc1951b7d0a4641b82908b2316e40ff429195da) (ReplayFast.packedGroup 6 0x1c6439b829f15f60224578827b0fbe03bc08c8b0505f2094c1e983250bde00c4171857d0396077c57947df806e4a04073427b95da3bf457c829d15ea086c1508b0b0b360a6c57b8e611c7a1b1c38c8dd5053e2bec07e8f4300064bcc018425394da022457885d504a6092457a82f91dfa2be40f18b0300fe081c01b83031616166c6cc87190e3a1cdc3ae87bd0fb20aec13d8b05021e0f4c19285ef05c615f40f047d9806e01fc0f18b031dfa2be41818b0b1dc21d961af8afe84a73bf457c81e3160601fc01b829d06063b6412946f3853a07f41838aed01fa1bcc57f81ff0b2e00dc1d980130eca2c2c40d8f750736078c3ae8b030da200c4755822f16111d962cb80370b662c243b2813b16051d960f1841f1dad1bce14e81fd060207fc3538f568a771c7c154853b15ee18243b28aff0b721434579901704162be229dc6f30dd210a431783d90fbe2be411c82a320c60bdc1838f790fb22bb403f853a8fbf0aa402282b11dfa1f6482a8db1060e21c457687a702f62bbc141900a8fb30aa43a98045006e165c2dc8aff004a0e843d3839b093a4ba457687dd02ea2c1c57892b91f062c0a3b2c2a9068a00943a587530e3e10a402287df0c121d9477e90170f4e2bcc82a82351c56165c18383a115da05ec80d476588521d2c30483df0eca2be43ec85970c4a18fa3ecc2391c51118e0a58aee86bf0efc80a413b814e0c0a093c037024e0a8476c412795e22be47af8af114da3bdc57a841b006e3b3c06684630a7e447c09d850f1602109457f84b3160a049c7f184e4827700dc20d853f093a3b3c07b8065203e2bbc09d83270fb20d7c6ea830106121b3411492ce88c72bc453680f7019a00dc2aa8463160a049c79485c50b8616cc57f8bb5084a128c42b8b0106f2133a77bc06500d601b459c413b80d6106c29f911f093a140409d87d89d9f0aac1568af521c22bea766c0fd00653ad62218f6c9d43165c1d04e978b424abc739cf910741394e2198b029c9b085c57a4e3995f6408c57b4e318cb619847948b0a9bc7004c6efc6db2535377619c8af69baf0bf457a4dc19b8200ba37bc2130dee370600281ea975f086c7aa87ec975b3bd475d4ae5842e29b210ac037042a086c57c910314d92a3681480a7257d16fe2df85c70d2d285e19c8aee81b7036c6eb907a93bb0ee46f18a6c92033e0457648d7852e2c2c01b84371da923560bc8dc08a4b166c14b821b03da1c743ba852490e3008401192c915d9206e211842d16063b8457f47e18556004410381e3006e08e458483d1103600bc76486c7058e1d4c3f0865690b32bc40ba8f4301a62bec17b91b890ab0604365802103c6377c57b86c70ea600dc00387a7052a0a2c57a8af90e5629b43f0906320be081c11c8af31612206c764883786c6028c578481b88820ff457f47e18b2e1714975479d830200840f18001000600440698af30de2391c82f875d0b2e1f4457f85c51616108c14c8e5c8ea3008c02181e3042e0be47178717208e377c583817703022bc45768ea1259a3c3c58246df85361b7a37bc213200d1bbe0f184471602100420e84528ddb110401b84eb8542440a112caf503822bfc37b871d0eba13ac1128b07093e129c77b422595ea2bfc0e086f70e32375438b842d052e03bc011809d15e2023c58181e30be62c1408d8e9f15da397417e82248be7078c57a8aff03821bdc38e8775013a2bc493986610cba2be43708b0889d710b48274303854239ca164c089021600b213dc1191ccd083e09c923883530a4c0d441e98b2e07a437a8af4841708e40ff41e9806e16845858443054201f2047c4350142082c582855508d6023c33c8f5a811f0274578808f03d22be2047cb0903322bfc1078b0b0b3210b421a80a1006e01f4142820b160a155404e8af11d3e023c29f849d096e2bb457283a0841f10d4050803700fa082c5828555013a2bc474f819915fe0aac1538af515ee14fc037859d1cc2127425b92d315d9082e21a819915fe0274578872316120eec1058af9041e4a8c7af420f814200ec5848aff1616166457c80a1006e01f4107907f046607dc57b827b15e609b4480420f95fe2c2c57c8af52566091a105c09d15e207a67988dbe83cb2b941cc419983321c8c584419986e62c041b58afd087e0274578803703322c0c209840103c610741e1885503ca403c74f859703d2027c76491031da200ec57a828515ee081c86941e99606175457c866704560d844ef88d515f619f401a8dd083cb2c0c1e181e3013a2bc4582854b13ba114c3b8875121fe2bcc6e28af90cce1adc4ef419986ea0274578803703322bb478e84c501da40741b1830315f506661b583730332028401c809d019a04a20ccc417175d045e01b8285051a440c57c408b85fa3c82037c20f042a2bcc6e28af8806f045c536809d15e200dc58381991b7d00de08b8a6d00e2394c08b8a6d013a2bc401b883715d900de0378b030842045c536809d15e2078c0458aff006e2bd403c81e503222bec14a82ff03d2165c1d58373093a2c040228e4883cb00dc57a811714da07941448af91b8a2bcc0e08aef00de2c0c04e8af10a9210840458aff02e201e417e8f1b04161bbc3788e330f3a07bc2cb83ab06e6127458085030a5507965778041203e01bc581842103c600dc57a817105fa2efa08bc11700de2c0c0458aff032f)) (q (ReplayFast.packedGroup 6 0x8c5368037005e2bd43f0829d20be2bcc031822515fe3b846188b0280c7008c53680370e32018c07780e5060e2bec12981fe844b008c53680111f1a2c0421881a387fa2c0a017c09d1616008c5368037052e05fc768807d15ee09ec7308e3d0d8e00bc57f842d042900be0118a6d25e6008c5368ef5005d05fe14b802314da00dc03d841b0346085457f8ee1087e10e45818b07160219741e892990a4a05fc0c281c515de2bec57b8339206a07045794215877e428a0d1c02314da00dc38c87d900c61d6c0778e331e4e039204ec02314da00dc09d82a1160601f40f1841b088210f42218aff16022c1c76080450eb6396471981a303de3e340088af320be027457a41ef804629b410d822715ea417c57941a3806e04ec581802314da10f4580844115fe3b043ae86d10eb638cc72c804508862c1c20d83d103c60a8404e8af50b86068c105802e8347008c53680030026004457e8af3224a395417b8305120102760118a6d006e411c71a8e6b15f5023e9748afa8047008c57f87231612027457887b915ea1674047807300ea01fc04f80a1042a2be45818d990512107c1db89dd218a48420ccc2a105a101be96d8aec8047008c58586ed1eb5008e3918b0900de166c57a85970046023c08bc07303fd043613682b880df01bc58180231b7901be0378aff0e462c243e58af9013e023a037c06f00ea023e011803a80df1c8c584808f1cae023c3918b09006e027c764806f15e9023e01b808f15ea28ec57c809f1d91023e0478b07250a10bc3918b09013a2bc401b826515f20a7c881408f8e462c2408b809d15e200dc047806b02ee05cc57d8aef25061e6a047cf5b022e00dc04f8ed122062bdc14f8afb1cc21c5473181c5013a2bc41a482570c72434c0d1819880470274578803714762be404f802303c62c0c09d8b0b03de10cc770829f057e11ac57d86ad160e023c2aa810c83df28ec57c8037013a2bc40f79103053e36fa0f7caff040e28ec57c823d15e608dc57a80370e462c2401181e3160604ec585859b0df21c743ae8431086a2c0458390510fba1274576822501cd008e51d8af9047a2bcc11b8af50382027c1038723161202745788037050a440c20d802300d2235c14b8295051e2c0c5858afb15ee1bb4275844325e22bfc5808b07076e15241cd87590eb61e6471981ef05ee4b042958503256d008e3918b09006e28ec57c82852206106c11b8af5040e02745788023161604ec376844316062bfc58383b70b3a05e490840238e462c2401b8a3b15f20a14881841b046e2bd4011823d15e6081c04e8af10b361be438b88251cba05e458384351d3e10fc58185f3160920965848af50b3618bc0228825160210e42e6428594762be411b8af5040e1c8c584809d15e20a14150829f05362c2c57d8af70b3605dc6f890d29b8312ec0734d99883e0edc2ce92bd255a1dc20f2c41f01f60ed40f2410d821a2c12275c43d09d5277604e8af10a92152c9658b0683cb05d425181e48413107c1d6839a81ab2bfc57a89dd15e6082458592a901a92776144802503c6106c03a803725562c2c21e844316022c1c02289dd1b32484437287a71cba167471986c71cb22c241cc92c105ee37046e18a6c9b3300dc0bc818315e22bb404e873714da41ec3ad875d1c661b440198dc101de3662104c289056210f45808443160e277402281e3083600dc1048a6d002249e475d8ec782f22bc2762caf908722c0421f8b0708822c2c102872701aa3aae1e88eaa8e4f060c0c287269d57007c022828d083645ac71fc36b205930c682f8af300221f84220843916162c046188b0907a2089c32e86db25dd30c611c8590903710fc3f08af9201e2c141e781e306d60dcc57e8b01083a206c10390631c8a2bdc58586612165206e1b58afd00260dcc580900f160a0f3c21f81e3005e1b6c3308b0b0556206a3f0c037004e3b22105c22f04462c2457985b320bd080e29f8b06804f028c578810920be2bcc00880a315e2029c581802700fe082c1018db1040e08e43f08af700562c245858ec70da20f446188aed0eea1f8c6efcf2b160d082e0398ddf04162c226efc0a315e2377c6e58aec9bbf01fc0538b0307a2417c579822700661b1c37480a315e20bdc7638e3f15ee2bbc1b1906315f60b0480542c9802201fc164802f15e2087c0518af89b4b00dc24e84a325d22bb207fc21305123bf401b86cb0e2e00cc37b80ef01fe366617b80e4976b2c242d88b0a90e32bf400983cf042638c46ef485795da0604762481b8da21dd4363874b083a0dac57e902d00261b6c76e83df0cb63dac58547bd877a0f248ad478b8ae6164a328c5b106d617f41bb859286070c0c32884470ecb40a495f465195f210dc01b86508bdf36945364303806e04ea032c3072509018e0448af1004e3bf457c81e316060194031807f006e09ec1818ee11db21f645858aff160e1d6c2cc83bf1c661eec39b822f1dd217bc00280110afa07b45798af504621e2a39bc037093a127c073811916091c6677e8af903c62c0c01b802704f61c6476c8b068e3340f45768efd15f2078c5818037004e09ec7708aff0fb20efc3ac875d1baa1b448748003204909ee5368efd15f20a8414e829b16162bd457b859b0436398438e875d0eca29b477e8af9053a2bd410d82a11616166c14d8af71cc238f4363871d0f7a) (q (ReplayFast.packedGroup 6 0x4b02044c28d1dfa008c536801f187e1b1c01b859720aa2bcc91180ef1cce40c2031c425008a00c4581802f1dfa008c536806316120c0c585828d01123ac475d8597002241545794089804629b401b8727030a060c57d8aed0a76039436380ef0065018e017803700fa10dc58585990cbe4ac2018c02f0562008c536803700622c2411683d100fa018c7628aff0f962c2c221843d040a2c1c58082f70e4e022457680db860e483a044c4a701b641ec001875d0da202ba031c02314da2c241e8802f0cce08b422382b1006e018c57f85c5087e10e41d48b0b0cfa2c1c58088dd03f203b40cc8eaa80c7165c20d802314da0f4401786671dfa00dc3e58b0b088610f45838b011d8239643ae87710da24af43f1922b0a862bc407781bc806300bc158802314da00c457f80630b2e16cc5859293051a198404482291dfa008c53680af002600443e88afd15e61d6c2c5872d03ba09ac15c4089804629b436387530fa1018e0ff803115fe00bc158905515e6008c536821f002202bc367872d258a2c2c77e86530cb602240318af681130a1c0864063805e0ac40118a6d006e41fc946927915e100c60178efd004629b400f80370b72143440d8af3160e004410f842100622c2c1468661040a070417b8727160a0dcc58080450d7a08347164031806e3c12017c02314da2be40178b0900620224581806315ea0a742dc8c308333060c5764063804629b410b808916062be4031802314da00dc0cc8af303c62bdc73087151c7a398c36381a300fa0a8414f8b0b15f6108c3a841a3838a068c57c803100f610e42208b0116163a8c0d441e3834602245818af9006200bc584802314da00dc76881ef221210e432d8afd1602004c1e286da833302245818af90062018c0118a6d006e06620d1c08916062be40188063005e2c240118a6d006e081c11f823915e62bd40ccc1990d8e38f496e86f915ee2c2c2208ed08333008c536801103c600dc2f58ea9079e03bc07e81a31609022657c803100c600bc584802314da00dc181867908662c2c768846b15ee0a4c0448af5038a0664103823f03da2bcc71e80110d8e44040f4c56715e1066601b802f161200c4219808915ea3b4457b81c50cf20c0c5858063059609ac0cc87151cc606a494d4199804607a4536408984720a742c84031805e2c240cc867900622bd411c9218806300bc58481990cf200c457f802314da022458081f315fa0ecc57f802f161206641818b0b02fe089a0f9c40b08d1022657f802f03320c0c585842d161219e40188063004629b40f9808915e208941cd8755044e398c10382d105960a6c1358af7038a06a2113c42d0d863e940e28af30dbe2bda112c02314da0ef42358563160907ce022802f03320c0c585829715fe10b458486790062018c0118a6d006e05fc85183bd08d62c148528563160e2bc40bc87ed1ce60bdc9604199806206640f98af6833306645808aff160600c401b82251d922bd2112c063004629b4760875b1c6607a610b8e6083332c0c0cc81e883e700dc76841e9806200dc7648af515fe018c0f48b0b03e6183c57b41f3883e008c53683b903c60a3c0f941ef85360b320ccc031006e3b2457a8b0315fe00bc584802314da19b40cc8b0a83d3008c5368199852e085c0118a6d03c64a9a0bfc02315c900c657f8063005e00c403d81ef161100c603d8b09004629b401b8207047e08e45798af5002200c458586f90e3a38f43ae86c722022bc40578b031db210c45838b010fba414439b8aec815f0ee42f54031804629b400880370606110c5818b0703c63e241dc92c105ee00c2031c02f1612008c536806315ea0664103823f15e600441138aff0b42168c2cf8b0b06062d34581826b03c60ee420f81e902fe17ac58386c70d921d4c3a5870f208a0b94136843d1602011483d86bb094a129c3448225015d09b62d08b0b05424a22113c02f1612089c581903704cb0dac1b98416844f008c536802f1612066411f8af30022081c113841b087211045808b0b25de08be22383c508021b6c2f586310d8e1d2c1ef4227804629b40178b09033208fc579801100c62bd4103803706d62bf41e285eb0d8e38f453e8afb053e01f2112c61d0a060f8a106c0ef03473704576419980c62bd40178b0903322c2c2d08aff06e6068c581903706d6105a0d1c02f1612068c14d81ef8cee0b420e7d2e315e107061e785451e8217aa0d1c1e3005e2c240cc8b0b00c62bd42d08aff0b2e0dcc580802314da2bdc9778609088e10a400983c508021b64859857d0bfd0666336819882ff08340e080110bd6073c04ec7110d9d018e2cb802f0dea2c22017c02314da00dc017859703de018c57a87e120be2bcc04e8aff0b322c2c09d81a2813b0a740118a6d1862394a031c02f006e166c2ce8b0b15fe0a847824031a49e0044389402f804629b4117809d161617540118a6d006e00bc0188af50b9a0a5c0bf8ed100fa2bdc13d829f1cc22bec71e86c700c600cc07787df15da060417f8df1175d018e01192f314d900c6017809d161617540118a6d006e3b2420d83a515fe49a41df8063160610c421a8e7716022c1c1af875d0da2089c8928af300220894018871904a703bc0724227804629b402283bf0e4e3ac4032871880c7008c53683bf03c6089457991250d4e395457e820900261d7436885ea805f) (ReplayFast.packedGroup 6 0x1fc7ba90a303e2493410a8afd077238f40338b0920521b1c7868af080cb00c457f803701da039c18580ef05ee00bc03f802314da029c58183b900c62bec1838af5042e00cc3638e3d1f1600bc03a80730b424a245854063906e00ba018c03701da039c18580ef005e008c536803103320dac03180a90a724a6a031c03701ce03bc076802f00fe01d40118a6d014e44b457c8ed50516023c57a4031806e039c0178023006240a40974031806e039c01780230062018c57c4031804629b458283cf088e00dc07380ef005e01fc03a82b1015206d411480330da21dd4018836b15fa0dcc3774063814604ba018c545040500be0118a6d006e00bc0318aff019e2c0c0f18031087e11045838b0b02f2060c5788aed00ca01bc0cc8b05079e151493e406f83c6018c57f8031087e2c1c0c1818515d901960f1806315fe00c421f8b0703062bb40118a6d006e03bc08780e709762c12018c02314da00c457a81e300ca2bb40c08afb006e408c57b81370d8e38f47a8406580de033c581806500c62bfc017803115ea0a240118a6d042600dc07682f7026e1b1c71e8e2f03d607c457b800506e60dac03e8b0115fa0a9c1178b0a826f033c581806315fe008c536802f00622bd4109813680df033c581806315fe008c536802f00622bd41098efd006e01bc57d902315ee07a42cb8e611c7a1b1c0f784bb160a043c78741ef80c62bfc0f481e315da060c58384bd09664b9a0f4c06f15f6078c0678b0300c62bfc0118a6d005e00c457a818515da060c58384b3160a0dac4384185819e2c0c032806315fe00c457a802f1dfa008c53684bb098a2c1458383cf0a8a0dcc07f8b010ee238fc229406f83c6018c57f8181030a01ba0f1c0cf160601940318aff005e00c457a8289004629b41098efd006e078c57b81e915fa004c1e2810d1d761b1c02280091c7a2c040f5843920460be457d41e980c61eda0f1c0cf160601940318aff005e00c457a8289004629b41098efd003e010c72e86cb026f4bbc086c013078a17aa067c30300c62bfc219802314da00bc0188af504263bf401b81ef03c6408c57b836b15fa004c08687690d961c5c01580cf1c5d04360318aff086604dc2cb8c2b021a2c04585803703de078c8118af70c1201941ef83f91e260834583817903d10836262855d218d07ce0ba8af0826f04345808b0b00c62bfc219803703de078c8118af70c1200c457a81c500ca00bc144802314da084c73087150e3a398c3b3874504ae18fc193865b08d20fe41f08501026e118a0f7c10d160201140318aff08660194017803115ea0a240118a6d04263bf401b81f321a607bc71c41f3805e00c457a82891dfa04345808045004629b400f806500c62bfc1098bad006e165c1b58c2b0f7a2bf45828013097638b457680ef01ee399c57841ef80ca00bc0188af50512008c53682131dfa007c01b8ddb0fda001417b82ff1c5a094c57641e395f610cc01b8181030a05dc5768b0715e213142f841a38046043c536410d80c64a7a032c06315fe01947928b0a80cb068c583802f00622bd41448efd004629b41098065021a215c6e88afa834700bc0188af505123bf40118a6d04260194086885715f600dc210842f084e2c0c5858b01055a392a086c06315fe04347528b06821b37c4585806515da01ac0318aff005e3bf401184b3021a2c0c093929d2071043603192d681a3107494d406580c62bfc01b80d100ca039a068c06315fe00dc18580ed00cb13141484063806e018c035806501a21274073830b01d9018e0188af500c62c0c06a802f0512008c53682131dfa00dc85183bd160a04340d182f703c62bb407680e5096e04647638b0683c7068c0188dd6819f0bdc01b80ef019e3a9a0e0c36d1601068e0188af500c62c0c06a802314da00bc109828903e21c743ae810d1dfa428c1de8b05006e4a2c1d08af1093a06645768183160e10d47b641998232039a086c03115ea018c58180d5005e0a240118a6d04263bf401b806501a2127407680e705ee03bc92640d58b420222068c0d5084a10ac58080d1160d03560318b03005e00c457a82891dfa3a5c04440d180c62c0c21a802314da03441d990a52542119a068c063160600bc0188af50512008c53682131dfa3344044c30316150196017803115ea008c2f74063872a00bc0188af5004629b4109803725520354585806322762bda031c03115ea008c536802f04260a2420f8efd0772428c2ce8b090b2e4aa4585839501aa018c57d82ad00ca02247a28aec8113060c58386691e5101960188af5038a010c20f802314da0ee4017828904263bf400f80370f4e39743ab86c70e2e127401981eb01de0344032406380622bd40e28043083e008c53683b9005e0a241098efd003e00dc03187a71cba1d5c3638717093a00cc0f580ef05fe01960738aec80c7107c0118a6d077200bc0188af50512084c77e803703022bb403181eb0e3a38f4363803301de039c24e8f1080c700c417c8af4806300c41548afb06c200ba018c02f004629b401b80311606392c580806515fe08a4031406580622c0c01b8ede80c700c4581803700c6397c583406380622c0c017802314da00dc03183bf077a2c241818b0516160194393817903062bc4576811901c901961468425008a3bf40118a6d003e00dc72e8e5901121f741d08aed00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c0048aed02f62bbc014800515ea00040168af900fe01cc0118a6d006e39ec57b801f15e638ac10282350b2e2c2433383d10bda18ac15c401f83863a42001c029000a2bd4000802d15f20024576802f00fe008c536801f1c5a000c0098011177e2bf457982f701a900060048aed005e01fc039802314da00dc021804100ce00040038af715de00ac19c86c70dd20d540694005804629b40048aed01fa00c457c817f00520024576802f00e6008c536803700c600140bd818302ea2bbc5838af1205201943638e3d00de2bfc9548b0b1ede0bdc1ad8e2f1bb901be017800915da05d4578902903062c1c0bf8029004629b4037836b15fa378c3338661176a38c2037c02f00122bb40ba8af12052008c0cb8a6c80cb00bc0048aed02ea2bc4814807f004629b453a803315fa4ae43db400580622be40bf800915da00bc03f8075004629b400f87a71cba38b448586c70e2e001424e803303da0e5c2cb8f3880c70024576802f00fe008c53680430082019c57b8aef21d61c6a018c00915da00bc03f802314da028c5788175167100b60048aed005e028c5788175014e2c0c03f802314da007c3d38e2d0d8e004c032803280530024576802f00fe008c536801f15f606040148af9014e028c5818af101ee00b457a82ff0ba2086c7a48b0900622bca016c00915da008c536802f00522be40518af101ee00b457d807f224a2bcc00880630fce00ac0038aa680c7081c7424029805a023c017807f004629b400f800915da2bec0c080a51cba1c5c3d386c7005a018c57e80cf15ea0bfc2e886f700de00a405787b6819f00b40048aed15f606040118a6d003e00bc03f80a50f4e1b1c0318afd019e004457980d5805e01cc0118a6d040a07f42cb836d06d62c0411a8aff0fd22c22067c00915da2bec0c0802314da007c017807f014a393a031c02314da004c03140a5805a2bec0048aed004629b40228001000e2c041b68afd011e018c36386e901fa3d0a047c02f00e6008c5368207042607f457a4063805e01fc0118a6d006e04340159029039d00b657d8063005a2bf402281c0805b018c003800105ee00245768181005e01fc0118a6d011e2be405380a316062bc41e280f720c200b2047c063000e00245768181005e023c814909c811f0bdc0048aed004629b404786e901fa034a047c02314da1b1c114810c80df00bc5819029014e216a031c00915da06040118a6d05ee018c35e8af8806300c43d38bbf0d8e000c53a802d00cb2bf41dc87b6806300bc0538b0300122bb403f802314da010c0038af701a644246ea8afd0d9a29d2004c02f004629b403280a315e2042406d806f1c7a00bc03280a7160600c403f807500e6008c536808f05ee1aa40528af501aa081c1608e2f019e2bdc16f8009052e2c2c3068697254a130457f4009814a2bd40378e3d011e0bdc06a82071c5e2bdc0178065019e00c435480db01462bc403f802314da007c0f580090f4e44dc0b98a1681ab029457a802314da085c06a40db805e4b6403240d5811e033c01880e11c2a3da2067c0a515ea01bc71e808f05ee38bc57b802f00ca40d4579910d12322bea052c08f005e01940518e02811f023c0528af4811f00dc072802f00ca028c0188023011e01bc3a9802f00ca028c57880a7160600c424e807f004629b41dc841f209a41ec1cf8b0b1602165c2ce8b09245e2bdc14788c502f2377a052c03701ca00bc0328073004629b48928af3002207f4017802314da01940138597014e2c0c0518031093a081c7c4808f825e12ec57f406f805e01940518af1014e2c0c018807f004629b401b86c700de2bd40478b0509762bfc1dc80a51d0a4b8c1038032814b00bc03280a315e201bc6e58af4811f00c4017802314da01940378af5004e1a9436380a315e2029c581807f079e042c1648a7515e62bf46bf912480df1b1c0118a6d042e00bc03280a315e2029c581803100fe008c536806f160a12ec57f83b9021200ca037c3cf021600ca032c03100de2bfc25d8b05004629b403283cf011e2c0a032c03100de2bfc2628b0709762c140118a6d15f2019457a802f00fe03fc3b8808f160610842a2845306d640b494d408f95f200bc052928680df019457a8031093a01bc3638753011e033c06a839c819f00c424e806f0d8e1d4c0478b03083e0e62047c06f0d8e019457a8031093a008c53683b9077a2c0c58280d5096e023c583406f804629b457c806515ea084c017807f006e01bc07280ef00660ee43b2406f804629b457c806515ea084c018849d005e01fc17b806f160e12dc58283bd034600ca037c289004629b4109802f085601bc0bc8af120524ae437b8f110e3901be017807f004629b400f8e7301aa2c0c1dc8757000202ba032caf900ca00dc06d80e480cb00c4017807301c2019457f83a70409019601880e101de2be4017807f00e6008c53680650d8e488c57981fd040e08d496f803280cb1d4c01880e1093a01940378b06811f10ac3a983a080df10ac3a9802f00e63a84102406580621274017807300463cac81492b9040a107c2cb839e806300dc076806515f200c406d8af48063019457c803115fe00dc07680e701de00bc03f8075004629b4109806f01aa2c0c05483b9036a00cc363853f209101be0328af90512008c536821300622bfc01b80ed01ce0c2c07782f7005e) (ReplayFast.packedGroup 6 0x20604090688167175c05b80b50166258a2ebc869106602e442245d1900a22522e2c9430642214a2d2d1a312f9168e1a485a1a3fa47da2cfd16513191676922861d25d9166e6ac88948b3323b42c8c31f1309160e2a78ffb1149157652c88a514b50e561ca8ff48a93152443d861d11011526311861b10f114ee15d8539858201f2297c4e3139d14ae0ea8f62896f12dc7b88ff08a4b0d247b9450d90fa0c844c244eb8d261a3c8ab88990b95131623b8527095113061a78e7c810705cc04144bd89b21f6a252c42b0b05079604881e4893703ec93a446b812249ca231c69d1bc910ee1db927088730fac92f44358afa46c21eec42507b906fe05381be82171a940854023814e008a219c4ef246910c621e860e885f05940f7440f82be467a0c7c18f0295026e04d840e884f10ec8fd442185ba467220dc36b06ea126a206c9e50a4627aa205c6110c2e110489d4097812e43ca041c08324cd100690a80e487fb0ce48da43f38d1a44a2068c0d124ae0ef41da83af1599034606883f307920f0456a43f39aba0f3c56540d181a2357a1f0c68b0d263d5a1d4c3731f4d0e662918934872b3fec2a7437b8a4224d21afc46f230a036a1aac75d04110d1e2b890ab0b920aac963432f89e6382a18ac4731bee419c283430b86e61042184c3f31e650c1e34e847109521e243a043038ada17642d240d181a23602142c2851b620cf217fc0b9091d055e05c8156859b263418c89b8843b0874534863714d50876319863514cd01861f58060837f10dc0df4203840608741088c9e859315dc13442b98bf6463214bc6170c220a9c32b429585ae0baa148c3131c520c52142c2a9040909ee0c8835c833f04d40cf83471c4a3e8485a427385be3f1a136c47f1f79095e0ee8f4684a7135c7ff422f8ad619fc8368612845b01943488fca844f0d2473e42258af6185a031c57300ca1e2c842827700c5088635087830f5e417210dc7ef042b1cf43c78687065d08360a281490326144a105ccc517f9080e6528223156907f60398a6e83e702fc0f8c47d092d07be04b805a83db1a940fc8e2701c21a5439741eb8a4237320f4ca070c5a247a0f1c52120ae141a0e7c36d0c2d07061a38db30d8a0da20d1ca1321be267a009c013030f44640c38a648333266418c894c832f14bc41341878afa44648db418584c2099c15390fc82ff0974140413781ba0b7c4b541278c823f72086c6451e5d042e2bc83a70b91041e16d919481ff03fc5b78105150d03fe07a80fd14f503de16f814a81b71a3434a831281ab0e5c2d440d1a4ae0f1456b40cf86e21842057ca8914fd029623c8cba811f13bc7e7406f85be01ba044d1c5024901be7d991c31946433a035c25d0c2d019e1c5908480cb0fbc30b406380b201cc04d846d04c5010e23e91a0806f104420b803381360162018c18704c20dec70a402f8d261a2c188402d83aa451a015cb710202043c083402986961e4a013c5031401008e1508673059d007e2068fe8802727d42eb89fa8013193c32b843d0c2d00161f48f788003002457680271e0e009c17b801315ea00140048aed004629b400f8af101ee0004017807f005a44945798011044200ac57b86c70dd200a480f8858805b008c00f8001005a00ba013c023003e00040178027005b2be4054828d0111009e0098af500020024576802f004629b4013803115f600cc57b822105262bcc58591250462170c180802c806700c457d801315ea00140048aed004629b400f8af101ee00bc03f802915de39440088af3046209cc8654031805e029c581801315ea00140048aed004629b400f8af101ee0004036806900fe0a643ce8b0b00561b1c42a90c08053410493d900a8027007c0008295051e2bec57b801315de05bc820401380122bb417e8001051e2bdc01788d716060a2457c8005004629b400f8af101ee01fc78d8e511baa004c00886cd15fa2bcc019910907a22c22002c02314da3934000802314da001457d828b05322be41058b0a803f000401780a315f20a241458af515f600a4002c005003d00a6000802f01462be41458afb050e2bdc1468b0b05122bd4036806900122bb40118a6d00522bfc01886c725c212746d284a7160a3ad45834031805e40a40118a6d01462be40148aff07720024576807f1d9900a6000828b15f60a1c57b828d16160a2457a92291b6900060048aed005e01fc0118a6d000201ac0148031205100a6578803715f200a4017836523722bea01bc00100d60024576802f00fe008c53680a7160600c601892d4805300040148aff05ee00dc57a80d100122bb4017802314da2c0c81480a715e21f4c57c4037805e00c45468b02806300a457f802314da10842118b071616171440d402980122bb40178023083e10b42158b0320522c2c0938b06800b00bc039820703fe1a9c0118a6d060200c2000c02314da00a40028af50002081c00f8301061200c61148af9005b39543798afc803f081c017800380e607f2000c00915da008c53680fd00122bb400181f300060194363875300122bb40c18b070052001457a8001005a007c180830900622bfc017902900122bb4039802314da395457e83c5041238dc2cb8399160a07fc24e92931d6a2c2a018c02f205200245768183160e05ec577802314da206c7c285be803f00bc814800300ca1b3c3dd872d0d8e)) (q (ReplayFast.packedGroup 6 0xa2c68b428d85260a345aa8d8d190e3df40908baa8527345c62d8b3d02421bda0bdcdc500d2198c119803b00e6429c00185c90b5a01b435380a100ea01c495d8eb309aa0a4c06684cf01b2455c0bd828707ea15042b484a105320a3468144a19b0e12846c8463b981e0a345ef42939b8a01a43318233007601cc85380030b9216b403686a7014201d403892bb1d6603640bd828701a60c14607829917d9034e26a80d2850f08cc001803b00e6429c35383010e6d036626a807500e20b7c069c7130d2e1e443a84069846600ec03990a7000617242d6806901b201b43a28dc5046600f43a587570236034a06cc233007601cc853803d000617242d686a700d2452c16d87131c464a5c2c580ef014201c46e292bb1d66033438c814700da1d1406c8293051a30d459a8ce718a6338c0a88eaf1e2d036606981211c39034e695828719fd01b6119803b0006452c16d929700e6429c3538def0e6e3f02034c06d00d208cc01d8073214e00f400185c90b2e03bc17b80a11b8a4aec759826b0dba036431d867f0dbe0d9c64b81211bda2e3c2c580ab18fa034c1aac3550de11b7e6cf8c9116be04847be8bb08cff01b403480ef0e8118ee6928c630eb60ed436f40d98dba08cc01d8073214e00f400185c90eca01a4353859701de0bdc0508dc5051a18ec25180d9076a0ebc688858b0cfd18ee14686dd046600ec03990a7007a000c2e4876504d616b435382f7014201d40388dc525763acc383830124721c4c3c8863b0e6e0dbc0bd841306721504013463b846600ec03990a7007a000c2e485ad0d4e48e4180812105e20de4308863b090d1c1e14682991f0e315c6838f7d02422e5a36ec233007a09ac0348dc50dba0a6414687150e0e335408d8d068e0f08cc01d8073214e00f400185c90b5a1a9c0778dc525763acc5f28bdb17822c3c090830124722da43c8847d002a055427a85430e0d1c5636e828d053208cc01d8073214e00f400185c90eca09ac03685ad0d4e165c07780a11b8a4aec75984d50ed22f6c5f18715060248e41da873706de05ec1058339010d1da6146829900d208cc01e80ef007602846e292bb1d6633540898f871a0a315c5cb854b002a055438346dd8466371495d86dd17d2318c66a83631a191b76119803d04d601b495d828b0ee61b7466a836718e11b763b48233007601cc85380030b9216b43538597014201fc95d8eb3183a2c645fc83b5060248e439b836f182a082c36e8f7718091dce08d8367179d1da66118cd51aa91d961358233007a000c17b8dc525763acc3a287650e961d5c08d8c9706ce34aa3b2c76505260a346298b3519d23df40908b908ecb1d6c1438cff166e31540908f7d17291d6e6958b4518c604847be8ba08eaf37143a587568e8b08cc01d8073214e000c2cb803d01de37143a2874b0ea61d5e5ec828717d11d4e26a8233007601cc85385ad00061a9c050807500e24aec01e830501c21c4c34b87518a8211f42b490bc8e97371414c8293051a2f5466a8ce08e8b01b4034874185ee128c70746638cc634741498ce48cc70a1c1468cfa894f02b491c40d98cc60362252c183094e426c25246bf82ea0604634404180821afa39bc3790d2d1cbe6b2840716a91c2e63e8407166105ee308870a815b36dc38981468123108c010804102f602b43448bbf0122316a396c6830d3a1c9e4a589ca866304d41984723826a406a013cd171a26349c68f8d2118760fec013454584121d5472c86d50ee23d8464e8b58873b0e746c344cf8d52133c55d86950f2112862508545147d0ade15982b712611bce3798c628e3f26b418d88e68e3b00942168e5a8e331a9c16d83128e2f2f1c1b18bec8e2b2f8c5e0854b17c91c2e8ab827e810f1c2c043809116191c2e36e84530ee21dcc72c870b0736020c5fd8b131eee301a389c4830d2d1c464d9831b11d91bee0ef85711e291be61bc91f4841733141058b15080e304236ec6d70dba39643ba839b08a6302c2a58bc681f705d407d80d28def3df45cd46f58cce08ae11588f28107345c62d8c39167a152c04145c98d4e15e42e446f383ca3472319c6331aa91bbe37684a306ca3452376cbf1094634f215ac8f3056a22f2375cbe31efa2cfa374c4230cc2115a331c42d0cc51b7e24d84a30cc51b6e0898e8701cd088e11191008db315cc2f582968da301ac21e8f9e8d9f07548a3857312dd02a601a81b501510a3e4428321131909566d88244838b071414782548d9b155c03a8071096a14fa0bec17d02f605d40c08c2882fb1b340b9817d17851b369128bb881eb03f407a8a788d97097413f46c783a60bd208bc23b0b72045c01d46c582b23e9a361cd7719ea18246b34003800600ea266c47f09991af670a8e1d06ad1aee494862312611a362bd83f50c311a26211916a8d0f10e40a4467f83be4244151467993e2137c42e43dd87ba3b4c83d467390de27a42748a3e8cbf127c2508bec8cbb1a3c34985ca8ca7016420a46458c7e284431689288c7f18ac31489128c7319b481d463189b237ac80683d48a3f137423b851f1d6d183e317904a8c1b1a6c29086b28bff38447f245a18f2e1e543a187f50b4117ce5bb8b7506ca2dca2f8c88b056e22ea2f7c349026a389437d87eb1cd216822f6c25b0c2917ae3268f788baf04d423983f39c0242d205bc0db05520fca05ac3490dd5) (ReplayFast.packedGroup 6 0x1ba2010cb190516301200cc41f076a0bdc0f284a3094a0e7c72c87710042114c00c870a804313542a1853f165a0a2c82140198dd2114c62c84071641002e353859701de0bdc03f800b179231d45948c9109460ebc01f842d094a1c744a08c8d0d7e30bc91c80d90271002e26a84cf0d4e165c07782f700fe01d403880190016036401084a309361bc43ae8041085a0e82020cd6f075e0e72010c597183a2c5c5ff803f075e1c740bb817317e2083c5de400b89aa15a4005849f0856279c41083af1c922ffa00cc2f70a86151c29f800b983236845ad84a3085a00fc72440078466000c01d80ab09aa01cc85385c90ea6133c050807500e24aec0038c7f0016150c2a3853f1b05002e119803b0142001c6c392bb18fe371468a8073214e000c2e485ad001610a46bc828706ca34f2005c233007601cc853803d0006172405587530142001c60492bb18fe05d47598b53007e008403485ad0d4e03bc17b807f1b8a39243d380410e0a312c0d3814d0dde0c042534007846600ec03990a70006172405587531d663714353817b00d20bdc050807f2576002c5898b2716aa2cf45a8802102ea152c90e83c10dd21dc43b68e470f4e001c07d400b846600ec03990a7007a000c2e480ab0ea63714353817b00d24aec0058bfb0782101c5e38c0f003200fc2a5804d0cc21a2440a86b7102501360778bdf1a1e044c2038eeb1735006600582330006371401d8073214e1a9c2e4817b003237b4799806d02ee01343308bdf19aa340a036c0ab046600ec03990a7000617242d686a7014201d403892bb178e0c14069404d801602ac1198eb3000600ec03990a70d4e17240bd80a102ee01345fd8cd51a6101361e084070832277a00cc0ab09aa08cc001803d007601cc85386a70b9216b403a80712576044c2678bc702f21c5c60683010e261502005c03f015608cc001803d1b8a00ec03990a70d4e17242d6817b00d203bc17b807f257600840058c8718b631cc21186610782101c00c84551d7a02443b78181185a1b54633804d060248e40a680ac801702ac1198dc500d24aec00583670de5002e1198eb3007601fc00182f7007a03bc0348dc500e6429c35385c902f60e24055854b02ea0334010803f08462efc02087a70dca002c36987050eda1c945bf814d00da2e8c5cd83c10dd101b611980031b8a00ec03990a70d4e17242d6817b010601b41358f6106ce343a041c0ab09aa08cc001803b00e6429c35385c902f6020c7d880c8810708cc01e80ab09aa00ec03990a7000617242d686a701de371495d8eb305b61c642538287186e020c624826f035102ae119803d1b8a4aec07880ab0242345c0aac367190102ae14c80f102aa08cc7598003007a371401d8073214e1a9c2e4817b00d203bc17b80a100fe4aec6f68f3303062c9c5aa8b3d000205d490e8661015620a45df4183853203c40aa8069046600ec03990a7007a000c2e485ad0d4e03bc17b807f257600fc2508b87190e02ac2118bbf0302060c63383551905128614c80f102aa00841198eb3000600f46e2803b00e6429c35385c90b5a05ec03480ef05ee01fc0ba838917562e8c5cd8423080e006444b826b04de01b45c9438982ea00fc0558f7f177e108c397429981e20554119803b00e6429c01e80030b9216b417b80a11b8a4aec7598d1516a6360463f812117523df4135826f00da33da078c233007601cc85380030b923acc95d8dc501421a9c0bd80f105322cfc1b38b28853308cc01d8073214e00f400185c92576371403f80a105ee1a9c2d6806902f60554078828d01de00fc14c8b89192202ac2168bbf03061afc646835586021c4c3c89080853300fc119803d01de000c17b803b014201fc6e2817506ce34945ce842d240d0a360908d2106ce322a0bdc58b2122077a078c15500d208cc01d8073214e00f4001859700fe371495d8eb302f60a3414c83ad04121d646ea80f102420d9c59540f185ee37b40008f3301e22cc433089fa85330a341198eb3000600f495d8dc5007601fc03990a70b2e01a40aa817b06ce2c92146c2331d66000c01e92bb1b8a00ec03f8073214e165c034815502f6107c2e485ad0d4e03bc17b803f05160a340908367170a02ac5df81810306319463c8301247212bc3899080851b0d9c63b428b84120e243aa857d0daa07741358f6082f705ec0908d2b18be2d046898175007e0eb438e417b81de0bdc6f6857d02f600045908b3b06aa03c20bdc41f007e0e2462c8b9902ea481a0aac233007601cc853803d000617242cb80a11b8a4aec759828b02f60a345e08b0f17c62f940908ded16d2162c0aa8bdd1e2e3e3c104428d846600ec03990a7007a000c2e4828b02f6165c0508eb3051a04846f6857d0b160a6460e8b19180a0e262038019075a08243a68388853308cc01d817b01424aec14c836717910a661458233007601cc853803d0006172414681211bda162c799817b2576198414c89fb075a2f141b18bea853308cc01d8073214e00f400185c9024237b42c58f3302f616b435380a11d6648e420c837904162862146c17b04664aec1b38bca85173714119803d05162f7c08d8d16851708cc95d817b06ce2f1a0bdc233007a371495d8cd502360c32034c233007601cc853803d000617242d682f71b8a4aec75980690cc601b4135817b051a18ec66a811b1a7e))) (q (q (ReplayFast.packedGroup 6 0x2702331c2790cc51bd686190c915960f0c56a46f389de11e40d346f1832614fa377c3a723911bb616e91928b9715e42e546eb80ea0b3a374c2a104951b96160803504991b7e45f816e8dbb0dac85546d7865e400a042c1f9215615c404241d19102188441f40e786d6133a04ec09d03a100be2c6868b0d260a440738077032a00ba36ad01912591b4e5b08c4d02a2324a35fd0631c8a184a017c1ff005d1a26765827e8cff03741a9830e8cf33d2c18746738d4e19240fd85ca8aa706842a9466792123882332c05b04fd198e04d867c8cc315d4465463b99260d9c69345f382564aec09445f189de02922f2c2c321f517262a286528b7b120c28d45ada3d20c3a2a5c47909a514d623f85348a8f36f4096454580e2257a285ce410fdd13361a8835300f912be29f81930a31129e0ef827c894b02f402144a183f2335a24fc48323e9126e1a4846d8a463ff2235d1510ef5116e0628e1488af11f40d3445587da00da229c3f500d510b61d3893e84370d3c4168521026a086a0ccc99913ea103421689f108a606644df889f0636237c314861d0c5627844fc89050586074c46d82830d2a1a1c0238fcb17de04d44f64453833227d44cc81830636237c931843b8c562412216c6b7081907ce27981f2885713b47a644298a5a1332211c3f50c210c560608314883f015c0b54315862a125a209c2a323e110364fa83e38c4627ea1d0c1b102d2063c0944301860223fc4f9439f8c96193403e439d85e20e6e34a91a0836f01cc6e341a980ea01e40db416d835205b21c4c7011f4d0e1e127907886cb015c4b8435584923cb41234089848202221a3d1e514090c5606091ce832306446fa43058af63e7a180c62b0c46240a175c1450a2d0a6e02b8d7502da0f64285429980ae0a02149c05702d90a3628189e48517120c1c68fcb02860fbc2368461007e043412f8614850f3f2c1f78339044908ce12e87c300d508ae2218ef0843f278c1c389f4841f120c887420b8af61a5a104c1d71f3907960dd919083b7014436541b38cf219ca0d4cb6502dd069e1c584948147028c14d82d08307217418e899883030b8c0cc417b814e3b220bcc3b3199905de2b78ab082eb2a2c0848bcc82ab03f407c8a9c829f0764835413983b20a0a034c06905e1045e28e90ec81f7148418a40f188e241ba06cc34b04a5034e65f8bec819b03e454940ab843e2aba048c04d1111021e043809114be179c4fb40918bc2176c4fa408791be23b42ec88ee81070984309404180822b8c7ae8d8480ff30cc17e8bba80db08746ad40698d2a125a027c23524a101363088617054e0982020d0d508762b6a01fc45b08c201f2012cc7b188e053c5d3402193ae178c4df401594c64664535400b801627ec91688f28017444488985e511bd001e03880e4800708cc01d800300e6429c003811706d61a9c37d82db1ead001e1198003007601cc85386a70b2e00f407782f7014201fc0388dc525763acc00385b30b7a008400a82db1c461c4c3c881470016420401f8e150686395437c81210826009402090191bce196c135804d02aa15a40278d7b081a12942908c170416021a027cd9b0a8a35c2026c02706ce3782025c3b124dd010679d923e807f00ec38c80711e05009e6b98d8b075a3672012c02717c9002e1198003002a002c01e4015846647741198003007601cc853800703be16cc37d838f0d4e005416f8e54802b08cc7598dc50076028403990a7000e076c2d986fb0366000c35385bd1afe09ac01082f72576009400a803f16ba306c7be8c8e807f09ac17b803f06ce1baa01fcc5d0cca08aa00ac1db04d600f417b803b00fe01c40398dc525763acc01f8041179a2cbc00a804b009e1b5c723909906b631ba025c3f907fe49b4644403f83b609ac01e82f71b8a4aec759803f00830edc37a829317bd00fe17b803f1efa0d9c5a1403f86ce2f9a012c2331d66371401d8073214e001c0ed85b3036600f401092bb004a04c4025803f024201045c68367173d00fe1198003007601cc85386a7000e37142d986fb00424aec01f8c951caa0d8c1808d52809700ec0508dc5257600f41468b8906ce2e72020c167076e2dec2f88b9a804b08cc010803b123200f40388dc525763acc012403f876e1bd468b4025861a04842f9816f028900866e28233007602840038073214e16f42d9862f00061a9c03f92bb007a3acc0e384d50042076c0ef86fb1afe133c01f84830e261fec16a830105c20db409480b10a26147413f824f0082009439384d923aa1bb2012c025079a32141b38d1a808301043f7872d0d5d010639982eb1299009626a86a71afe133c1da8025094627a201fc233000600ec26a803d00e6429c35380070b7a01d42d992bb00421bec6bf84cf03be076c0388e5509aa0b7c09482e10192256c85e4025883e0ed426a86a71afe133c2cb850105c20db41c68129073642f406487551cb2150c2b4804b0ece1dc41a384570c0e0f8c609866717c1008626a86a701420b6c38987910d2e11f485e8019a10215a2005c1131c39001e1198003007601cc85386a70b2e00f407780a100fe01d40388dc525763acc2e485ad00d205ec05584d50ea6133c003802500160ed420f8019004201045ee8bc51622198401f846b11aa1db460190970a822fac180871280830ed4104828b1cb22c3c58687710a96) (ReplayFast.packedGroup 6 0x20c42fc1d30fa6217c35c43d387a62b0a46ac8d5021203e454048d5978603f4548485f83a61db42fc89328fa700e477f809f05050e8e8e4837307460e9c14b408381061af4178890101891af616e8185117512e625c85d9132114f61ab8153019a00a2041c083120213fc272885f0fa623540dc857b018a385435e886b12060fd429e48d5920213fc46a885e858f0b1c18648d58af603141788e150d1e21ac1b9870a8fa71f4c347869305ba03a446a870a90bf06e404181d7120220bc232885f018a112e27284ff1c2a1af448180290895240e0818dc50619217e27f87d30d2a1a3c16e80e90332217c20082129203020c47f84558716115247fc1d70c8921ae8af8610907b0db48af80ce8a7b00a429e471980ee01c4167431da3ca3c2419f40b5863a226a000c357000202d40a9408385ea020c062453d8a6e21ac6a8444b88ca066427f84e508963522041c083071e1e2a041c2ef1ba623140a486930d7201341f883ed010603a429b871913020d5c27e88dc81070bbc349868f1ba601341b9836d06ae06e40cc853d00e2242401c80830052054a29ec0e50a7a152a041c2ef0d26374c026836d05ea00e423380cd107a03943348077010523760dc81b30619235e5fb80f918dd1dae1d58e130ed523561b9804c909b17f442683548c3f220c30f8866918b0fd491b47db8fb628b245dc69323a100c616e833d067e097c8088031025922ae1fa91f881e7214407990ac8baf28dc4dc88bb14a6175c4eb4873906603cc439885110d2175c429489780562142440ca0b0c52295a43dc9150a2921e63168a1290eb21d431386250c46243243ac875124e18b450748758c5218ac48848718c4e18ac532486592621884535442d8542193c963842c90c3464c2fe485f8ee20e9c2fe47e99df63b6a066c7e90199216e1b5842a8bc724a42f18930804300844e8452f8a5e271a3f0c9b711561f8242bc24d0b720912264c4c909a520f6020883d0f990f461c983d08993045426443a989660ea241ec49301890f6e1ed88f087a735241e28d36879f12c402043c78f9a0dac109c3cf04260f4c1e383cd1599208e411909f21b61f8a0a9c153107a0ecc1e28d3c82a734d455e83b91a6100065bd8a710766054c000885702a22de242cc36d052d215e5c283b3170d0f3e10983cf07920f0457143cf95a60f3c6b64855907613a4475484d853a0932425c3150725084e109884b07860f14573484b95be0f2c6ce483f93f6278422689f0882719048a2841323fd20f655f83ad158120de64a80f91841113e2d982448897113c43a844b10c11dae1b9876a8fcf0dcc81c8fc089c32a0c3f384e0906322142f1887c819b2a5406680f909c3438c54241b389c206ca227c449089e219224cd1cf093108de1218237226120be1c9836d21fa15ec30b82a708b60982414c997137625944ed852713b1209e4258527109920963c5836d1df11dae81c86188e731ce43b5421984323362218c43107da496a410cad121ea2b623a5c74b1339206e4188623105d00260048812902b420c77c48138af6184a1e8c0410331084e6b98d6907a22b3a055c0ab216e2a8c1098ca6815732e40558ca0842f204c1088217156d204e557822919710be640982fd05f22fca409cbd3198505d681c837c82ab05540ba46f5948a460451a417982f21bd2402c8810c4e20f23f0c8b9146a27542eb8a508d870bf461046098c121b0c1d987e08ea7374c3dc813904fa1d4c02d47ed8b6a3d5a37acaad15520eb4555417982f20f141dc8cca82f305e466940418dea01023f4c0fd0fce2a0a066c0cd15051f9e1e283b31811041608280fd16d9182656e8ab30c122baa3f1d09f21a11f866c98d7d0c1233e23efca470a4e294a270c4e109d2137443744e190ee138451f47dd88ca03423e1c2dd1c2a15e43e143db91c20f6c47445e98bd2177447747db916627444d985d714991f662248a188fa7031417847d1901a1ee442347cb9fce124c90047c389221a5a3dec0c505e91eee35484f101c210a2203c2df08710fee1fd840716ad0e7605f839c853737dc87880b105350bce0ec879d05e51ee60ec87a6835f06bc93d4681900200b40ea82c30d0217ec87747b79d9648ec03e47af801e1ae23d3c2ef0f3b1a4c8a746e19d661b84141479b88fa32ea3ccc5570a251e4e23e832e8eeb0e3c7f34773871a0c5a3b7d2030edd1dc627f91c881473fac051829883130624072476f83ba3e523b4c02d03aa1da2377c6a508f213b4377476d85861da214ec29d04091da613e82831b624832262c5751f91088e34e84c4802300441114335866a27f23b3c6a923d905de35081768ecb17dc7db475d83ee0aec122475b80aa48f23a2c6a50d261d123acc2830eaa0a023abc2991fd61d5615d82688ea701cc13442478576091a3a8c3850706217a3a6c9910c5623e23a5c38513351d161d385d28e8311fc51c473785b645820f9c1f313411cbe16e8e548e5b0e9c38547278c5e42ba14dc37f05351c963fe92c70c151c76296853485a709e41694195a32206540964655886e195238cc3570372066a2ded1271f3204f4866807c8287050c2de451782861c5c28b869519451c5e0a185188e2b081412545358a6a11fc305470b8d2a4722383c67d224a173213dc2dd239609ec6f34705853e454a37dc99303a60b0c87746f783ae)) (q (ReplayFast.packedGroup 6 0x116c27d86b701ca335c4a2801311ad019e000803923723bfc0388073010601a416e8dd31fde0cf446d81d7028e098c033809080d3000401c8eff013e01a40e9828280d300040418eff019a0bbc17881d70922124c35b8068819b020c35b80cd0736480443a40cd800200e4039869523723bfc1308071028a020c27680eb0dc6081c24982ed019a20943b29019040a251410e8cf318e22fe46218cc901f23afa066c49300d341f443a40018002385406280830d6e00046e982dd010601a423e84951caa0dac1b681a703ae0334079921f2492156c1c440f390ba1f342fe85af1ef2249a066c0011ba611f403481a703ae0b7446d84951caa0dac1b6831d015e06a40fe827b1dda060c3e685fd0b5e3de2034c0011c2a031404186b70106155c0008dd305ba075c066885d1c2a124c04184ed063a01a42b0804109c208d443e817905fa188c42740cd81061adc07991b91eb203340c140f380020b7418e88db01060cfc07f88d5019a03ca07fce1503fa1564207820f04f503ce1a58998819b000416e8083063a155c70a849309da01a42b080cc80d30b7446d83731eae3e9c35585c7249216d438c824a800301a407f8000804b2214311887c800303cc17882f50d1e1a540eb800100d2020c012839306d61adc21c91c9021e25140158872804b03cc17a82f1000201a404186b7004904063a8887c804b075c0cc83570206043c01580291036009426d8d37020221f411a838505f22122012c68f016a10a48c380130bfa05246e48025158e0f24080410f81ca03a403b8719016a17f438a410383320d5c10980d10bfa0e9c07484db0056067a080cd3715860f2c6a9400180d2000407fc0c50d8d0006041856501e60bc417a86930d1e075c034808309f6066407f84bb01ca000403b8079105e1adc3fe8719009e3e5c38a40ff85e21a3c34a8357020600a407f814902021af425c410180be2c6c41940ff8a5a42247b24001a3ca12ec072807100b2158400040f380d20312048c6b710e901a61ab806911b6074c34a868f0122244424a81a706d605748e480e9033203fc0d481ef1de60a0c79b87cd047203cc1ab8945021d03fe04180690d6e024446d86950d1e12541b591c901d202bc0e98911034e0db434982d5124e073c308824f0c5e03fc2b4851d1296214a07fc09b243e04ec141409180d2020c35b81d30f96066442685650d6e13b407487cb06ae02444a288d50a9102460e9875d0d8e13b4074849311b61a541ab88ab029215842ab853d0336215c1d2853880d30244034809108fa12541c5837106da03fc0fe8efb04c2185c1ab861f128a03f60808bf301fa2b0a087c105020304040878a80820b352456183b91a7d03fe041809108fa12541c5838f06da0dac1b880ff01d202bc35b802906ae0664082861f0c2e17ac13040ff8122020c1ab842b03320e2c42d86ef01fe02bc01486b7020b004c2fe8ac71a860ef46a940ff81ca3cfc2b486b7243d02461d482f505e247640eb869306da0e2c04840f581ea03fc0828a808753020c2b280830d6e124c1d481d723790ea63fc83cd05da020c0cc84ed01d2124c248857b0d2e1aac1d483d38d2e0dcc2e085bf0fda186481a824a879b0bbc15f87f88753158429e42bf8d7a21d20cfc02907a505763809236816b1a3c396408390be02d422d80b5010606e41ab815d018a0bd40cf803900e2039427289030971067e27284b906ae06e44a28ac3021231aa0aec4ff016b020c35c80b51ba6075c23e815d034e22220aece1505ba09ec03b924900e6016401c82bf1bce04c418e80b1037213543e18493050a092c33a84fd08320ea40cf885d10ce20cc0ae8876833f03340c140b5810606e41ab80b5033e0bd417884990d2a1a3c1b591c9097203a40d98902833f02d404181b9033e36ec23e81a70972242407280ae833f02c435c80b506ae020c0dc84b703ae0bb423e81990972067c4a280af122a00e46e282410cfa235c19583cd076e16ec69f44b7816a020c1ab82ef096e00e404f807111ba039434786950e1628241b99236833f0d5c0dc91e51e7e441c4a28ae1139e067c43b44b781620d5c0dc84b9128a02bc8f28f3f220e2b844e7819f949626c40cf88b0816b020c05a81d7096e010c44444b99082188444144b7816a0bb40eb86b9010606e425b8dbb0cea19ec2a5819909fa0d5c8c984b911aa249a2a5c0e901ca464c03b8714896f02d417686b9010612dc01c8dc50482000c33e832b0af228cc8ac44b789260bb40eb81b9096e066429e8377096213f225cc0290972055225bc49306ae03a425d890a816b0d5c35c808303720bd417780b109263d8c133819909fa12dc01c8eff0142027c0398071083203940a289450a96081405a892790fa187444140b5922a02d41b983a9124e22e444e88ad113622345eb88a0924f249c5a4892c924f270c4cf819f140d02d605a8927075a24b661e8b46924f319c07c8bec8a971a3c16a85f90e8a0e9c317854b0a3a249c42088531666252a493c8d7122a0edc1e18d30922b2fc407c8c68896f0bbc34782f509263d8c3498491122a12dc7dd8059049a09140399070896f13f41ab81b90832251425b88d510ce18a443e49158cea19ec12647c394661f0a488c69511270e3c24a47458e8a08ec08544b7896e12ec449837c921b01cc102490b833224064a281528107) (q (ReplayFast.packedGroup 6 0x14fc03d844321fa09ea0bec0310022000470484f4806300440008e1509020b7451c818b029202c44838e09112205f4345895106fe06547378121006a044c0cd84cb2492147484a807d03461674018848f0eee1cec3f587a10aba41cc2a641a384be47420cac001002222440a4817d0902062c16e81950336492428984c7025a255479a84148337328c5c5419583160044448814902fa1a2c4a8837f0d32120416e84d5096a06542899248832b0044000818b029238540588e09112201dc0a1827b21fa18bc0ca848f0eee1fac35886af211e14844b689b0832b28ac01885211449062e0a4801111220b741f683eb04f601dc924417d85ba05464ba8e55006d008e2e680230495037e26c8a2c80970f1c910824a804f009c40880df1ada0ed46b140418ac20102013c04b004d05260088907112219120a2c6410c9209ea025c04b1ad20edc6af40df87820ebc6c240d387ea0df203fc0130726009c6ce8d7319b60dcc1fd86c30e9500c651588a7072a26a200bc03103160652008c0010022236c0e986c70d2a0b543478693241202c400b918d057200b47f387b901260dfc1b6836b049e36c40a88fc1052e051421b807500f2110c0a4805b09920a0c076824302fa25141ab80d301be266403f8bf517a2197c14640df86ae037c32f87df0c4a280a069c94506ae034c41489e3091e1ddc3128e69065a26f2069c0df01a6123c3bb87eb0fbe18940d140d3833601fc0698bd10a0628841cb8a1a833707cc29389a282fb13d40f2415183a61ee404987550ea505160a28fc081e7090c18640df958a35041dc8d4a8103024c134807300ee01ec02d9260808b2b2469d83c51a9d005e1ab80450d6e03cc4a28017043a193c2fe80131ab5005e000801103a6482402288db002e1adc21c80f302a22514349868f06ae06640be819b01be1d14040419f84861cac32e40df8d6e1d74134827d0502067c0e18a610ace04b406f808083870f1c208823906d6174a0cfc37306da40fc0a9419b887205444a28695113209f4216808082fb10e40a8894509e202020a8d16914c503ce000801103a6011446d80170d6e1a4c36383ed21fa03cc2fe8297023e110c22c8121023a15a2079c0010022074c90486c7008a236c00b86b7128a43f421c86870eb60d5c1cf81ad01e60544089817d03350546227824c81e743f435b89450c5e1a4c8e8824f07da10e4347869504ea105c20a836b0ab6381404089d1116629344d583308103188c3ef819e802f011435b8016803b188c3148a18802f004400081d324120d5c1c98199128a00740bc80170bfa004c10e864f1aed005e0e980ef05c6165c0a88cab04d6081c15d925904d22d1c675801703860734386870f1c7a1b247308081197a1cac55e401d800200440e992090d8e06644a28393008a150c46d835701e6052400e8151033225141c986930d2a0d5c16081fd1ef20dcc1f8823708d2054a0fec2c1012625141c984310c960e7c1be84690ca236d41248121107205f628e819f0fb5007613580ef0bfa004c372811f195e310469c805b023a044c00e8b4f18de05f485841518506442c421885702a5024e92d827c808b0044363800103a6482446d868f0d2a0d5c0a8843902921ae4161899303322514022915704d206a412280770242044c50440459326093c0e982c30eb6482446d82d50d8e0d5c07783ed21fa096c8a2862f021a081437d82450cea048408e81130336147429b849d008a252c29740459a0e35246a38c6b19860be45f980930512011420e8e4880db17f4009806c835313d485e853715d235420cfc6230bad05e60bc819f1459054600881d30d720b0c4c9881d050617e48858254828b0a5c03c8443028a146a008c0110d6e05440d481d70f4d06a60a880ff0ff1069e1f685770099054643a81d705de1a4c08187d0823f093414e824881e70fd492f40118022075c079894502a2047c0d341518d7205440d3c8ff002105461f6810f8af621aa07fc3ed0af60132008c01105de1a4c0798357021e23240cc894501fe099c6608151023f10e408f41518726017c0cf8cab168e34dc0a88cea833f0e041c28a1081ff03fc322417987060e144ff410f80220bbc34980f306ae2514087810310ca099c0c387a702f1061e482862113f1043e087880c82f3119402f8dab195a35245a58cef02a309c47dc410f81fe21d2008c2ef0d2603cc00888c9128a043c21c80ff023f289c3f0410f85de1a4c00888c90c89004600082f5023e0484177869306ae0b8c1038945021e15f4081886504ce1e9c232805f002202766d5883e802331a46568b4b19de2b04008801704e20272087c00101e60bbc349894506ae066408780ff1019043e27a82f5023e04841c9846502a612cc1d384650bfa061c6ab888082071e2c1b6804c81ff0fb402640f3800202fc90481d70123010c32240839106214c4429009108101a6315886280cf18943118a108003020c00080391dfe028403387bd08b6074c0eb86b700d20e4c41784390e5101a620c887480cf020c00086e300720284033856900ea01c403481d708fa069c0e9809081d718b4501406985de374c34a868f092a0dac0ae91c90a81019e000803900e2019c3de80030482075c8dc8eff0dc601a404140cd876e0ec469a406988b605140cc806900521adc40d883118de2d3c0a88c4080d3) (ReplayFast.packedGroup 6 0x1a4c34a80070b2e0044103864b0c9a3e8c033819707ea01f489981cf07261d6c13040678c0e0d5c07480c109f6136c17c82ed00ce1af41f6877b0fa6156c0578029104e3542033c35709f6136c1c99133128a33f46358cc319e22fcc3e780f900d1001e37691930d4a0044000869502ce039400080110d4a1a540b3806702160e9c05a8cd705561c940b88209000d05c635e83ed0ac21dea003c0b5074e1a543528e170ac20f442ab8ee3000e134a0b3cf650a5a0dcc702853480cf004400080e500ce00442fb80011c2e1a4c34a86a5074e02d43a2804f02ce43f43ab90fd1019059e0cc839302ce155490f860a82cf0d5c48040678bee1a543528011000216c4033871d0a5a3812033c06701cb02ec27883a080cf1a543528e172392019c072855709a503968f2818901ca05ac03b87fd00ae098445d40678726066434a83570d4a44cc21e83f70c9a3e8c2b0855709a647940b58eff12010046000801105ba3a246e988db1fe61cc42bd806721fa1ae44098611219a0fc44ba81670d56004416e80011d123fcc18e88db0e6215ec033861102be109c1b984ff0995059e1b985f902161c1c2e684f921b2242471d823106ba0c320afc14109060fd428c414581f2309a076cc2501f23262018c017007200c2033c01105ba00047f988db0e62019c35c8145050a03b41f6866f0ce21054029919681db004400082dd11b61cc47448dd303ae3fcc27f80670d72190c1c980ed237200e42338213030503b600882dd00023fcc74484e509fe385419f85bd02be0b1a033c6690d71004607686b900220004033816711b6264c27586fa82cf000435c800f002203b4033919a82c302540b040678af6019c30888db0df60dcc93440ed8d72004400085fb01da466c033d0fd021e204c1fa806681db17e4076406784c201cc03b805d00cd054e0e98756827f1fcc539407f80e61c52033c14b02da47cc0b5401f80ce00745324011800200441b9801f06d6033403f866f082101fe1b586d50821007e000801106e60dac1bb91e1003e04fc44c8993128a22641ba836b08820d5c007819902f234cc675807f074e0cac32c8f1300ba0a8469a8b471a020ffc1378912827f451443580ed83a6498c3b6401f800200441b591e106ea0dcc1ab801f0c9e25141d3807f81da06a200fc01106d6007c0eb878a803f000400f926300220dcc1bb804c803f007c008902700fe074c1aa407f803e0004008836b23c2409c1ba844108ca066427f84e506aa012c04a84010dc601fc22582ed0b75007e00885b10bf900460008011003e1ae4334866f0ef6104409f91712335052669f8d49076e354a0a1cc6f06ce342a09fc371009a074c23581bf1fd503366ba80fe803f000467e80110d72264c1f6836d23c20fac1ab8945027e1bdc05d816d03323304506801f0cd20e1469c80cd1a6104fe000836d23c2251435c835709fe139400781991a6e34fc1d683b10cd219bc6a640ed8a26146422186f0802f01cc03a86568023004400080171fe61bdc34a869301da212c1be40ed8002005c00886b91fe61a4c931869501761bdc334837d072638344e28671202203b412581250556081432388be820b212c04540ed812a048c0b74017802e074c35c89931a121db200bc00101da0d5c0828017062a003c0c18393104604766dd8026802f0c5433585fb09ca0e4c0cc80d1007201d400b4105820a0472096c2a1059d047600080ed062a11940c180270f9a0e4c01c81d71f3a4062082c00101da0c5400884e508ca060c082824100720bbc03990190d2a1a4c13081cf06f904161ab80f3928a0412076c00101da074c7ca84fe81db03b435c800109fe13f406091e108fa0bc40798371107a37fc34784d30656064c02e81bd02dd03b635c80110af2451432380ec81e70624072813f02dd03b600089450bf20d5c27f8a33001e03047ca85cf03320d1c00180ed01ea249a018c03105561ba2018c6570dd61c52008c0010022270405d86f706da10f4018808b08ce38ec01a812e806300041b691e109ea00040088ff30d1e02ec93186f706da0de421e835703321d34018815301db3fa471d816e80630254091811b02ce143c26940118022000467e899306da3f9c0e991e109fe1f4c3ee8198802300041b691e100220bbc0eb8975006213dc355808b111219042324031800200444ba82ef03ae0db48f086a509fe00c4337808b833203441208026806310f432b864f00ee0fd40728e7109950046000868f00221c2c1b691e1087a0d5c86c8183002f005c23284670cd60284411401781a2009c37180f2802300041b691e109f21a3c000836d23c20de43b84001802222440a4818b00020dac01b400183160524008800105ba00c408e8017249203b424185130116044c09690fd120e22448e3412d9ede44f419e4113806a06d4096408b8062062c00882dd002e49242418798802f000400882dd031600c408e81490d6e3854483889101de081c03b807902e2328c0d68e6d02861c6413d90fd0af6105420b82970ac21cbc1b785970b56170c00b811302fa022c31d8301077634641b38c828117368c6968cdf1b1e309414484a3011505f64388e74823b13c47b2819b249100c60c581490022000470a8dd31c12224416e8031032a01dc651814302fa09ec00b8dc5023a42f4574863a832b0b7492484830a26))))) (q (q (q (ReplayFast.packedGroup 6 0x47d59135000e1e442bd919a8047298420a40078096000470e8fab05ba039405386b7000e1cc487e83ed0c8619bc20a816300a601d2003c00100963eac05380e50d6e0b7403480250046001a034c0010096029c07286b721fa190c0808069090614fc7de4101814e039408090fd0c8600041f680ef0d6e3eac22a90bd0c0e0bdc1fc820705c614dc57484f50756365c6c4842507be1ce41924101800203947d58e1d08aa031207ec25d02b503e624183eb0a32144c4bb81631e3e1052025c0011f5603e402581d7233503e60008fab01fe0392053c0011f56029c00a40f58c3a28d2079d16d1e9605aa076ca1d14620e5c4f140e982f2087a072c0011f5644d432240d3948228b48008a56819b290c51884d714b103062ec8a58816b18b43138a18814f44d4000400787d6120c0038512811713f422b40898cde1052041c5ad067d013e027820f07ea1c5c321853e80ff04343094075899a0cfa036c48301a501a61a98aa480cf45b4162851480bb0fd4112404f8af6108a025cf470001005e14b8017086e194a022c3ed1f7a412c01cc443052d00c61f58036805739e46d9824f026208b2013c9f90c6e27da012cde7028e008e03b8263110d00861318019867a221c1ae401590e21aea008c373021d001e78f85c88003004435b800700320b746e98e1500023fcc18e80112382075c46d801504f601cc01c85fd002605540124015804e008400080191c2a374c2bd82dd1fe600448e081d711b63a2400385fd081a004c00a90fd004600e411e91b90285008e6e981d707260b74142824b0e0a008a010c021004d00a61b08363151e316c1d98c58804f006470a82dd00023fcc18e80112382374c0eb88db1d12001c2fe840d00261aac27d84db002a39546b9883721fa0402010c01905ba000470a8dd30af6001c7f9831d002247040eb88db1d1217f42068013002a43f41c9802110fa1d441b18c7a8047236c38a82cf00ea029c1e7804a8043120434b81551b76008401184c3096215a2011c393004e12d435680ec8043051464d4019800e0084327800106ae00442a18945043a01b490181d70dee0bd417780190d2a1a3c0148357128a099c04181831982008c27384fb1aa900a60eb8cb105ea1bdc0a687690fa61d6411c8ac902c605946648c4318e205cc0848708804725141ab818304ce330404184e71aaa008c63887e91bb2158c1b58044804703e40848bf915923bfc01440218002008400380230d560bbc0eb88db1caa25d40668874805347940c4816a8047000401082ef03ae3fcc46d8861002a43f443a4021800e004400080230042498c05d89c10362022407f816f05a6017404a807e804300040038693005200841fa81d30d7a0bb40eb80230ed617f4899801510961a340b090352292092a014c0011f2a008c003869306ae00a43c5810309b613ec3f3836d0c220a5c3e98183086e03ca014c0070032001c2fe402380021a3c34a801102ce00844e080110d2a1a3c0038693003217f43c5836b10b20e8c2ab8a5480430bb40e9816d0d7a37fc02e80710295006608f8355121a00e200ac031000f00440008007002a0b747448e1511b63fcc1ac80e92382006413d807309f600e421a80af10f9006600380110002005474482dd1fe60d6470a91c102be03a427d8025015e00e46dd8018802b000400a82f10182001c7f980e906ae008c010837509b613ec2dd85bf05f2019a010c001128a005401082f10182001c1ac8ff301d20d5c0cc84db09f605240148dbb01f9008e2bc8001002a0bc4060800705de3fcc011837507a6136c27d80e4804715e40108001002a0bc4060800711b60bbc1ac8ff30046000c2e6864d04c2066427d81cf0239008e2bc8021002a0bbc1ac88db0056008c8a48199039e208a011c24b004640d40e7808a8057000400a82f101823fcc00384fa8043000400a82f10182001c1778ff301d20d5c120823509b613ec17c8357128a03f4428401586ae004400380010d2a013c01586f724c602ec4e081b102de05a480881250252000c11e80950332197489881a7030a0dcc1b587fd128a052c28985550286005401085e304a233ac1e18cee8057001c074804f016a0bd40eb80690836066426d84fb005200ac072c23d0dc60392034c0b505ea075c363804f0d2a001c93491310556000c15f87fd258e2e0c2898068816b001c074804f0d26004400080c105da02d41b583a50f7e066426d84fb06aa00a481381f71f4603940cf80ae816b49ac027926922620aac05a80010caa4064176803901824064126812d02a60f4205ac04f24d244c415582ed0002030400386930022192c7d180b481cb0d5c18640b59f3a03a40cc84db09f600a405787d3007202848a481cf004d00a61ab80291062354a027c007000200440278089817627040d88088809f1a4c3478357000e0004074804f06d616e42d891e109b613ec17c925300cf0d5c4a289b70c6626e2027c00701d217dc349868f06ae004400080670d8e0bd41208235009e0afc80c80b50086136c27d82f9112d02d602e816f0aca159c082406980022514074819906ae00440a581690ace03d42a44067800e03a42fb86930d1e0d5c00080c109f6019c2e9823b128a03f40124067800e000406084fb09b603a41ab85b305f2019c80c894510a200e407e40678b660bb400080c10bee) (ReplayFast.packedGroup 6 0x64c5018969148a09ec5d987a100ea22a417f854f0efa1dfc28e8ae90f563ef4237811a80eb0b0c13590bd09ea03bc103814d00ae08cc7f580751ae6000c1b68231039e1dea066d0bd14b227dc52184bd1bd21fd439d87a1019900d607782070b2e1a9c0fc85f921ce00d414085790c8e19242e7807d06d6037433f8ccf1a26300418782891e4645b4622424d9456278c50e90bd09ea148c34e80f5146217641cb861d0c5228d44ff8225114e0684124cffd068a4754122c2df1f35089602b823304ca362a07ac1f701e907c635c81f122ba07dc112822d8c56248a112c209087618ac0c9891a841318ac49541f78d4e07e413841f1809e07ae315891683c70fb46ba41cb83ee07163d087ef02f9033652180cd02f906be23886a120dd064e271869b072e148c6fc41918eee1cec3f587a102fb148c4d38e7c82eb1df43bf87ab023505661b5830a824715ec514923306e600e2090c3ef0099046e2c382e50fa9035e28e908a801b072c0e482e520de11d400680d6812f138c23885231c3d019e4be90d712c5013e02786b7009e082400e404f82461ae4161809702fa013c0ba905b00ce00040c885370236253c0ac84570716105c208812104ee19d412641918002101c21c86c50716328c78f8316809f025c0918067003a203c82d847d0162064416f804f01f906464628ae90c52282c4508a07138606842f7409d813a29743ec89fa82fb048c04b857903f21a9c35c82c30bf211f42e787e520b1025e02180968237187452d89f91172291452889d50342137423b813503c5025e40781230d72064408d806700020b0c0be8fdf03260b7c12e83430d9632dc04b910b0249064e3148a03141625644f089c31426281c16b81c482fb15ec1b6806b0c22231431786291406282c45089e1140e1a7426e817c83231a9c0fc85f90af2106c2e741238afa466c31f812302eb416c0ba417d834207aa0b7c47b0af605b67de904b00ca3f2c2a28193227905a62be8014824715f435381f90d7217e4550919a823b280c1cb8a12823711e4277816f0239033e4be8969044e250a048c47b10f5019e252809100ce02f46b5857d06e20db40d786b90586033c08d8fa7024601ac03441238afa05b4034411ba05e099c5be40cf8afa08b40344067812202f470680670a6e2ba435c82c304fa033c112824d08fa382c091816902360b0c451411ba2da3182067c2c304fa02f411680cf22fa096433a8d6b0cd205f43db40cf817a07c48ab8191048a3eb408d406f92d2406c4b94067812206bc05e8e0d0afa3f8c7ef847b18da01bc1428269044a019c12486b9058609f40c4836d22ae44f406742699fbe17f4161827d045a062470d8268850b499435c4091817a15f404840c1818227c2124c2490237046c18742818d4e07e42fc85ca84af000412b427b8f521cec244848f0d0a42fa138c5f91541008e0cf83ed04ee096c20a80230ac2159c06e854684df19bc87e4267888619f2131c2c922ae080212ac03b2415091e759803b01421062045c62901162a62054c45f00aa0b0405441f5a0f204dc0fa82a5139104de3548247026e00fc2354247858641e413490fd0cde11aa112c1f5048d05b66b5836d02da09dc11242518df24512125c433074e180211ec61d090d08e63538b1f0622174c06e8f02846f18a43e341ed89e207b2119c6b90cea11aa118c0770cfe0374079830e832302f406e8191061d06be05e81ae845b15ec334861106da35aa115c39f0209087e082864d0c96298403e853b00aa02a2109c6b9041313cc22b417588fa0824345838b21fa0fb40ba420988fa082c1c590fd07da40e48994205833e0e2c1f68277082d07f61ad80da83ef1cec39987a90b0e28f417384850fad07ce1f6877a835700043bd83e9018e06ac0f940c7818e40120f9cfa30a76079612d9078807300e430841e19f9a1a441f7904b1952050428b822a83bb0fbc91b41d7826a24820e1c02b20961d0c31781c283a715b475641d184ba067a086c3ef08fe42547778fbd0326073c20a805500fa04342f641cf8cde17b401f41cd84ba00620e2c56d0a3d056e1f7806b04661a44143410382060b740ad41c38fee25b20dfc0c901c246547e3812905523d2a0dec3451c3106a603b82a500fd069e70686d6834714ac367419f8af64742056c695015900be1c8802e825b04b40f0419b80f61b620ccc69d0731065e12e8f9f110e0e7c004419585a2420488d418b871e3fb20c4c36d1185039e07080e682f313bc0bc4171a0b605c20c2c9791ed104ae07084f10255060e35b860282fb0dac1b6844482f311e44494173825e45e40924171818641920b7c36b2465059e35484bf1fad05961bf8da880f30fbc825806b052e110c03c82ea82c709740e7401787de005c8254161a3d618e20afc8e10c5a22f20aac34f026a0fca0a9c1d10c3620120a4c2b70569051600091e6828715d4389412d8002077208fce2f1cca071208ec4ef1fa9042641d88e709be23aa024c88b11c2012445e41058aee494a01bc38d006d040e000925482030c6c4cc40e5939e271c26b89ca8097012c53140b5863626d2053c0010edd01d65738e9916c501a645a893880a70764177404b94ce176c4784007816a244c31289308003001c02582dd00023eac35381f9226a1cdc8e691f51c461be42418025228a0052003c04b05ba)) (q (ReplayFast.packedGroup 6 0x1ae20e4c091001a250c1a480cf037e14440cb862912b2015c252896912c605a40f38252819f003404886b9037e065c44a80cf05be0724093c23d05be049c4bc41c98a2225a411e815d84ba3e6c4a483450fee39f2067c00d047a00342888091019e250c44a81bf0d7205744b181a9039625ca0d4c3490a42075c09a85a082bb00342888091019e250c1a48895032e15f47da843309de092c882843f02ba25cc88e81351881033e4a18349112a06844b480cf04a61fbc4b1878f0c3a18a474a898b12b207744b940918122003411e4091839e00340df86b9032e024416f81271f863e6c0988141068a1f1480d897923ad02460e7800d037e1ae40cb809101e708dc07080570392246407982a91dce06a20e4c0e1139220240f186bf06da4512048c1cf001a144435c819723ae1a7418f88d303920b5c1a487ef0e7a3dcc4368131049e47fc477856d0fae11c423b88e311d202f46368090839f003435c81bf0a22073c11e82df001a0ccc0cb812712f23e6c1a2825d23ae39f40e9c9490fed073e006823d001a0ccc0df85110d72073c31487c703a6475c086831f11a6238c47481a1017214842f741d3863e234c47183492229073e00681970a2218a43e3905b001a0ccc8eb831f11a607243f7878f1d2a077447441cb821a08da0dfc1bf0c5623da0e4c22711a506fe006862b063e22f20d7c917017222320d2c5e71299065e0068f68831b29dc3bd837f07b2243a0b4cff906c61d1a08bc69b0d3a239203fc57d04ad014616f82c30d963e6c12e805106a615ec03f40e385be3e6c1a8857b032e0b040ed40db826a25ca060c0e3031a036c7ed40438186010a045cbb30d65013e2038712808f14dc5748da2801b003402380010d6e013a023c00d0182022c02382df000205a4000811702ea16943158629026e2a647e18f9b02b604c41a286fd0c1a3a0c4904047800200340b4800d0182022c023800102ea000434d85a521ee013c31481a51531011e0008175022e16940c8804721ed022e0d78001001a022c4a9857b02d106be000800d02d21ae40068001018205d487b862915321a6c04585a5034b06bc37e862b0a4200042e283490d661fbc3fa873d042a1e9409a859b037e06942748fe4837f000442288411e320b0c1c341af821a03fa045c001001a022a0c8c969064221ba0bac87f0642261a060c00d000203040fb81698c3a055e8a6898a826f210419088f6822f46bc43440c180020034027c623051d003600686b7009e030400e81d101af15f45c0404f801a1adc02740cd89b206ba027c3e30182035c066800d0afa013c000811701c213c400e8b8102461a5405b80db037e015c0794117870a045c238869d1bd6188c3bb898d13ae074c53441178c46291a066c04f0199035e00686b701ae0f8a07ac6231319035e2be8b81009e0034066838503f207b435381050c5e188c4eb8a47069237ac34e88f4819b188c51b40c1801a1adc0b4408d931a189c47b4047870a064a01ac50b08c5003635c80350182013c000857d019a00344a689f1008e03a408d889f034202e430e89f9021a27b429085ef137e0b7c07e40478d7200d400689f10002253406682c30182023408d889f034202e430e89f9021a27b4239852120ee17bc02386cb137d023631489e0801b013c35c8035019a0304000838501ae15b42ec861d001a25f452d869b0c52282c08d810d116244fc05c81750919003635c80c1006a033430e83850002138c314800d131625640468895034204344b985ff21e1003606b86b9006a0304066804f070a15b42ec861d09c61a6c31482c3001a046c07a82ff022e22e207ac77d0f5603d42c34117a1e20bfc08b411b858607d208bc08d021a22b207ac2c3038e0b941748feb04fa0a0c247824f008e1ddc3c08e690e0621b452488b90bca2272006c27b0fde1e84070849d01de15f417b83931032205c00685870f5a1dfc8788a07211614744d386b2801b071c174800d05062dac5ee842f06ce2f1206bc0c1070a1ae401a80cd00ea000452c898709c618743148a671426023445b81a105fe1e0439d87030f42055c2a78fe5026214747f88a4e819b1ae401a8075018203341c2843a819b10ec104822d0bb215b407086a9000215f4271862b233623dc13d869b0fde033416f8fc7068a183435980d7123d033647e801105ae0d2483781170d65030602786b91456278c01a857d019a03d407481eb00ea28c4060869b0c3a1acc51a87f5011a1e94453854f03420f042a840f5809e1ae401a80cd145600044b189e30cb6081c0f5826b00ea28c42b685d90d3618743148a3513fe023445381a101821acc3f787f70fea1ea439e87490f4a161c1b48551038e0b940e487210bca21b44e340cd868a09cc8ea40c18a3a14848458a24811b0b0c0f2813680eb07e42fc8766806b013c00090bd006a01d41c2894d13e227a434e85810b0a15fc0e54075809e1ae401a857d01d207ac51589e3143a42f427a85230d3a01d451885d9072e0894453861d0342092451a4075809e03d201ac04f0d7207c412684f5217a0b0c01a8001019a15b403a897d13e2030451f827b08e21a741cb875f0f0a1ec46fc83d707aa12b418185a70a52023431e8b3880eb1ae402781f1049a42f403a89e9032237a203ac04f0d7207c412684f5217a0b0c01a80cd0ada00042ec861d0c52) (q (ReplayFast.packedGroup 6 0xe5c48b84d9024206c400e8039026d04fe48f8e7504461de451741378c6a0e5c327892f190e05dc1b1813e807315cc1f780650072066c8a182608243245c23881af091620343bb80171cea088200ec37318560072087c01b0d6e006c08384f308ae001a083c28f0c4e04da07ac00d01e9005600d86b70029032e35b801a816713ec05984db0196041a00bc573002d041e10e864f176d03ae47986271179006e075801b23b903ae00d89f10242043c08380eb0036061a090c01b129a043c00d800d13ea17ec4f4800f113e04840e2873b05c246244f1412181f642f2087c01b120a189c4fd4107803600344fa40f5868a1e348c540eb8ae626940c540d787de47e200ec36b0821006e00d80f514ba1444491800d14ae17ec31691711415006e00e820701ea00340878985131a478c00d801d021e03d44c680eb0d5223dc0068985040e3da407082910c5a0b7c4ac810701ad03ae47b800d130a003c44a820712d2137434e852323c6261c2f080e70342153c2438ffd0f4615cc1a2878706be05b440340e78d3a22943f98a9a8037007410380e701d6003c0878973112a006c4b181211ed2478c0d4894305be25e2090d13912e6148444a88f7040e14dc27a8621056606842438d27192615cc8f78dfa8037006c0bc8f68803725cc4b484dd003623644c3410f863e0072075c00d0b220072025c0b90095039e07a801d040e167a025cfaf03ad007607a800d003a2614460898d0bf623dc316917112b1007602580f5001a007447988bd11da003c07380eb08fe18b4470810f05be24740c2410f917a041c31088f0820f15cc09040eb9116238c05c819681cf03d4479804b001a23b400788bd0c5a23841c8806301af1884243401d8096039c0ae801d01ae1aa407582df028503ae075800f0872202a075c5fb0ae63cec846836d05be043a06bc0e7003a041c406847f0ae60114003401d81ce03d406b85fb01d61a9c00e8f3281d7039c07a80d7001e05bc075819d101503ae2fd91711e760dfc43c80eb032618b44ff418b8bf612aa0b7c1af0391035e5238007146e12f43fa846301ae20320aec04b01ce05740c584ef01f603d4147415d8096039c0ae80fb000d057623d8457072213f40d3803081cf00340738a2d23560574520919b08fe05bc16f8fc7050e19120b7c0ff0c8905760b482e708e21a7425e87f50faa118c2b586450c1e466a073c00d2356416c322816f2335012e07a804b118223dc4c68973001a261407380fb2271039e0068985001e22540d085fb1fca1e8439d80e712c61884878898b06fe3cea073c00d01f62612025c0f5001a012c47988bd11da23a4007888b1ed2039c290854f0c5a1e84470873b02ba238c05c8df682bb0e442f88f3311ce006c47740e789c61374471817911cd012e07a815d0096067c26a84e309ba06942fd80fb217a15d4073858c834b28dc0bc8a46833f1ae42fd819f22e207a20cfc5fb001e148407d819d0612202c255857300be3cec16f879121060dac29b84f51b2e36245b08403023906762fd917082fb1a6c7fe40fb8bf60b82025c00d149a012c26e924514821bcc322404b801a148407a8a6502fa22cc322919b03ee297c3e4801b148203e407f82df1f8e0d147fe86b3033a03ec3f7401b80361e24025417d801a14842a7919b0f461e7c0fb87870fd6297c3e4801b0d6629041a282732315057607a828f001a46ac2fd81370c5a45c454c40fb8e761e3c07d412787d6073a083c5f7094103e64c288b3145a0c84706887c810b1a9c2fb808481eb196c35c40d78c5e025e2b9904a80ff138c037c69b0a4612f404b87f50f0e1acc3d189a680971fd43c387a302f900760fc86dc801b012c35b800d00de012c07a807f003a3d1c01180d681eb012c35b800d0c460502025c06f0096120407a80e11fb2041c0a283a70ff63a347ed40f580de012c24086a905b6003410580f4819f1874478404b80de387405886b90096033c05f80f8819f01bc70e804b019e02c435c80f984a2076a067d1a9024d012e037807f1c3a02c400680f9009602fc0cb85db148629640b48a30809701bc70e80b105b600340d2804b2352065a025c1a511ce23ac2be80cf0212057430e804a81f301bc03f8f471c3a02c416d800d01f2388c05f819f01fa076e30e81be839f120c18b8f1f0a2503f62bd80fc833f065c2be861d0c5206fc2bd86bf033e10e450189ff02d2282a0cfc53715d2067c4508a0713fe282c0d489c2833f067c81a860119be084469641bf946a29140b48a5a81f301bc03f8e1d01621ae400681bf09f243640cb81cf01f218a40e540f988d603e433a8046839f3a0403741bf801a01bc03f8f4705b646a40e781bf11d6222c473861d02ba23c20e7c109037f187431481cb040a06fa0e5c32310cd06962ed81a4822f045c45e407f80fe01ba0e4c923123605a448b40f58c3a03d20dfc32311050696191887e832f23ac471816911cd045e1918840821320ac47581170212239c24d88d2828323cc1918884824f0b6c81940fd88a603f2048c64f012103d6441832311e103ce35391cc81230874697406f812203d403786b7001a188c8b240918d6e01be006806f0122069446040cf9116176c45b406f812206fc00686b9032e033c07982df024e08f47e18f9b026205041a2806e81e7003411e800d019e065c0e481bf01e6) (ReplayFast.packedGroup 6 0x1bc0648fd324da04948a283a70ff607bc7a580c104c61a22037c045002e27bc35c4045802600d47b4905b01c225e416f801b019201140b9803b00e624640ff89c8806b004c00b86b91b2a144405480b31a4601bc3538f330bea15c41bf85230d3a00d43938df880df004c6ca91dd015202cc74e8d2300de1442059c0170d72236400b82e1002e004c35c851123ba02a474e85d5002a02dc061858b0b121f1c224847d018e121c8ed80b2818f02a428887e700da0df444783d912ce3652061c7c71b2a148c4bf80e70f46121c3b081650f1502de8ee84c5040a121c059851d21261b1421c40b381ce3652054d1dd0a2213746ca4095871a01d631287c680a3418c714833c808b06dc08c81ff0cf1007600e87fe8073004c7b440298186480200ec82107720f146b04017802600342cc4013802e1adc00b801d001e007400b8013002a003452b850d023601a400b800d002614344fa801502362844224814d01f2459c03a805123161f2449a837b0a3a083c526401d802a005c03f800d14ae22cc4c2850d002627d400e8a1120b628b492280e9017242ec2a9401d801a005c00a80130a1a01d452f8a570342261482d8a2d248a02e400e8a4d021a422c531851d0b0500760228fe4802f005435c8017002600a401c801d051d00e601684f1036215d4054918c803b00e400a8029003a02ca014c6b90026003428684f101c2044c35a84810a6248cc00f8b810af60fb4205401780261ae404a8017051e00e400a809500261ae400e8029018d025600986b9002a003428684f101c207b482d8095003e2e040d681d1024602dc0fe40a9a416090c120823b090209f48ca89c902460cd204ac0e1019204a2022ce111bed004e00986b7002a004c022807f8aea0ae2022c013001a005452b8a410d3a148c02281f90bf207dc07a89f514c6137445a85791ffa066410081a1088e0dcc3bd88b2808b003400a8a410a1a297c4fa800d14ae148c34e84dd00fe28b40228069142211240cc8345048a462a022c00d14ae129445981a10a9e3ff43cf918b0fd607444528a62803b0e340d14013803a005435c8013005a0754022898d011602a45348a6b0ade291c51b89fb043a193c23883970d4203342c9859507c2175404a40cd872e0dfc1b580e3019902a60d1837f005a291c4fd8a3709b229a41cb86a11bf214740c487de812b038c3734045808a007406b8015002600b40ea80ef040e0bdc04a861b14890256327821d176602542c985950ad60f842ea80a901be42841cb847119661b9c1728c4e812b08745d9837f012a186c37a40e385ca32ca04ac0a9012a037e30d8a66812b17741cb90a108e237a418386310efa1ddc29484510ec61ed43f5878307ae035453984ad069a1c6a022c0150026068c1bf857301ae00b404a8a1d12d2290c3128a03008a058c4e5896106921fbc39e873b1e32123412780b912ae22a204ac015002607540d180d7005a081c17b80950c4a037c4f084d913fd037e0718f9d0baa0dfc2b9804502c6037a071c9f709b228c206fc60704d6037c26c894d137e25841a487ef0e7a1cec78c848d049e02e44ab889e81bf18d45d980ed12c6271c8ea89610fde1fc439e87b31e32047c2d44095802a007400981d501ae00b4077820705ee189406f895913c227fc5098471012a270c071925c81bf00b45d981a306fe15cc077804502c6037c4fb8a31130e274c6f5834905ae1ddc36087eb1cd2458c11740df8ae6068c0b1837f040e0bdc06f8de90eee1fac517851d0a4e032c4f689cd012a25ca06fc96313c602544e3404588de011420240d780261ae4045801c8197120c7de40a98c3627e2009c01f0196007400a86b900ae00344fa8a410f26037c05480ef040e004c35381f9046208ac5c040cb803a1ae407782070196041c5c0800d002a290434e86a703f227d406f81d1043e041406e862f1b720c3c06b83450d621fbc39d8985116628b420280b90915041e00689f51482037c009c00d14ca297c31a8a4113ea0e5c00985fd002a041c0e8864f1b4e364c2b08158820f003417b8985145a274423880948197084c00e4095872e18d42ee869d12c20d243f787f10e7a1e1c3d985251e3212b475c80d4803b007404a40c7851e02ce30d8156812b2a64312828e803b1ae404a8015005a075487b8175051e02cc00e8635098a136c27d80c70c9e36341cb8190818f06ac2b380c68167025400a80cb005a02cc0168175051e18d42b981a300f2058c2cd81910b8a40ac37e40cb802a07540618a96812b003428640298aea00a2045c4f3010b11f444940398c4a2a6200dc0c90be5005600a801b1d161adc313859e802b032c00a40178aea00e200ac01b002a005c08384f10f7603842ba8029007206c490580950d6a133c298911701ee05aa01cd05b01c213c4064812b099e0dac2c982410b1900a682d84f1005248c490581b1019100a68b8838d0482164a00bc0cb002a02140468107021e006c00a8121148e27ec5348a370d3a0e5c23884d9002e06c4003880d003a00e43ef8df909520dfc3c48f3b0f161fd4120823f0052022a01cc01d0072193c10e8c8706ce0d8c68e8d450e3245547494017948e28dc26c847114d22e942458007101a1ddc00b87830fbe42e2090c1210c4e24aa090c1210c4e246a090c627120a245c26c8397027e001c31a89050bba)))) (q (q (ReplayFast.packedGroup 6 0x1e2a027c1d9008b002c400403d8692234a01dc00b1cfd00be3f5860c8047002c50a4005804626e400288fb00760a2c017403b800a008c4dc83ef007626cc8df80968077001431588fa805f18ac4d94005804626e4002889b007626c40ad810d128a26b40d0825303ba26a2002c14d004626e40078005005e23ea01dc03d0047196c02280230075011602289b8808f188c4dc40458c4626ca01dc62711f500d631289b8803f17d420940059136015c00f803519ba19c435b83d907de26c44d780050a4226b46d687950fea089c73e81bd132900d6467805713661b2c83c81f30546118433a8357128a266401d8044803f226c02b8001058624ec3659079132a093c4a28f190d6e00143a189b1135a1fdc113400580ae26c408689af0a42011c00082c312763fac3659079038e26544a2824f04b600d416b873f0e86007c4a587350fee18bc14a90dd000a02c436f4047936607cc46780570cf619d423086cb20f2266401d894506ae0a8c022c5e7198d00be315802e803f007c73f40419df2066c130403d8d6e26e201cc62d133d00be00789b28047196c3dc8801004626dc32d802e806b3dcc78c8135049e41e444d402f8c3626e2011c02d0ae6019482583ef00f2096c7a7877a803f000450a401d80ee01c4168401b80020a8c00c82a91f31005e03d8ec28027006414f8f9880230a7c19e400d89ea0c32005c00b00260b6c8b08013001a1984005400d8016004c0a2801680170044006801305b6002c799836f123900360058013001a000400d801f016202fc027400b8022004c16d800b123a3f4c00980110d4e002c00f801d017e0b6c48e8e23000200d42b880ad0e263d5c37c8023163e0c4411c85d301ba045408886db1bce0d441cf9081059600bc85e856914c201bc51b8627122d00be10b80ea804700d42d98fc110190076008800b0ae2004c16d801d1fa2247200ec01305b6004400f80f30b6600740058001007a07ec01a86a7123a11f474086f91ef2008c6f3842123d200ba011c001007a00d401191a51e9600be05781528047136c000803505960b6c189811106190076009801105b6007c27d91a92065002e00980110af21a9c16d8001001618148ac400b8026000400b8e23003e02fc0588023001a23b4008849f1e8e1a9c16d81fb000600740ca8605001601147ab8dcf0fc627d200ecf470006000471180bf0162008c35382db001a18147ab8dcf008227d200bc01d0025004600980111c46007400780130022388c8d484db002600040088e23003a00d48d48149059613ec01e860300ea2adc694836b0bbe0efc68b40118022005c0098035005e1adc0034011802e004c01c801f000200d401780630aea017c05882db09ea42f40cb80470106163400880510122202c2ba87e700d9024629b8ae919b2084433b8d26802313d485e8083032e07241598095101605840088b411a2e344c204811c810705240414047800202c40cb8035039242f427a80c505b6162c936836f0566020c04880510cfe202c058809509ea42f40e481970566020c77c8fc104be190c29f80470a36402c18781110db60c344ae83c6812b27c44f4816913c5011e0238ae9043102461f2880a8107119404e82cb1a41018e0098017005e007c1c78001017e00d403186b700eb180c165814902823cec04885e90bbd018e00080bf007a017c16d8075036613f40dc805101060d4c7f691a5028e14dc57480af0da620ca017c013002e007c01780b1006a0b6c0008e8122e20e3430180950d6e014433f81c9032e13d485e82b300c6049c0124063871a018c87e853715d219b4693409581fe1adc0e48621037d00be00080bf0f3600bc0c184fc80eb045c084862d039501be037807509b218b448240758c5a246a037ca0309b2278201ac1d91e8d005e01a801f0162005c027c6b7004500e67a38012804700345208a2d02d2295a00fce1d0025005e009801d001a00e470e80b1017e005c0098f4700022e04011801e808b34a41148ae680730034494862714c900d600982db1c0e0076000800d003723b4191887c802f295c52f80d3148229944578776802b460c2464013802a003400b80390026166400d81b1003a13c43dd80e10aea482c12a85471d66027c038917302d609fc07b83fd02cd007600b80390026005400d800d0b32003c2cf8d95003a01d4353803505be247472a83791ae900d60d8805702d60e3453b85610a8e01840c7401d802600342cc801b001e167c8ee8e9d0c0601142ee8daf1a460dfc01a401b803a005c01c80130035007600b86b70072004c2cf80a9001a166431287c701660074064812f1d6600ec050838d08310076009801723ba167c0378d950c4a1f1c00685990ae21a9c04a8247009e149c2b0855708220dcc00e4095801a004c04a8598809f013c44740b38072005c0da801323ba00342cc803b0aca159c1c6830b01a102a600680170072004c045859880df005c01c801300de006e27880e102e2006a037c06f0d6e005a037c01300de348c74e91dd1b2a00342cc859f0c0636bc1bf85dd006b136401a406f801a005c00985990d6e011630182e0806b18d423883970d4237a46fc86310efa1ddc29484510ec61ed43f5878307ae03545398a1f0959005e00b87af0026005400b86b91ed200d40708045103e3ccc2fa85710ce6157c82d87670006) (ReplayFast.packedGroup 6 0x152066c00b136e003418c88f10002262a065c0a1011a032631380b4818f0ce48ba40c588f60062044c0570111000e001810280d71a5c1bc806a81871474060c26d003102ee314801a8123024447940b785c6026602a8623013102d60058b6681331adc05040939d1e42d203bc4d900c9015603b800100a9010e3178635013100660218001001a23a2009c0010016233c16e834302623e641a28013003246e413f82ad016a016c35b83051fc223ac47483db012502d600580130002233c7cc834505ba1adc001907911d623a444581d3105902ce7f980228163002c02440af870a0192056c2fb0d4502ae12d91ef04fd00d62908034812b097404a40a9857a0792051c0bd0dbd01d6027814f00a50196032800100e9027e027814e8137028c4db405f808a012635b8001119e0d2c04f800f009e237c03188bd013623a4054835711a61884478857303862334024805f1696199c59140a9809e000c054409b8002222c1a588eb0a42086c04d88d3128e382442a40a98002057a04fc14f000222f48b89204813701e4475806302f9014e0058680809f17ec027809b00a617ec022409b8016026c2fd86b7001a01140238005001e04e483a8dd300c60ac412781c111a5026e04f85fb0d6e003402288cd001e374c4a28357013607bc0318c68813f17ec7f38044813b15cc12e881480a71e740294099a48201e2006c2070019025e34f8ee4812b025483c4035806a06343d08fa880a307540284089812e0fbc04440938a123a0c416409180020282047c42b071e13b422b80818102008c05f8087803618a402a406580ca2532040c08f0045015602a898480fb3834011407b81b6250a031c88b034223aa030cb81108e0044406405d8016226a006c31f00190166005871e80ab002c8bf404780161f02021c00b100500fe00591ba806f1b2c11f817e806b1cec3c7809e8063002c3a7402781420b8c000800d11e500960058027004a2342013c001127a0c644c740258636263a010c1b10045006e0058834801b0c6c0024003801a000c35b80630061003600186b700c6003400d83ef228a0174065802104be39bc74d90f90ca6120c2a28fcb06760dc487e908d0cd21c52010c3ef00ba145c20a825f007d00361c6800d00061adc031801b07de451402e80cb0a2e097c0969063090600fc7e58653082a0cec737809902a22a7c36683c711bd006e1c680032335003600180451ba6162c0964003800645c433a87728007006c02383eb0d6e008402a8517006a003403e81331d9609f402b80371be602740dd80030c92129c02c810a8007006c02383eb0d6e008402a8517006a003403e81331d9609f402b80371be602740dd815b004e016402180c900ae3b2c13e804300aa1adc03e813300f206ec28e8061068a0cf434980250cc60abc4a88003201e04bc01140258d6e1a6c317866f08220dfc8b786af0fde1fd42ce873b0f4a123c012854f0696226a030c061088e10441bf916f21ba1fbc3fa859d0e761e9424780250a9e1742021c6f3008501868dd80790d3624d43a740598cd219d411a824108220abc1c590210192395465a8022804f011c1f5802100aa145c006807d0266200400dc6b702b6011c1f5802100aa145c01a800d00fa04cc02b80371be6027424e8ecb04fa1474280800105ba07647cc801b0e82130c1a28dd100f21a6c300807900ae0fe433e8663163a111c0438eb3004e208c30484d5126a296a013c02707ba364a006c3eb0042003413c8dd3001a0b0c022400d806a0fac29983e700f61adc01080570a2e01540dd800b06ba0e2c85e800c808f0fac35b8021006e00d428b805502b6096419d827504ee44f401f807d0cfa1dcc18b85330716395485e84f5008e000430086e10b6e02ac06788ec808f19f400586ab0bf2011201bc4830a3100d61f588c2804b491c4be40218a2e105466e8091007d001600580a910a224ec00289b3006a23ec02382dd1fe60084316899f07da00da010c00b127602a442882dd1fe6009447d802100e618b402c8061133d011e005803511f6011c07f8621136d011e0058035007223ea01ac00b119e053c3dc8fe703b2267c3708dd31382024c4a2835701020db415182031f8219b401a4005801624ec05488510c5623ec0578005132a0b7407e80b0800b002c023800b015a002c057889b073a26a400286b71361001600581a9000a26ba057c00b017638540578365000b0014058c61d136d02be00580ad8c52267a054c0ef0045028e00289ae80770e7c7ee40238076008a050c00b0599027e239829a813b12bc29b409780ae421482586930d163952031c1e10e61005e5d2898c8023003c03190790532075400b801d08d605ec0088575071a35d409d83730ba6180c8b840638022025c20f809d00ae0e340308d7512ea0cec04f4011801e004404b841f013a015c0308063013f463c0a54063812e107c0078011027a018c35c40118d1e025c20f8057053241e40ea801d08d601845118011029502761c681e2812f025c04e80bb05e502761c685750b2607540224097801e008c00081d901450256338830480f3002c8728079000223ba048c25904fd020e7fb882c80f3002c05a407780161c4203ac8df0016040201dc0010075004e16e801280df002c22e406d801645dc4b4406580160602031c25914c211aa028c57302c6)) (q (ReplayFast.packedGroup 6 0x23ac4a380af21fa020c31780950041004601680030066003c02a861d019a18ac48b8fb9124602bc008914500f215b434d8017003e03c4837891b08de030400c851d0262002c19388f911f6024c86e401f85b2026200bc69b08e61484878906f15721ddc194802e80230f64487808a800700cc35b800f00aa18ac00889171f7223f449180af0006246c2388de90a461ddc00587eb0f0623ec0568e7c8023002c0084015806a015c045826f082900460198009138e0094032800f00aa02bc30e80cd128a2654041808b00222274137877a802300244e3802500ca26540078055015e2514041861d019a00440618394802300244e5869d138e009407291df03423ff406a8747128a45ec015400f801e00cc00b82e300a5003e0078003002e004400a80cd0c4202d2008c00f000600cc00886b701fe03343108036802f00cc01580010016007c00b4037922e23f449181a91119005e015809f00020334310807a802b15cc02640118f5e1adc008809101fe0182007c015019a18840168017001e014c034400f801e002c04f88fb122e246c491809d01b1005e00a8007002e275c00380cd0c4200244984017800e005401680cd0c4224c452387b9000e018452e8a37002e40043bb800b0fd613044dc4033800e009a016c0070d6e009a00ac007002a00b451b8a4708e200dc01c852721fa18bc4c187ef0f1e14141ec8417082200cc0204039800e00540168a37148e00dc1bf80771bd21ddc6fe803907b2249201cc007005a291c1bf8a3700ee37a43bb87eb002a00dc7e0862f130500de1c6808b1f8215cc30b82a70152105c1308033812200ca016c19d0016007e00f805e802b15cc00a804f0b1e07640294015800e1ee40504007802a00b430d80cd0cb6001c04880fe805b188c02a801100cd00563138015016a196c024802a802b188c02a8625002a00ac00087b901ad005600a82e30111005631180550072186c06680db010a11cc005804700ba251401681a3017201e41bf8014803b083400c40139286002c60f40098026002c004803900a2097403586930c2e00741a0803700b601c4913807c806f097434986130da20b740bf86cb224a134401b82c103bd00de34980ab0d96097430b803705a1007612e806b0d26184c368861723723c2c01d805b02fe1b2c892801d006f00dc1b9913080b70fb402d406b84ba07347cd888700e646cc156866507da1852028cb81007300e47e2802a80730b8c02982e300a2033430d80968007024400580b111f600e400182e3001602340588045033a01ac47d40b18632000a046c08d012e000a054c08b0821023606480038056000c024c001001a03aa001c02b05ba464c046802b000615cc465800d0091000e046802b00061912046c02b05ba464c015808d2335020604086f30045020604081790045025e17180a080a3014402240898c4a006a033c00d00ce01fe068801a80cf00340a686290c4a015403f800f00cd01fe31480550c4a18b40448045014201fc05a40918152002c04b862713720c6c04840a9801e029603580978012025c051c00100d1026600588fa812f002403dc00d117901ae3158054804301ec03e80188013028c35b8021027a02640638337012e033405283510af60024353806a814b390c1824097812e033a04cc0a30d6e025c04c8f9b17010266051809701310086051802102d6028c04b80a501330b7404c40a5812e028c1a1827705de026201ac0650069028e00986b8812f1bfc0308075234d02560988096811f031424b404d8116013202fc00d00bd023600680b080cb138c03240198a320062045c3ef003101f61fa801880f7120c00c4029811600a2033c00111e501061f2804080870cbc011402b8112053403d802b01420234312862312b201548e98439008500ae03d8089005623dc315862d00aa256435b803100fa019c1ca80dc80cf019401884d5227213740528968805700ac4ac862900cd00ae35b807b011200c403e800b12763fd43f7873d03a2250c015804280f7033403d8c508113225404a808f01120332047c0950c3a023a04ac0a1011a1894311895900220152044c89501c20154315862911ee256435b80a9012a015c0448031128625ec00c807d01be258c051802281bf015c01a84731312037c45f893681c3003c44a408f801e0152021c019008602844a186b701c200c203dc6210c3a23dc033c05300a9010e4a185010cb618943118c51011a256402a8067002200c444a807b06921c8c4b4808f12c6010c7c983d91f8218bc04b80dc80870d243cb87950e861fd47df91f7049e1a0c02186b081bf141c3cb87950e861fd42d14067811a0284311805523a60044033808580320fbc92f407d8a3a1484291801904da25a2033c0dd0c3603342a1869f01be1bfc008894312b20d3c226837b09aa01f4042806680fb1a7c06f801112b2113430d80cd0dfe250c1a7837b0a8601f489c40df912a037c10d894281c3086c06e40df81be186c06640df8c4601548e9862512b10376005893a81b70b8c03740d581721d1a02ec31900b9034600088e0813b068444640878c5601a605a88f68027004c0688069010e013c04e406980260344034401381aa004a068c0d501a2004e006801281a303440e880cc80d3014c03440d7801a238206ac07500aa0974069c61d0199034602980cf8c3a) (q (ReplayFast.packedGroup 3 0x160008055000a004c0048086800b000c040800100da002c1938945000e0014391805c800f0c9c00180c5003a000402a8007017500060018081001646b4011800d0002382405f805911a600f400780c5011e231c26a806308da23aa007c0030102239c391888a800f022c069400588ee250c44a893b0a4e0552001c00700060034002802700ea0154314807e800b0034002862d00fd001600680a31179000e002802b00660044001832700162514016800f00aa1874066803100de00fc00a80af00ba0bfc02591150eee026c03687eb19da0302002c003064e002c4a2802d001e015430e80cd05c60004006800511c6) (ReplayFast.packedGroup 2 0xc00280010eea001c001800908fa010a004c003000a00a4003c001000a01d435c40018002001400180cb01f60112000c001014e000a002c005000e00ac0018023017a02cc1cd8066800f000c0028023017a029400589450102015417180b700da004c0188e7d0fde1cf43148f73003604c4315829300d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33685 : (runProg 6 (evenMask 217) (s33685,get4 s33685 0) p33685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h66 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33685 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4115 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u81 81),Z5717,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1931,Z7268,Z1931,Z1931⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u7 Z335 7),Z4898,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6755,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u97 Z2123 97) 121),Z7470,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z556 28),(R Z5253 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1378,Z6895,Z1378,Z1378⟩,⟨Z2295,Z7697,Z2295,Z2295⟩,Z3455⟩,⟨⟨(R u7 Z722 7),Z5404,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z7071,Z1723,Z1723⟩,⟨(R u54 Z2572 54),Z7823,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4595,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z5763,Z983,Z983⟩,⟨(R u7 Z1986 7),Z7288,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z5010 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z6795,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z7497,Z2196,Z2196⟩,(R u57 Z3032 57)⟩,⟨⟨Z587,Z5294,Z587,Z587⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6935,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 Z2404 63),Z7723,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3519⟩,⟨⟨(R u32 Z774 32),Z5464,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1791 u33 33),Z7127,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2632,Z7847,Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4782 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,(R (R Z5805 u60 60) u124 124),Z1012,Z1012⟩,⟨(R u71 Z2022 71),Z7368,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2852⟩,⟨⟨Z485,(R (R Z5086 u60 60) u124 124),Z485,Z485⟩,⟨Z1220,Z6851,Z1220,Z1220⟩,⟨Z2230,Z7599,Z2230,Z2230⟩,Z3323⟩,⟨⟨Z635,Z5336,Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),Z6988,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z7779,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),Z5533,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z7191,Z1829,Z1829⟩,Z2656,Z3805⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4852,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5857,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2072,Z7441,Z2072,Z2072⟩,Z2888⟩,⟨⟨Z529,(R (R Z5146 u60 60) u124 124),Z529,Z529⟩,⟨(R (R Z1282 u73 73) u81 81),Z6875,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2251,Z7634,Z2251,Z2251⟩,Z3385⟩,⟨⟨Z680,Z5379,Z680,Z680⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7031,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u128 Z2497 128),Z7800,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3654⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R (R Z5661 u60 60) u100 100) u124 124),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1895,Z7242,Z1895,Z1895⟩,Z2676,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4303,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,Z5734,Z971,Z971⟩,⟨(R u54 Z1943 54),Z7273,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2735⟩,⟨⟨(R u7 Z339 7),Z4917,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z6760,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7477,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u28 Z563 28),Z5260,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1385,Z6899,Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),Z7702,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u71 Z736 71),Z5412,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u33 33),Z7077,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2590,Z7827,Z2590,Z2590⟩,Z3722⟩⟩,⟨⟨⟨Z156,(R (R Z4723 u60 60) u124 124),Z156,Z156⟩,⟨(R u28 Z987 28),Z5770,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z7298,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z386,(R (R Z5027 u60 60) u124 124),Z386,Z386⟩,⟨(R u71 Z1172 71),Z6810,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z7520,Z2210,Z2210⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z595 u92 92),(R (R Z5301 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1459,Z6941,Z1459,Z1459⟩,⟨(R u63 Z2420 63),Z7728,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3546⟩,⟨⟨Z785,(R (R Z5471 u60 60) u124 124),Z785,Z785⟩,⟨Z1808,Z7153,Z1808,Z1808⟩,Z2638,Z3776⟩⟩,⟨⟨⟨Z267,Z4803,Z267,Z267⟩,⟨(R Z1020 u92 92),Z5819,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2041,Z7377,Z2041,Z2041⟩,Z2858⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5093,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1229 u96 96),Z6855,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2236,Z7604,Z2236,Z2236⟩,Z3352⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5359 u100 100),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7003,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2463,Z7787,Z2463,Z2463⟩,Z3619⟩,⟨⟨Z873,Z5556,Z873,Z873⟩,⟨Z1833,Z7197,Z1833,Z1833⟩,Z2660,Z3818⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4866 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5866 u60 60) u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z2079 u100 100),Z7456,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u128 Z2909 128)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5170 u60 60) u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1302 28),Z6880,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2260,Z7639,Z2260,Z2260⟩,Z3422⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5388 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7042,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2502 u110 110),Z7808,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3665⟩,⟨⟨Z935,(R (R (R Z5678 u60 60) u100 100) u124 124),Z935,Z935⟩,⟨Z1900,Z7247,Z1900,Z1900⟩,Z2685,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4415 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R (R Z5741 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7278,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z6784,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z7482,Z2166,Z2166⟩,(R u121 Z2961 121)⟩,⟨⟨Z573,Z5265,Z573,Z573⟩,⟨(R Z1389 u92 92),Z6909,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,Z7707,Z2339,Z2339⟩,Z3495⟩,⟨⟨(R u71 Z745 71),Z5425,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z7107,Z1755,Z1755⟩,⟨(R Z2610 u122 122),Z7831,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3737⟩⟩,⟨⟨⟨Z165,Z4748,Z165,Z165⟩,⟨Z997,(R (R Z5781 u60 60) u124 124),Z997,Z997⟩,⟨(R u71 Z2007 71),Z7304,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2826⟩,⟨⟨Z440,(R (R Z5040 u60 60) u124 124),Z440,Z440⟩,⟨Z1182,Z6816,Z1182,Z1182⟩,⟨Z2217,Z7538,Z2217,Z2217⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z599,(R (R Z5310 u60 60) u124 124),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z6945,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2434,Z7769,Z2434,Z2434⟩,Z3563⟩,⟨⟨Z797,(R (R Z5492 u60 60) u124 124),Z797,Z797⟩,⟨Z1821,Z7166,Z1821,Z1821⟩,Z2645,Z3786⟩⟩,⟨⟨⟨Z287,(R (R Z4811 u60 60) u124 124),Z287,Z287⟩,⟨Z1032,(R (R Z5833 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2049,Z7419,Z2049,Z2049⟩,(R Z2873 u127 127)⟩,⟨⟨Z503,Z5108,Z503,Z503⟩,⟨(R Z1233 u96 96),Z6860,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2240,Z7612,Z2240,Z2240⟩,Z3359⟩,⟨⟨Z654,Z5366,Z654,Z654⟩,⟨Z1590,Z7009,Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),Z7791,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3635⟩,⟨⟨Z890,(R (R Z5575 u60 60) u124 124),Z890,Z890⟩,⟨Z1837,Z7221,Z1837,Z1837⟩,Z2664,Z3825⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4876,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z6716,Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z7460,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z2913 128)⟩,⟨⟨Z547,(R (R Z5188 u60 60) u124 124),Z547,Z547⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6886,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2275,Z7656,Z2275,Z2275⟩,Z3430⟩,⟨⟨Z705,Z5394,Z705,Z705⟩,⟨(R u97 (R u65 Z1695 65) 97),Z7049,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R u121 Z2535 121),Z7812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨Z942,(R (R (R Z5691 u60 60) u100 100) u124 124),Z942,Z942⟩,⟨(R u97 Z1909 97),Z7260,(R u97 Z1909 97),(R u97 Z1909 97)⟩,(R Z2691 u60 60),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4547 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z979 28),(R (R Z5750 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7284,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z363 71),Z4962,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z6789,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z7486,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3018⟩,⟨⟨Z579,Z5277,Z579,Z579⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6916,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7715,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u33 33),Z7120,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2619,Z7842,Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4761,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1003,Z5792,Z1003,Z1003⟩,⟨(R u71 Z2016 71),Z7346,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z2839 63)⟩,⟨⟨Z459,(R (R Z5052 u60 60) u124 124),Z459,Z459⟩,⟨Z1205,Z6836,Z1205,Z1205⟩,⟨Z2223,Z7584,Z2223,Z2223⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z620,Z5323,Z620,Z620⟩,⟨Z1487,Z6983,Z1487,Z1487⟩,⟨Z2449,Z7774,Z2449,Z2449⟩,Z3586⟩,⟨⟨(R Z807 u96 96),(R (R Z5506 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1825,Z7173,Z1825,Z1825⟩,Z2649,Z3795⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4842 u100 100),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1051,(R (R Z5845 u60 60) u124 124),Z1051,Z1051⟩,⟨Z2058,Z7436,Z2058,Z2058⟩,(R Z2877 u127 127)⟩,⟨⟨Z518,(R Z5131 u100 100),Z518,Z518⟩,⟨(R u57 Z1248 57),Z6866,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z7627,Z2244,Z2244⟩,Z3376⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5371 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7024,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2487,Z7795,Z2487,Z2487⟩,Z3647⟩,⟨⟨Z908,(R Z5654 u100 100),Z908,Z908⟩,⟨Z1871,Z7237,Z1871,Z1871⟩,Z2669,Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4890,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z6739,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z7465,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2923⟩,⟨⟨(R u28 Z552 28),Z5208,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1346 28),Z6890,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2291 u124 124),Z7671,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3447⟩,⟨⟨(R u7 Z714 7),Z5399,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u97 (R u65 Z1703 65) 97),Z7060,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z7818,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,Z3708⟩,⟨⟨Z952,(R (R (R Z5703 u60 60) u100 100) u124 124),Z952,Z952⟩,⟨Z1924,Z7264,Z1924,Z1924⟩,Z2699,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4259,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u67 67),(R (R Z5723 u60 60) u124 124),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u54 Z1934 54),Z7269,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u7 Z336 7),(R (R Z4899 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6756,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u97 Z2126 97) 121),Z7471,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z558 28),(R Z5255 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1379,Z6896,Z1379,Z1379⟩,⟨Z2310,Z7698,Z2310,Z2310⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z5405,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z7073,Z1724,Z1724⟩,⟨Z2576,Z7824,Z2576,Z2576⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5764,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z7289,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z6802,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7499,Z2198,Z2198⟩,(R u57 Z3034 57)⟩,⟨⟨Z590,(R (R Z5296 u60 60) u124 124),Z590,Z590⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6937,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u63 Z2407 63),Z7725,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3521⟩,⟨⟨(R u32 Z775 32),Z5465,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u97 Z1802 97),Z7145,(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨Z2633,Z7849,Z2633,Z2633⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4792,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1015,(R (R Z5809 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u71 Z2023 71),Z7369,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2854⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z5090 u100 100),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1221,Z6852,Z1221,Z1221⟩,⟨Z2232,Z7601,Z2232,Z2232⟩,Z3326⟩,⟨⟨Z641,(R (R Z5338 u60 60) u124 124),Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),Z6990,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z7780,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z5540 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z7193,Z1830,Z1830⟩,Z2657,Z3806⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4853,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5858 u60 60) u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2076,Z7443,Z2076,Z2076⟩,(R u54 Z2890 54)⟩,⟨⟨Z538,(R (R Z5155 u60 60) u124 124),Z538,Z538⟩,⟨Z1288,Z6876,Z1288,Z1288⟩,⟨Z2253,Z7635,Z2253,Z2253⟩,Z3386⟩,⟨⟨Z683,(R (R Z5380 u60 60) u124 124),Z683,Z683⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7032,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,Z7801,Z2498,Z2498⟩,Z3656⟩,⟨⟨Z917,(R (R (R Z5670 u60 60) u100 100) u124 124),Z917,Z917⟩,⟨(R Z1897 u33 33),Z7243,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2678,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4383,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),(R (R Z5736 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1951,Z7274,Z1951,Z1951⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z340 7),(R (R Z4919 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z6762,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7479,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z5261,Z564,Z564⟩,⟨Z1386,Z6900,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z7703,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u71 Z739 71),(R (R Z5413 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u97 Z1743 97),Z7079,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2602,Z7828,Z2602,Z2602⟩,Z3729⟩⟩,⟨⟨⟨Z162,Z4733,Z162,Z162⟩,⟨(R u28 Z988 28),(R (R Z5772 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1995 7),Z7299,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u1 Z389 1),Z5032,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z6811,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z7531,Z2212,Z2212⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R Z596 u92 92),(R (R Z5305 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1461,Z6942,Z1461,Z1461⟩,⟨Z2423,Z7729,Z2423,Z2423⟩,Z3547⟩,⟨⟨Z788,Z5475,Z788,Z788⟩,⟨(R (R Z1816 u67 67) u100 100),Z7157,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2640,Z3780⟩⟩,⟨⟨⟨Z268,Z4804,Z268,Z268⟩,⟨(R Z1021 u92 92),(R (R Z5821 u60 60) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2042,Z7378,Z2042,Z2042⟩,Z2863⟩,⟨⟨(R Z492 u66 66),Z5094,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1230 u96 96),Z6856,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2237,Z7605,Z2237,Z2237⟩,Z3353⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5360 u100 100),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7004,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2472,Z7788,Z2472,Z2472⟩,Z3620⟩,⟨⟨Z884,(R (R Z5557 u60 60) u124 124),Z884,Z884⟩,⟨Z1834,Z7198,Z1834,Z1834⟩,Z2661,Z3821⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R (R Z5869 u60 60) u124 124),Z1076,Z1076⟩,⟨(R Z2081 u100 100),Z7457,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2910⟩,⟨⟨(R Z544 u67 67),(R (R Z5176 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6883,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2267 u60 60),Z7652,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3425⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5390,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1689 65) 97),Z7045,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2507,Z7809,Z2507,Z2507⟩,Z3668⟩,⟨⟨Z938,(R Z5680 u100 100),Z938,Z938⟩,⟨(R u97 Z1902 97),Z7257,(R u97 Z1902 97),(R u97 Z1902 97)⟩,(R Z2687 u60 60),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4485 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5745 u60 60) u124 124),Z976,Z976⟩,⟨(R Z1973 u118 118),Z7281,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4948,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z6785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z7483,Z2177,Z2177⟩,(R u121 Z2962 121)⟩,⟨⟨Z574,(R (R Z5266 u60 60) u124 124),Z574,Z574⟩,⟨(R Z1390 u92 92),Z6910,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7708,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3498⟩,⟨⟨(R u71 Z746 71),Z5426,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u66 66) u100 100),Z7111,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7832,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨Z166,(R (R Z4749 u60 60) u124 124),Z166,Z166⟩,⟨Z999,Z5783,Z999,Z999⟩,⟨(R u71 Z2010 71),Z7323,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2827 63)⟩,⟨⟨Z452,(R (R Z5045 u60 60) u124 124),Z452,Z452⟩,⟨(R u32 Z1193 32),Z6827,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2220,Z7551,Z2220,Z2220⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z603,Z5316,Z603,Z603⟩,⟨(R (R Z1472 u30 30) u61 61),Z6950,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2438,Z7770,Z2438,Z2438⟩,Z3564⟩,⟨⟨Z799,(R (R Z5497 u60 60) u124 124),Z799,Z799⟩,⟨Z1822,Z7167,Z1822,Z1822⟩,Z2646,Z3787⟩⟩,⟨⟨⟨Z288,(R (R Z4824 u60 60) u124 124),Z288,Z288⟩,⟨Z1044,(R (R Z5835 u60 60) u124 124),Z1044,Z1044⟩,⟨Z2052,Z7423,Z2052,Z2052⟩,Z2874⟩,⟨⟨Z514,(R (R Z5113 u60 60) u124 124),Z514,Z514⟩,⟨(R Z1234 u96 96),Z6861,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2241,Z7613,Z2241,Z2241⟩,Z3372⟩,⟨⟨Z657,Z5367,Z657,Z657⟩,⟨Z1591,Z7017,Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),Z7792,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3642⟩,⟨⟨Z901,(R (R Z5579 u60 60) u124 124),Z901,Z901⟩,⟨Z1838,Z7223,Z1838,Z1838⟩,Z2665,Z3830⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4881 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z6731,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z7461,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2914⟩,⟨⟨Z548,(R (R Z5190 u60 60) u124 124),Z548,Z548⟩,⟨(R (R Z1339 u94 94) u122 122),Z6887,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2281,Z7659,Z2281,Z2281⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R (R Z5395 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u97 (R u65 Z1698 65) 97),Z7053,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨(R u121 Z2538 121),Z7813,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3692⟩,⟨⟨Z943,(R Z5695 u100 100),Z943,Z943⟩,⟨Z1911,Z7261,Z1911,Z1911⟩,(R Z2692 u60 60),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z5753,Z980,Z980⟩,⟨Z1977,Z7285,Z1977,Z1977⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4964 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z6790,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7488,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z581,(R (R Z5283 u60 60) u124 124),Z581,Z581⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6923,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2347 u125 125),Z7716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩,⟨⟨Z754,Z5454,Z754,Z754⟩,⟨(R Z1788 u33 33),Z7121,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2620,Z7843,Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z4766 u60 60) u124 124),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1006,(R (R Z5794 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u71 Z2018 71),Z7349,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2840 63)⟩,⟨⟨Z478,(R (R Z5054 u60 60) u124 124),Z478,Z478⟩,⟨Z1209,Z6837,Z1209,Z1209⟩,⟨Z2224,Z7586,Z2224,Z2224⟩,Z3317⟩,⟨⟨Z625,(R (R Z5325 u60 60) u124 124),Z625,Z625⟩,⟨Z1490,Z6984,Z1490,Z1490⟩,⟨(R Z2450 u127 127),Z7775,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3589⟩,⟨⟨(R Z808 u96 96),(R Z5521 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1826,Z7179,Z1826,Z1826⟩,Z2651,Z3799⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4843 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1053,(R (R Z5848 u60 60) u124 124),Z1053,Z1053⟩,⟨Z2059,Z7437,Z2059,Z2059⟩,Z2878⟩,⟨⟨Z519,(R Z5134 u100 100),Z519,Z519⟩,⟨(R u121 Z1265 121),Z6867,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2246,Z7628,Z2246,Z2246⟩,Z3378⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5375,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7028,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 Z2488 128),Z7796,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3649⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R Z5655 u100 100),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1879,Z7239,Z1879,Z1879⟩,Z2670,Z3839⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4891,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z6743,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z7466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 Z2924 128)⟩,⟨⟨Z553,(R (R Z5220 u60 60) u124 124),Z553,Z553⟩,⟨(R u28 Z1347 28),Z6892,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7672,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3451⟩,⟨⟨(R u7 Z716 7),Z5400,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u97 (R u65 Z1704 65) 97),Z7061,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z7820,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,Z3710⟩,⟨⟨Z961,(R (R (R Z5705 u60 60) u100 100) u124 124),Z961,Z961⟩,⟨Z1925,Z7265,Z1925,Z1925⟩,Z2705,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4287,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u67 67) u81 81),Z5728,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u54 Z1936 54),Z7271,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z4901 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z6757,Z1129,Z1129⟩,⟨Z2145,Z7472,Z2145,Z2145⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1381,Z6897,Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),Z7700,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R (R Z5406 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z7074,Z1726,Z1726⟩,⟨(R u54 Z2579 54),Z7825,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4703 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5766 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),Z7290,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u71 Z369 71),Z5017,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z6804,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,Z7513,Z2200,Z2200⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z593 u92 92),Z5299,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u28 Z1418 28) u60 60),Z6938,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u63 Z2411 63),Z7726,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3524⟩,⟨⟨(R u32 Z777 32),Z5467,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u97 Z1803 97),Z7148,(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨Z2634,Z7850,Z2634,Z2634⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4797 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5812 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2024,Z7373,Z2024,Z2024⟩,Z2855⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z5091,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1224,Z6853,Z1224,Z1224⟩,⟨Z2233,Z7602,Z2233,Z2233⟩,Z3341⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5352 u100 100),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1553,Z6991,Z1553,Z1553⟩,⟨Z2459,Z7781,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z7194,Z1831,Z1831⟩,Z2658,Z3808⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4856,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1073 u69 69),(R (R Z5860 u60 60) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2077 u100 100),Z7453,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u54 Z2891 54)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5160,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u28 Z1290 28),Z6878,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2255,Z7636,Z2255,Z2255⟩,Z3388⟩,⟨⟨Z689,Z5382,Z689,Z689⟩,⟨(R u32 Z1614 32),Z7033,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 Z2499 128),Z7802,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3661⟩,⟨⟨Z924,(R Z5672 u100 100),Z924,Z924⟩,⟨(R u97 Z1898 97),Z7244,(R u97 Z1898 97),(R u97 Z1898 97)⟩,Z2679,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4407,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z973,Z5739,Z973,Z973⟩,⟨Z1954,Z7275,Z1954,Z1954⟩,Z2758⟩,⟨⟨(R u7 Z341 7),(R (R Z4935 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z6764,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7480,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z565 28),Z5262,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1387,Z6902,Z1387,Z1387⟩,⟨Z2334,Z7704,Z2334,Z2334⟩,Z3488⟩,⟨⟨(R u71 Z740 71),(R (R Z5415 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u97 Z1744 97),Z7080,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7829,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨Z163,Z4735,Z163,Z163⟩,⟨Z989,(R (R Z5777 u60 60) u124 124),Z989,Z989⟩,⟨(R u7 Z1996 7),Z7300,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u1 Z398 1),(R (R Z5034 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z6813,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z7534,Z2213,Z2213⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z597 u92 92),Z5307,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6943,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z7730,Z2428,Z2428⟩,Z3550⟩,⟨⟨Z791,(R (R Z5479 u60 60) u124 124),Z791,Z791⟩,⟨Z1819,Z7158,Z1819,Z1819⟩,Z2643,Z3782⟩⟩,⟨⟨⟨Z269,Z4805,Z269,Z269⟩,⟨(R Z1022 u92 92),(R (R Z5826 u60 60) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2044,Z7392,Z2044,Z2044⟩,Z2864⟩,⟨⟨Z493,Z5095,Z493,Z493⟩,⟨Z1231,Z6858,Z1231,Z1231⟩,⟨Z2238,Z7607,Z2238,Z2238⟩,Z3355⟩,⟨⟨Z652,(R (R (R Z5361 u60 60) u100 100) u124 124),Z652,Z652⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7005,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7789,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3632⟩,⟨⟨Z885,(R (R Z5564 u60 60) u124 124),Z885,Z885⟩,⟨Z1835,Z7200,Z1835,Z1835⟩,Z2662,Z3823⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4869,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z6713,Z1077,Z1077⟩,⟨(R Z2082 u100 100),Z7458,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2911⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5181 u60 60) u124 124),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1322,Z6884,Z1322,Z1322⟩,⟨Z2269,Z7654,Z2269,Z2269⟩,Z3427⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5391,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1692 65) 97),Z7046,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R u57 Z2509 57),Z7810,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨Z940,(R (R (R Z5685 u60 60) u100 100) u124 124),Z940,Z940⟩,⟨(R u97 Z1903 97),Z7258,(R u97 Z1903 97),(R u97 Z1903 97)⟩,Z2689,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4501 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,Z5747,Z977,Z977⟩,⟨(R (R Z1974 u110 110) u118 118),Z7282,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z4950 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z6786,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7484,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨Z576,Z5273,Z576,Z576⟩,⟨(R Z1391 u92 92),Z6911,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7713,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R (R Z5429 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z7117,Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),Z7834,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨Z184,Z4752,Z184,Z184⟩,⟨Z1000,(R (R Z5784 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u71 Z2012 71),Z7332,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2830 63)⟩,⟨⟨Z453,Z5047,Z453,Z453⟩,⟨(R u32 Z1197 32),Z6830,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,Z7561,Z2221,Z2221⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z609,Z5320,Z609,Z609⟩,⟨Z1484,Z6971,Z1484,Z1484⟩,⟨Z2440,Z7771,Z2440,Z2440⟩,Z3566⟩,⟨⟨Z802,(R (R Z5501 u60 60) u124 124),Z802,Z802⟩,⟨Z1823,Z7168,Z1823,Z1823⟩,Z2647,Z3789⟩⟩,⟨⟨⟨Z289,(R Z4838 u100 100),Z289,Z289⟩,⟨Z1046,Z5839,Z1046,Z1046⟩,⟨Z2053,Z7433,Z2053,Z2053⟩,(R Z2875 u127 127)⟩,⟨⟨Z515,(R Z5127 u100 100),Z515,Z515⟩,⟨Z1235,Z6864,Z1235,Z1235⟩,⟨Z2242,Z7621,Z2242,Z2242⟩,Z3373⟩,⟨⟨Z663,Z5368,Z663,Z663⟩,⟨(R Z1600 u96 96),Z7021,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2485,Z7793,Z2485,Z2485⟩,Z3644⟩,⟨⟨Z903,(R (R Z5582 u60 60) u124 124),Z903,Z903⟩,⟨Z1839,Z7227,Z1839,Z1839⟩,Z2666,Z3833⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4886,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z6732,Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z7463,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 Z2921 128)⟩,⟨⟨(R u28 Z549 28),Z5202,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6888,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7665,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),Z5397,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u97 (R u65 Z1700 65) 97),Z7057,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨(R u121 (R u97 Z2541 97) 121),Z7814,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,Z3696⟩,⟨⟨Z948,(R (R (R Z5696 u60 60) u100 100) u124 124),Z948,Z948⟩,⟨(R u97 Z1914 97),Z7262,(R u97 Z1914 97),(R u97 Z1914 97)⟩,Z2693,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z981 28),(R (R Z5759 u60 60) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),Z7286,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z4977 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z6791,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z7490,Z2189,Z2189⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z583,Z5288,Z583,Z583⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6924,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2401,Z7717,Z2401,Z2401⟩,Z3506⟩,⟨⟨Z758,Z5458,Z758,Z758⟩,⟨(R Z1789 u33 33),Z7123,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2623,Z7844,Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4780,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1008,Z5798,Z1008,Z1008⟩,⟨(R u71 Z2019 71),Z7362,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2843 63)⟩,⟨⟨Z479,(R (R Z5071 u60 60) u124 124),Z479,Z479⟩,⟨Z1212,Z6848,Z1212,Z1212⟩,⟨Z2226,Z7597,Z2226,Z2226⟩,Z3318⟩,⟨⟨Z628,Z5333,Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),Z6985,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),Z7777,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3591⟩,⟨⟨(R Z809 u96 96),(R Z5529 u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1827,Z7183,Z1827,Z1827⟩,Z2652,Z3800⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z4847 u60 60) u100 100) u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1058,(R (R Z5850 u60 60) u124 124),Z1058,Z1058⟩,⟨Z2070,Z7439,Z2070,Z2070⟩,Z2884⟩,⟨⟨Z525,(R Z5135 u100 100),Z525,Z525⟩,⟨(R u121 Z1268 121),Z6872,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,Z7629,Z2247,Z2247⟩,Z3380⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5376,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7029,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2489,Z7798,Z2489,Z2489⟩,Z3651⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5656 u100 100),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R Z1893 u33 33),Z7240,(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2672,Z3840⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4892 u60 60) u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6744,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z7467,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u28 Z554 28),(R (R Z5233 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),Z6893,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7682,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3452⟩,⟨⟨(R u7 Z719 7),(R (R Z5401 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u97 Z1706 97),Z7068,(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨Z2560,Z7821,Z2560,Z2560⟩,Z3712⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5713,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u54 Z1927 54),Z7266,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2713 u100 100) u124 124),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4299,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z5730 u60 60) u124 124),Z970,Z970⟩,⟨Z1937,Z7272,Z1937,Z1937⟩,Z2719⟩,⟨⟨(R u7 Z338 7),Z4914,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z6759,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z7473,Z2151,Z2151⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z562 28),Z5258,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1384,Z6898,Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z7701,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u71 Z733 71),(R (R Z5410 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z7075,Z1729,Z1729⟩,⟨(R Z2584 u58 58),Z7826,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R (R Z4715 u60 60) u124 124),Z141,Z141⟩,⟨Z986,Z5768,Z986,Z986⟩,⟨(R u7 Z1992 7),Z7292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z5019 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z6807,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7518,Z2207,Z2207⟩,(R u121 Z3059 121)⟩,⟨⟨Z594,Z5300,Z594,Z594⟩,⟨Z1447,Z6939,Z1447,Z1447⟩,⟨(R u63 Z2413 63),Z7727,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3545⟩,⟨⟨Z780,Z5469,Z780,Z780⟩,⟨(R u97 Z1805 97),Z7150,(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨Z2637,Z7851,Z2637,Z2637⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4799,Z247,Z247⟩,⟨(R Z1018 u92 92),(R (R Z5814 u60 60) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2030,Z7375,Z2030,Z2030⟩,Z2857⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5092,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1227,Z6854,Z1227,Z1227⟩,⟨Z2234,Z7603,Z2234,Z2234⟩,Z3351⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5356 u100 100),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u32 Z1554 32),Z7001,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2461,Z7783,Z2461,Z2461⟩,Z3614⟩,⟨⟨Z864,(R (R Z5549 u60 60) u124 124),Z864,Z864⟩,⟨Z1832,Z7195,Z1832,Z1832⟩,Z2659,Z3809⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4857 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5864 u60 60) u124 124),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z2078 u100 100),Z7454,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2897⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z5163 u60 60) u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1291 28),Z6879,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2257,Z7638,Z2257,Z2257⟩,Z3410⟩,⟨⟨(R Z699 u94 94),Z5383,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7038,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u128 Z2500 128),Z7806,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3663⟩,⟨⟨Z926,(R Z5673 u100 100),Z926,Z926⟩,⟨Z1899,Z7246,Z1899,Z1899⟩,Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4411,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,Z5740,Z974,Z974⟩,⟨Z1963,Z7277,Z1963,Z1963⟩,Z2761⟩,⟨⟨(R u7 Z342 7),Z4945,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z6782,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7481,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z566 28),Z5264,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1388 u92 92),Z6906,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2336,Z7705,Z2336,Z2336⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z5424,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u97 Z1746 97),Z7081,(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7830,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨Z164,Z4745,Z164,Z164⟩,⟨(R u28 Z990 28),Z5779,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),Z7302,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2825⟩,⟨⟨Z410,Z5038,Z410,Z410⟩,⟨Z1177,Z6814,Z1177,Z1177⟩,⟨Z2216,Z7537,Z2216,Z2216⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z598 u92 92),(R (R Z5308 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6944,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z7732,Z2431,Z2431⟩,Z3551⟩,⟨⟨Z795,(R (R Z5486 u60 60) u124 124),Z795,Z795⟩,⟨Z1820,Z7164,Z1820,Z1820⟩,Z2644,Z3784⟩⟩,⟨⟨⟨Z270,Z4810,Z270,Z270⟩,⟨Z1023,(R (R Z5830 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2047,Z7408,Z2047,Z2047⟩,(R Z2872 u127 127)⟩,⟨⟨Z499,(R (R Z5100 u60 60) u124 124),Z499,Z499⟩,⟨(R Z1232 u96 96),Z6859,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,Z7608,Z2239,Z2239⟩,Z3357⟩,⟨⟨Z653,Z5365,Z653,Z653⟩,⟨(R u63 Z1566 63),Z7007,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7790,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z887,(R (R Z5570 u60 60) u124 124),Z887,Z887⟩,⟨Z1836,Z7201,Z1836,Z1836⟩,Z2663,Z3824⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4874 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z6715,Z1079,Z1079⟩,⟨Z2083,Z7459,Z2083,Z2083⟩,(R u128 Z2912 128)⟩,⟨⟨Z546,(R (R Z5185 u60 60) u124 124),Z546,Z546⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6885,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2272,Z7655,Z2272,Z2272⟩,Z3428⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5393,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1694 65) 97),Z7048,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨(R u57 Z2518 57),Z7811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨Z941,(R Z5689 u100 100),Z941,Z941⟩,⟨Z1905,Z7259,Z1905,Z1905⟩,(R Z2690 u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4545 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z978 28),(R (R Z5748 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7283,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4952,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z6788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7485,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z577,(R (R Z5275 u60 60) u124 124),Z577,Z577⟩,⟨(R Z1392 u92 92),Z6912,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7714,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R Z5443 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z7119,Z1773,Z1773⟩,⟨Z2613,Z7837,Z2613,Z2613⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4756 u100 100),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1002,(R (R Z5786 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u71 Z2013 71),Z7336,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2836 63)⟩,⟨⟨Z456,(R (R Z5049 u60 60) u124 124),Z456,Z456⟩,⟨(R u32 Z1200 32),Z6835,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,Z7572,Z2222,Z2222⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z615,Z5321,Z615,Z615⟩,⟨Z1485,Z6981,Z1485,Z1485⟩,⟨(R Z2448 u127 127),Z7772,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3585⟩,⟨⟨(R Z805 u96 96),(R (R Z5504 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1824,Z7169,Z1824,Z1824⟩,Z2648,Z3793⟩⟩,⟨⟨⟨Z293,(R Z4840 u100 100),Z293,Z293⟩,⟨Z1049,(R (R Z5841 u60 60) u124 124),Z1049,Z1049⟩,⟨Z2055,Z7435,Z2055,Z2055⟩,(R Z2876 u127 127)⟩,⟨⟨Z517,(R Z5128 u100 100),Z517,Z517⟩,⟨(R u57 Z1242 57),Z6865,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z7622,Z2243,Z2243⟩,Z3375⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5370,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7023,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u128 Z2486 128),Z7794,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3645⟩,⟨⟨Z905,(R (R Z5584 u60 60) u124 124),Z905,Z905⟩,⟨Z1842,Z7232,Z1842,Z1842⟩,Z2667,Z3835⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4887 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z6733,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z2922 128)⟩,⟨⟨Z551,(R (R Z5206 u60 60) u124 124),Z551,Z551⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,⟨(R Z2290 u100 100),Z7668,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),Z5398,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u97 (R u65 Z1701 65) 97),Z7059,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u121 Z2544 121),Z7817,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z950,(R (R (R Z5700 u60 60) u100 100) u124 124),Z950,Z950⟩,⟨(R Z1921 u69 69),Z7263,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2696,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5762,Z982,Z982⟩,⟨(R u7 Z1984 7),Z7287,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z6793,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z7492,Z2194,Z2194⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z585,(R (R Z5290 u60 60) u124 124),Z585,Z585⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6925,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2402,Z7719,Z2402,Z2402⟩,Z3517⟩,⟨⟨(R u32 Z770 32),(R (R Z5462 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1790,Z7126,Z1790,Z1790⟩,⟨Z2629,Z7845,Z2629,Z2629⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4781,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1009,(R (R Z5800 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u71 Z2021 71),Z7367,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2848⟩,⟨⟨Z482,Z5081,Z482,Z482⟩,⟨Z1215,Z6849,Z1215,Z1215⟩,⟨Z2228,Z7598,Z2228,Z2228⟩,Z3322⟩,⟨⟨Z629,Z5334,Z629,Z629⟩,⟨(R (R Z1496 u94 94) u125 125),Z6987,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z7778,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3593⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5530 u60 60) u100 100) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1828,Z7185,Z1828,Z1828⟩,Z2655,Z3803⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4849,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1064,(R (R Z5855 u60 60) u124 124),Z1064,Z1064⟩,⟨Z2071,Z7440,Z2071,Z2071⟩,Z2885⟩,⟨⟨Z526,(R (R (R Z5136 u60 60) u100 100) u124 124),Z526,Z526⟩,⟨(R u121 Z1274 121),Z6874,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z7630,Z2249,Z2249⟩,Z3382⟩,⟨⟨Z679,Z5378,Z679,Z679⟩,⟨(R Z1605 u127 127),Z7030,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u128 Z2490 128),Z7799,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3653⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5660 u100 100),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R Z1894 u33 33),Z7241,(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z2673,Z3841⟩⟩,⟨⟨⟨Z334,(R (R Z4896 u60 60) u124 124),Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),Z6749,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z7469,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z555,(R Z5252 u100 100),Z555,Z555⟩,⟨Z1358,Z6894,Z1358,Z1358⟩,⟨(R (R Z2294 u100 100) u124 124),Z7684,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3454⟩,⟨⟨(R u7 Z720 7),Z5403,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z7069,Z1712,Z1712⟩,⟨(R u54 Z2566 54),Z7822,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3713⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5715 u60 60) u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1928,Z7267,Z1928,Z1928⟩,(R Z2715 u100 100),Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33685 ok33685)
