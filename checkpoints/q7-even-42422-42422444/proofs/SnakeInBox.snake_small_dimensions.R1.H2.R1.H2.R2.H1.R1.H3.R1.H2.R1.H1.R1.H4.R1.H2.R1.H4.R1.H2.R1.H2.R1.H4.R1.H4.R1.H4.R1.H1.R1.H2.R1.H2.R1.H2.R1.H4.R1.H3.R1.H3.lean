import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s34538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 9372062965723380514840) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 1117009263874179144) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974441) (lf 7969903248337021779988) (lf 1974441) (lf 1974441))) (node (node (lf 79791760605869320014209030) (lf 139647305891868) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745419427) (lf 954855485616783400) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 9150666049822886068324) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 7674755346455666966554) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 125351037042699) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 981884780365135916) (lf 16040452267) (lf 16040452267)) (node (lf 122060287918278) (lf 7453232278088559411208) (lf 122060287918278) (lf 122060287918278)) (node (lf 3227927) (lf 7453367408067613327408) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 954846689523761176) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 7010528436916257636364) (lf 15101321375) (lf 15101321375)) (lf 3211591))) (node (node (node (lf 1597573) (lf 83571943637016) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884652048) (lf 136347495268380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206509478091) (lf 1080992560946430024) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 7453223278585886048278) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 1144006673389568040) (lf 1663115) (lf 1663115)) (node (lf 11342766245) (lf 8855256902879259574312) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 5460866824533992112136) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040507) (lf 7969903254934091546656) (lf 1040507) (lf 1040507))) (node (node (lf 5570256915) (lf 1144030862645379156) (lf 5570256915) (lf 5570256915)) (node (lf 16174686377) (lf 136347495497772) (lf 16174686377) (lf 16174686377)) (node (lf 12691792317210304249880) (lf 7674755336560062316552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244321) (lf 8191264204709729747014) (lf 3244321) (lf 3244321))) (node (node (lf 84122774184073) (lf 8855256894083166552088) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819243169) (lf 8855464076158700388406) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401457250336) (lf 7453160227091591118868) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 1008889885857349639) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 112155286896668) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 8634058127770183745620) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735787) (lf 7969885235038023893014) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 385041) (lf 954863185621057590) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 1116985074618269736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7674512142180183867400) (lf 14295916739) (lf 14295916739)) (node (lf 140203706269886) (lf 7674638258362913259556) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5704458261) (lf 1144042957541720170) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 1117021358502264876) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 7674512144379207122956) (lf 52232909905947) (lf 52232909905947)) (lf 3309867)) (node (node (lf 50031738724379) (lf 1026904284635660312) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 139646433034298) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7010483405318030360596) (lf 15772459235) (lf 15772459235)) (lf 3440993))) (node (node (node (lf 73735) (lf 9328492572) (lf 73735) (lf 73735)) (node (lf 125355601207458) (lf 1117012562409111580) (lf 125355601207458) (lf 125355601207458)) (node (lf 7449747535) (lf 9371954915616207143002) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 7305649328194964455450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 112159514787898) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9371927866530652176424) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 6493947543058389352456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7969903258232626429990) (lf 3326217) (lf 3326217))) (node (node (lf 10256524826167014998022) (lf 1143997876691763224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 450601) (lf 1008906378532159542) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 7305604284502109274124) (lf 1826911) (lf 1826911)) (lf 3227961)) (node (node (lf 1279039888305635348) (lf 9150539907251877609496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276964839556) (lf 1144042956669141050) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909249589412) (lf 7674593213570546450452) (lf 125909249589412) (lf 125909249589412)) (lf 3309935)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 92363808899100) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039078920) (lf 1053962166686400584) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711983273) (lf 6051225692985136201750) (lf 16711983273) (lf 16711983273))) (node (node (lf 684626317392527492) (lf 92368305340456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 1053934678895329320) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434573) (lf 9372063010803357253738) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651140118577370775602) (lf 6125057710773940551712) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14026940557) (lf 136348770959432) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 1116992771199516716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059885166742) (lf 6494019600652427411464) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162395) (lf 7969903263730184568880) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346057) (lf 1053925882802307096) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070832541726) (lf 9371900852629469298742) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 17114587355) (lf 7969786150348663422988) (lf 17114587355) (lf 17114587355)) (lf 3342663))) (node (node (node (lf 1597575) (lf 83571943768088) (lf 1597575) (lf 1597575)) (node (lf 15100813471) (lf 918834384642424860) (lf 15100813471) (lf 15100813471)) (node (lf 129207314800843) (lf 8265096220299510841420) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 7453250300183650320406) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 42334217805837) (lf 9060286508) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121808009) (lf 1008898681950650408) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178579089) (lf 6272523563778688778248) (lf 132505178579089) (lf 132505178579089)) (node (lf 3113082) (lf 7305658340891777351716) (lf 3113082) (lf 3113082))) (node (node (lf 14161191059) (lf 1080983766665396314) (lf 14161191059) (lf 14161191059)) (node (lf 450611) (lf 1117004865827602476) (lf 450611) (lf 450611)) (node (lf 15101272277) (lf 7969930263337716285448) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 119307280507017) (lf 918817891968040984) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 6051225691885624573972) (lf 123710025113761) (lf 123710025113761)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1026904284635267079) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 125351037042716) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 6125039693076896153626) (lf 16175194287) (lf 16175194287))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 95668988559498) (lf 8412634124301227360296) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 6051207670890045292552) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7674728330355460833316) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 1144050654123114616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691307031) (lf 918834384642457654) (lf 3691307031) (lf 3691307031)) (node (lf 12765696389844702937114) (lf 5682272791614206427148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 1143997876692123672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 1117009263874179130) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 7674566191972782178324) (lf 1859779) (lf 1859779)) (lf 3375461))) (node (node (node (lf 1122439) (lf 9328721948) (lf 1122439) (lf 1122439)) (node (lf 125355601207428) (lf 1117015860944044060) (lf 125355601207428) (lf 125355601207428)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 8781397861293667696666) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695919) (lf 128652189450298) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 9150593959243499175976) (lf 3154468903) (lf 3154468903)) (node (lf 117112082825364) (lf 6051252706886319079432) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260685) (lf 7453277332776530870314) (lf 3260685) (lf 3260685))) (node (node (lf 100615582834835) (lf 756688305114120216) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623145) (lf 1116992771199664182) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701903) (lf 6051252709085342334988) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 1302559) (lf 9371927857734559154200) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 981896874993221704) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1958087) (lf 7453250299084138692628) (lf 1958087) (lf 1958087)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 1026913080728420380) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 1053965465221333064) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 954855489308098600) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 819747495050919976) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 738667312957390860) (lf 62127843418185) (lf 62127843418185)) (node (lf 15168323762) (lf 7453250305681208459296) (lf 15168323762) (lf 15168323762))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 119852807700524) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 7969786148149640167432) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 7969903271426765963326) (lf 3293467) (lf 3293467))) (node (node (lf 1677893641) (lf 819738698957897752) (lf 1677893641) (lf 1677893641)) (node (lf 12819292335) (lf 8855419040162426601526) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161129118) (lf 7674728317161321299980) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342667))) (node (node (node (lf 1335443) (lf 83572212318232) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 1080963973643681820) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 9150566957436944203852) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929839) (lf 7453277321781414592534) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000834017453136398098442) (lf 131950724382764) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792726454291169416) (lf 1144006672785031208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080978823360118928) (lf 5682263782215928414216) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 14093884496544902529118) (lf 7231889378995314442276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 1144030862041055276) (lf 3959840787) (lf 3959840787)) (node (lf 15101272217) (lf 6051198665889813790732) (lf 15101272217) (lf 15101272217)) (lf 3227943)) (node (node (lf 119307817394313) (lf 1026904284635545624) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161584323) (lf 112155286896698) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 7231817312605183361044) (lf 123709957996704) (lf 123709957996704)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 1053925885017407512) (lf 13221568645) (lf 13221568645)) (node (lf 3020234789) (lf 1008918473160097820) (lf 3020234789) (lf 3020234789)) (node (lf 936861435992506508) (lf 9150611997831264501844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943823) (lf 7305631313796454940698) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 1053942377691824182) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8412670153098246389800) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 7305586267904576503816) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 83566776254488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 1026920777309962294) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 6493929530858903093260) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 981871590588432522) (lf 8855355973274968883224) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1053962166686400570) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 119856096296988) (lf 22541666230281) (lf 22541666230281)) (node (lf 10846928731713944436742) (lf 1144039658134208540) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 7969759136447480545306) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 112159514787912) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 9371972902526925963304) (lf 7449468967) (lf 7449468967)) (node (lf 14564352151) (lf 6272631650169745866760) (lf 14564352151) (lf 14564352151)) (node (lf 3244303) (lf 7453367404769078444074) (lf 3244303) (lf 3244303))) (node (node (lf 100615985488019) (lf 8633832914803465977880) (lf 100615985488019) (lf 100615985488019)) (node (lf 991257) (lf 8265060179407863906358) (lf 991257) (lf 991257)) (node (lf 12913288357932668928030) (lf 7231844329804901122060) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522875)) (node (node (lf 6375612447) (lf 9150593950447406153752) (lf 6375612447) (lf 6375612447)) (node (lf 1630403) (lf 1080976068271767624) (lf 1630403) (lf 1630403)) (node (lf 16040878247) (lf 7453340371076686266388) (lf 16040878247) (lf 16040878247)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 4832198684) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 1053967664244621384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000575352874) (lf 7453205264187376533526) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 614411) (lf 1080956277062172683) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 8043600163634562908200) (lf 2751766537) (lf 2751766537)) (node (lf 101553310987325458780586000) (lf 909811795379175450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 8191210140623480274976) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1117009263874179079) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 116553870278700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 7969876220142187741192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 7674755369545411149892) (lf 3490077) (lf 3490077))) (node (node (lf 48930482233353) (lf 8043600154838469885976) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114325151) (lf 8634085132875273601078) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 8191264172823892541452) (lf 53332689952801) (lf 53332689952801)) (lf 3211601))) (node (node (node (lf 1089541) (lf 954846692946640920) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 123151745237020) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 7453367393773962166294) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 112159850864778) (lf 100060390408199) (lf 112159850864778) (lf 112159850864778)) (node (lf 58827831877675) (lf 1008898681950765096) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 6493920521460625080328) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 7969759141945038684196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946329107) (lf 1117018059967332359) (lf 1946329107) (lf 1946329107)) (node (lf 417829) (lf 1117015860944044076) (lf 417829) (lf 417829)) (node (lf 136903762026649) (lf 7010429357724455305228) (lf 136903762026649) (lf 136903762026649)) (lf 3162411)) (node (node (lf 972865490711134344) (lf 918817891968155672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235375299) (lf 125351037042746) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6051252713483388846100) (lf 7181475939) (lf 7181475939)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 1143997877296545816) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1053958868151468060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 9371999948313946046548) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 8191075029336124031002) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302667) (lf 1116992771199516683) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 9371900844932887904296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531270608053633044) (lf 5903651732698609958920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7453367402570055188518) (lf 3211529) (lf 3211529))) (node (node (lf 116558434312324) (lf 1026904284635299864) (lf 116558434312324) (lf 116558434312324)) (node (lf 104465887019158) (lf 1144014369366425654) (lf 104465887019158) (lf 104465887019158)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 1053967664244621370) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 7453223277486374420500) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387))) (node (node (node (lf 79790579942186610048679940) (lf 131950724382748) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 819747494782402600) (lf 11342766243) (lf 11342766243)) (node (lf 14966972619) (lf 9150666047623862812768) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7453340374375221149722) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 123154362794056) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9372062974519473537064) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 7674584199774221926408) (lf 14967005383) (lf 14967005383)) (node (lf 3195157) (lf 7969903260431649685546) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 819738698689380376) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 9150503894947532996662) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862875) (lf 7453223273088327909388) (lf 140202833862875) (lf 140202833862875)) (lf 3309887)) (node (node (lf 4228112407) (lf 9371972893730832941080) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1008922871206674504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 7453376399873705295892) (lf 1974501) (lf 1974501)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 92361929850908) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1144030862041055304) (lf 44535120437257) (lf 44535120437257)) (node (lf 2039977) (lf 8191264177221939052564) (lf 2039977) (lf 2039977))) (node (node (lf 92919001325701) (lf 92368305225768) (lf 92919001325701) (lf 92919001325701)) (node (lf 12282290339) (lf 981877083783659560) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7969903251635556663322) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 125353654517832) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1008906378532012076) (lf 12819226791) (lf 12819226791)) (node (lf 122060287918230) (lf 7674593206973476683784) (lf 122060287918230) (lf 122060287918230)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079))) (node (node (lf 2214797335) (lf 981868287690637336) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 8634031089679745056822) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 7453250294686092181516) (lf 140202833862863) (lf 140202833862863)) (lf 3227975))) (node (node (node (lf 1138823) (lf 83572212072472) (lf 1138823) (lf 1138823)) (node (lf 10625756950164884619280) (lf 139646432804892) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410282221763) (lf 1117021358502264904) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 7305658333195195957270) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155085) (lf 1144006672784883723) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 9150404808059149271080) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 5682227753418909384712) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007723) (lf 8191264183819008819232) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 139646433034284) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987481624) (lf 7969903241739952013320) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3277089) (lf 7969930297422576746566) (lf 3277089) (lf 3277089))) (node (node (lf 119307280507029) (lf 9150404799263056248856) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450145) (lf 9150611981338590085174) (lf 1450145) (lf 1450145)) (node (lf 1585320401054597152) (lf 7674521155976508391444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 1008889888475185176) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 116553870278684) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 9150566961834990714964) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090831) (lf 7674755344256643710998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647185) (lf 954863185889493046) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 1144006672785145896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 7969660047360073564168) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7969786163542802956324) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 1117024658043895920) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405351) (lf 1117024657037197356) (lf 3691405351) (lf 3691405351)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 50031738740763) (lf 1053925882802536472) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 1117004865827602490) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7231844334202947633172) (lf 15369789635) (lf 15369789635)) (lf 3473761))) (node (node (node (lf 188423) (lf 100064618266652) (lf 188423) (lf 188423)) (node (lf 1026913085091496068) (lf 1026943867054456860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302214727) (lf 8855464095949909688410) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713616) (lf 7453223280784909303834) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695879) (lf 116557561364538) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8412724196293774934056) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708356) (lf 7010456377123196321800) (lf 118761551708356) (lf 118761551708356)) (node (lf 3178765) (lf 8191264187117543702566) (lf 3178765) (lf 3178765))) (node (node (lf 10256632912558071889926) (lf 756688303235072024) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 450585) (lf 1026920777310076982) (lf 450585) (lf 450585)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (lf 3277113)) (node (node (lf 1279039888305635340) (lf 9371900836136794882072) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 1117024657037197370) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 7969741118750436147220) (lf 1958115) (lf 1958115)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 918826688060915740) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1080983764853276744) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 6125012669280108625942) (lf 16712081577) (lf 16712081577))) (node (node (lf 756683911430455428) (lf 92363808899083) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782949) (lf 1080956277062205480) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 9372063014101892137072) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 7453223284083444187168) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 139647037456456) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1144014369366392876) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7453250292487068925960) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8191264192615101841456) (lf 3195163) (lf 3195163))) (node (node (lf 5972893719) (lf 1080947480969183256) (lf 5972893719) (lf 5972893719)) (node (lf 11732696719070832476190) (lf 8265123229802647207990) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 7231979437793722482700) (lf 14967070879) (lf 14967070879)) (lf 3408201))) (node (node (node (lf 1204363) (lf 83572212203544) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 981884780365135900) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768067) (lf 8855392030659290234956) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 7674611229068567592982) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 9328721964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653541) (lf 1026913080728567848) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353681) (lf 6493884492663606050824) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089087) (lf 7453232293481722200100) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1144026463994478636) (lf 483379) (lf 483379)) (node (lf 16711885013) (lf 5534689831825006821388) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 88520954912905) (lf 954846689523875864) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 9371999931821271629878) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 6125012668180596998164) (lf 123709622460577) (lf 123709622460577)) (lf 3227993))) (node (node (node (lf 9463472261) (lf 1026904286984699928) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 128649974579228) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 9150593983432754987092) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 6272613645666841002010) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647215) (lf 1008906381418037302) (lf 647215) (lf 647215)) (node (lf 1053937981793255562) (lf 9150503887250951602216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7674755351953225105444) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 756688302966538264) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 954863182198292534) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 6051207673089068548108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211569)) (node (node (lf 85232590957989897477251082) (lf 7822338305145354944536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 1144030862041055290) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 7969714097152671875092) (lf 1859747) (lf 1859747)) (lf 3391845))) (node (node (node (lf 1237127) (lf 112159514787868) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1144037459110920220) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 9150666044325327929434) (lf 7449731143) (lf 7449731143)) (node (lf 16175194321) (lf 7010528444612839030810) (lf 16175194321) (lf 16175194321))) (node (node (lf 7600842271574581133446) (lf 136348502523962) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 9371954888128416448552) (lf 4228243499) (lf 4228243499)) (node (lf 118761551593620) (lf 6125039683181291503624) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293453) (lf 7969786166841337839658) (lf 3293453) (lf 3293453))) (node (node (lf 100615985504407) (lf 7822176175558769311768) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120623129) (lf 1144014369366540342) (lf 8120623129) (lf 8120623129)) (node (lf 69825498701855) (lf 6125039685380314759180) (lf 69825498701855) (lf 69825498701855)) (lf 3440955)) (node (node (lf 2214846491) (lf 8412724187497681911832) (lf 2214846491) (lf 2214846491)) (node (lf 1468213065706651654) (lf 1008918473160097864) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1958055) (lf 7969759133148945661972) (lf 1958055) (lf 1958055)) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1053934678895296540) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1080987063388209224) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 7453178242589612261398) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 1008898684568207400) (lf 106507) (lf 106507)) (node (lf 2751782921) (lf 819747495990444072) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 936825696562053132) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 8191120068630932701216) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 981901276328181844) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 125351036928044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 7453340364479616499720) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 8191264200311683235902) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 819738699897421848) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 9150566945342316298294) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 7453376395475658784780) (lf 1843297) (lf 1843297)) (lf 3457357))) (node (node (node (lf 1597587) (lf 83571943997464) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1116992771199516700) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 8412724216084984234060) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574799) (lf 7969786155846221561878) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112709673787525) (lf 136348770959404) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 918826688061177896) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 5903624711100845686792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 14093884496544902529086) (lf 7305676355290286866468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1117012562409111596) (lf 12282388643) (lf 12282388643)) (node (lf 16711884953) (lf 6124985642184786214924) (lf 16711884953) (lf 16711884953)) (lf 3260711)) (node (node (lf 720660063086346376) (lf 1053925882802421784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 116553870278714) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 7305604288900155785236) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 1080947482513244184) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 1117004865827602460) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260748) (lf 9371972926716181774420) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040943791) (lf 7453205266386399789082) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 1080963975456096310) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8634031081983163662376) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 7453160220494521352200) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7453277330577507614758) (lf 3482023) (lf 3482023))) (node (node (lf 116558434312338) (lf 83567715778584) (lf 116558434312338) (lf 116558434312338)) (node (lf 100617327796375) (lf 1053942375476838454) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 7453160222693544607756) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 119857371897994) (lf 9150503878454858579992) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311429) (lf 1117012562409111610) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 7010501419716539875348) (lf 55531981545509) (lf 55531981545509)) (lf 3539301))) (node (node (node (lf 40133852274697) (lf 123154631229468) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012546469894) (lf 1117021358502264860) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14966989007) (lf 9371972933313251541088) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 7305703371390492999706) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 9150638995239772962856) (lf 7449600047) (lf 7449600047)) (node (lf 14967054535) (lf 6493992579054663139336) (lf 14967054535) (lf 14967054535)) (node (lf 3260687) (lf 7674728333653995716650) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 8855193843688383250456) (lf 12282159251) (lf 12282159251)) (node (lf 8120508441) (lf 8412634131997808754742) (lf 8120508441) (lf 8120508441)) (node (lf 12913288357382577569822) (lf 7305631306099873546252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211583)) (node (node (lf 2080595991) (lf 9371954879332323426328) (lf 2080595991) (lf 2080595991)) (node (lf 1695943) (lf 1117004865827602504) (lf 1695943) (lf 1695943)) (node (lf 15235342503) (lf 7305793440084505690132) (lf 15235342503) (lf 15235342503)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 53328528744465) (lf 112155286667292) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385855918090) (lf 1080989262411497544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992207350703931434) (lf 6272631657866327261206) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1155211) (lf 1116985075625295912) (lf 1155211) (lf 1155211)) (node (lf 3288670217) (lf 8264961092519480180776) (lf 3288670217) (lf 3288670217)) (node (lf 101553901283135817486237712) (lf 936838890701586468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147481) (lf 7453367399271520305184) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 119852807815212) (lf 11879702697) (lf 11879702697)) (node (lf 53332287234073) (lf 7453376393276635529224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 7969930296323065118788) (lf 3522845) (lf 3522845))) (node (node (lf 5972959257) (lf 8264961083723387158552) (lf 5972959257) (lf 5972959257)) (node (lf 1144019320927797406) (lf 8855446061760190873654) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332287299617) (lf 5682272796012252938260) (lf 53332287299617) (lf 53332287299617)) (lf 3244369))) (node (node (node (lf 872488965) (lf 954846689523597323) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 128649974464540) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9371972922318135263308) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584177088541343790) (lf 7674728322658879438870) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 112159649513604) (lf 100064618414134) (lf 112159649513604) (lf 112159649513604)) (node (lf 58827831894059) (lf 1026913080728682536) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 7231790284410349322248) (lf 6107603027) (lf 6107603027)) (node (lf 17114710238) (lf 7231916400593078714404) (lf 17114710238) (lf 17114710238))) (node (node (lf 46731190509587) (lf 1117018061242564708) (lf 46731190509587) (lf 46731190509587)) (node (lf 417813) (lf 1144037459110920236) (lf 417813) (lf 417813)) (node (lf 136904298930329) (lf 7231790286609372577804) (lf 136904298930329) (lf 136904298930329)) (lf 3195179)) (node (node (lf 972865490711117960) (lf 954846689523990552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8338874188302428700867) (lf 128649974579258) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 6125039689778361270292) (lf 6778806339) (lf 6778806339)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 1143997877564981272) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130211) (lf 1080980466318344220) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 6125057707475405668378) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 8265123222106065813544) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522401300) (lf 6051225685288554807304) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227913) (lf 7674728331454972461094) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1053925882802176024) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 918834384642572342) (lf 100617260679318) (lf 100617260679318)) (node (lf 122060489179290) (lf 6493947545257412608012) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 18143888236557) (lf 8412670144302153367576) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 1117018059967332410) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 195719848296484) (lf 7674584206371291693076) (lf 195719848296484) (lf 195719848296484)) (lf 3539307))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523932) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 92362869407784) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7969849208440028119066) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 123151745351691) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 100060390408236) (lf 16040468655) (lf 16040468655)) (node (lf 14967005335) (lf 8191093033839028895752) (lf 14967005335) (lf 14967005335)) (node (lf 3227925) (lf 8191264189316566958122) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 83566776385560) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 9371864823832450269238) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195679) (lf 7674584201973245181964) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 6375596055) (lf 8855491081263790243864) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1026937269984591944) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 7674737328758622568468) (lf 2040037) (lf 2040037)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 819747494782369820) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 1008926169741606984) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081637) (lf 7969930269934786052116) (lf 16712081637) (lf 16712081637))) (node (node (lf 92919001391241) (lf 819747500218302504) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 1008898681950535720) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523156041) (lf 9372063007504822370404) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 8191264180520473935898) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 128652189450312) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1026920777309929516) (lf 16040452263) (lf 16040452263)) (node (lf 118761350283414) (lf 7969741112153366380552) (lf 118761350283414) (lf 118761350283414)) (node (lf 3293463) (lf 7453376415266868084784) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 1008889885857513496) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705583) (lf 8855392018564662329398) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 7969759128750899150860) (lf 140202833862815) (lf 140202833862815)) (lf 3260743))) (node (node (node (lf 1204359) (lf 756688309341978648) (lf 1204359) (lf 1204359)) (node (lf 10625756950164750401552) (lf 100059450884124) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206375243971) (lf 1117024657037197384) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139946) (lf 7453232285785140805654) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 24740957921293) (lf 1144006673658003496) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653543) (lf 9371765736944066543656) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353741) (lf 5903588682303826657288) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007707) (lf 6494001601647080685604) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 954875276826345516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691900403601361141784) (lf 8191264170624869285896) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293473) (lf 7969930299621600002122) (lf 3293473) (lf 3293473))) (node (node (lf 88520954929289) (lf 9371765728147973521432) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752126112) (lf 9371972910223507357750) (lf 12752126112) (lf 12752126112)) (node (lf 123710025179345) (lf 7969669061156398088212) (lf 123710025179345) (lf 123710025179345)) (lf 3473749))) (node (node (node (lf 2483134469) (lf 1008889885857349643) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 119852807815196) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 8412724220483030745172) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 7969903249436533407766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385035) (lf 981884783385329718) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 7822338313941447966760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794259) (lf 5682272789415183171592) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 7453340379872779288612) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 1117024658312331376) (lf 5704491029) (lf 5704491029)) (node (lf 4228309031) (lf 1144050653250650156) (lf 4228309031) (lf 4228309031)) (node (lf 12765696389844703002698) (lf 8191020978444014092300) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457325)) (node (node (lf 50031738707987) (lf 1080947480969412632) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 1008922871206674490) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3490145))) (node (node (node (lf 319495) (lf 100064886702108) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 1053965465221333020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713584) (lf 7969732114849716273178) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433759) (lf 123154631229498) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8634085125178692206632) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708308) (lf 7453178234893030866952) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195149) (lf 8781559997477323096102) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856673923078) (lf 6715371531134182948888) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 991287) (lf 1053942375476953142) (lf 991287) (lf 991287)) (node (lf 69825498701915) (lf 7674539165976971395084) (lf 69825498701915) (lf 69825498701915)) (lf 3309881)) (node (node (lf 1279038238836817932) (lf 8412697165899917639704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 43435608825923) (lf 1144050653250650170) (lf 43435608825923) (lf 43435608825923)) (node (lf 1859783) (lf 8781397857995132813332) (lf 1859783) (lf 1859783)) (lf 3375473)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 954855485616750620) (lf 12819095703) (lf 12819095703)) (node (lf 58829174317131) (lf 1117012562409111624) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355549839528) (lf 6272586621870053474326) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 756688309476966532) (lf 92368305455144) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 22542605918217) (lf 1116985074618040360) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 909801899774525448) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 7453232291282698944544) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1008918476045942860) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688749) (lf 4832313388) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287332425) (lf 7305703361494888349704) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 8781560002974881234992) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 1116976278525018136) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719070564040734) (lf 8412697182392592056374) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587343) (lf 7453340366678639755276) (lf 17114587343) (lf 17114587343)) (lf 3195211))) (node (node (node (lf 1335435) (lf 819738704125280280) (lf 1335435) (lf 1335435)) (node (lf 15100813465) (lf 1008906378532012060) (lf 15100813465) (lf 15100813465)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 7969759134248457289750) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 119856096297004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11342749833) (lf 1053934678895444008) (lf 11342749833) (lf 11342749833)) (node (lf 1080987069898670284) (lf 7453115184498247565320) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826975227999) (lf 7674593222366639472676) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1008922871206674476) (lf 3959873587) (lf 3959873587)) (node (lf 14564368537) (lf 5682263784414951669772) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 119307817394325) (lf 981868287690752024) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 9150666024534118629430) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 6272586620770541846548) (lf 123709958062288) (lf 123709958062288)) (lf 3277145))) (node (node (node (lf 10000343173) (lf 1026904284635267083) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 131948912115740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260804) (lf 9371954912317672259668) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735727) (lf 7010483408616565243930) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128654538793098) (lf 8043735271623384268840) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 6493929528659879837704) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7969903257133114802212) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235077) (lf 83565836730392) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 981884780365168694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 6124994649384040972300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 8265060162915189489688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 1008926169741606970) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 6125057704176870785044) (lf 15772442819) (lf 15772442819)) (lf 3424613))) (node (node (node (lf 1368199) (lf 116557292929052) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1080989262411497500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 9372063002007264231514) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 7305676349792728727578) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 136348770959418) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8855464068462118993960) (lf 7449468971) (lf 7449468971)) (node (lf 14967054547) (lf 7453205256490795139080) (lf 14967054547) (lf 14967054547)) (node (lf 3162383) (lf 7453340383171314171946) (lf 3162383) (lf 3162383))) (node (node (lf 10671562903) (lf 8264898033328603856920) (lf 10671562903) (lf 10671562903)) (node (lf 335897) (lf 7822338321638029361206) (lf 335897) (lf 335897)) (node (lf 69825364451407) (lf 6272613637970259607564) (lf 69825364451407) (lf 69825364451407)) (lf 3473723)) (node (node (lf 2214846487) (lf 8634085116382599184408) (lf 2214846487) (lf 2214846487)) (node (lf 1468216364308684806) (lf 1026932871938015304) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1630375) (lf 7453277320681902964756) (lf 1630375) (lf 1630375)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 53328528793629) (lf 1116985074618007580) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 1117015860944044104) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355992209000575549514) (lf 7969687076654419230742) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 221195) (lf 1026913083346157608) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 7527091329569755938856) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 738671711003901972) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7453277327278972731424) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1026937272601968724) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126824) (lf 136347495383084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48933972287513) (lf 7305793433487435923464) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 7674737355146901635140) (lf 3440925) (lf 3440925))) (node (node (lf 5972893717) (lf 7527091320773662916632) (lf 5972893717) (lf 5972893717)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 7674755338759085572108) (lf 53332690018385) (lf 53332690018385)) (lf 3490125))) (node (node (node (lf 1597603) (lf 83572212432920) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1144014369366392860) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 9150593979034708475980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 7453340372176197894166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79174300680324) (lf 139647305891884) (lf 79174300680324) (lf 79174300680324)) (node (lf 32438747504683) (lf 954855485617012776) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 6051198663690790535176) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 14093884496544902398014) (lf 7453250307880231714852) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 1144037459715145824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1026943867054456876) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 6272559594774731063308) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 972865490711134356) (lf 1080947480969297944) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13624729795) (lf 119852807815226) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 7453178241490100633620) (lf 123709555343520) (lf 123709555343520)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 6778331173) (lf 1008922871206674460) (lf 6778331173) (lf 6778331173)) (node (lf 112713499443340) (lf 8855491114249139077204) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485263) (lf 7674566195271317061658) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 1116992771199516679) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8855392010868080934952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 7674521149379438624776) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 954846689523630104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1080963973643714614) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 6051225687487578062860) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 119857170497674) (lf 9371864807339775852568) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182341) (lf 1144034160575987770) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542276) (lf 7231862348601457147924) (lf 195719848542276) (lf 195719848542276)) (lf 3359083))) (node (node (node (lf 40134926016521) (lf 125353654517788) (lf 40134926016521) (lf 40134926016521)) (node (lf 10846928735012479320070) (lf 1117024657037197340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040730831) (lf 9150639026026098540640) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7453277323980437848090) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 116557561364552) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150666016837537234984) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 7305649318299359805448) (lf 14967054487) (lf 14967054487)) (node (lf 3293455) (lf 7453376411968333201450) (lf 3293455) (lf 3293455))) (node (node (lf 12282224791) (lf 9150341748868272947224) (lf 12282224791) (lf 12282224791)) (node (lf 1405189058061467672) (lf 8633995060882726027318) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 15101321435) (lf 7453205258689818394636) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 4228112411) (lf 8855464059666025971736) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1144026463994478664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040648871) (lf 7453367392674450538516) (lf 16040648871) (lf 16040648871)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 116553870049308) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385788735498) (lf 1117018059967332424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 6493992586751244533782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 1116985075893731368) (lf 1269899) (lf 1269899)) (node (lf 97318121824421) (lf 8412535045109425029160) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 909820591472197674) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161176) (lf 7453376406470775062560) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 1117009263874179083) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 123151745351724) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 7674737322161552801800) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 7674755370644922777670) (lf 3178785) (lf 3178785))) (node (node (lf 5972893705) (lf 8412535036313332006936) (lf 5972893705) (lf 5972893705)) (node (lf 1564849) (lf 9150593966940080570422) (lf 1564849) (lf 1564849)) (node (lf 1585320401457315920) (lf 5903633724897170210836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 136347495383068) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 9150639015030982262860) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538449985582) (lf 7453376400973216923670) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 139275) (lf 100064886849590) (lf 139275) (lf 139275)) (node (lf 58827831861283) (lf 1053934678895558696) (lf 58827831861283) (lf 58827831861283)) (node (lf 1745107) (lf 7305577260705321746440) (lf 1745107) (lf 1745107)) (node (lf 17114710206) (lf 7305703376888051138596) (lf 17114710206) (lf 17114710206))) (node (node (lf 1946361877) (lf 1144039659006836836) (lf 1946361877) (lf 1946361877)) (node (lf 303125) (lf 1117018059967332396) (lf 303125) (lf 303125)) (node (lf 1117015867454554264) (lf 7305577262904345001996) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244331)) (node (node (lf 1269787) (lf 981868287690866712) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 131948912115770) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 6272613642368306118676) (lf 6778806307) (lf 6778806307)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 92368036757532) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 1117009263874179100) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465223) (lf 9372062998708729348180) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 6272631660065350516762) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695883) (lf 1144014369970962486) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 8634058103580927934504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307530389) (lf 6125012661583527231496) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 7453376409769309945894) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 1080947480969052184) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465886920854) (lf 954863182198407222) (lf 104465886920854) (lf 104465886920854)) (node (lf 120410617757850) (lf 7010456379322219577356) (lf 120410617757850) (lf 120410617757850)) (lf 3424567)) (node (node (lf 15944730714125) (lf 8634031073187070640152) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 1144039658134208570) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789605) (lf 7969732111551181389844) (lf 15369789605) (lf 15369789605)) (lf 3260783))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 92363808931880) (lf 11745435815) (lf 11745435815)) (node (lf 14966972615) (lf 9150639028225121796196) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 7453367395972985421850) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 123154631229512) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 918834384642424876) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 8781388844198808289288) (lf 14161600663) (lf 14161600663)) (node (lf 3162391) (lf 8781559999676346351658) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 83567715909656) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 8043735279319965663286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321423) (lf 7969732107153134878732) (lf 15101321423) (lf 15101321423)) (lf 3547567)) (node (node (lf 6375858207) (lf 9150638986443679940632) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1053958868151468104) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876137) (lf 7969885233938512265236) (lf 1876137) (lf 1876137)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 92362869375004) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 1026940568519524424) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175112361) (lf 5903651740395191353366) (lf 16175112361) (lf 16175112361))) (node (node (lf 6198790635083801870468) (lf 819747500486737960) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 1026913080728453160) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 9150666053121420951658) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 8191327230915257237530) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 136348502523976) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1080963973643681836) (lf 16040583343) (lf 16040583343)) (node (lf 122060287819926) (lf 8191102041038283653128) (lf 122060287819926) (lf 122060287819926)) (node (lf 3326231) (lf 7674755358550294872112) (lf 3326231) (lf 3326231))) (node (node (lf 1677910025) (lf 1026904284635430936) (lf 1677910025) (lf 1677910025)) (node (lf 11732412989545260630046) (lf 9150539923744552026166) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 7453277316283856453644) (lf 14967070927) (lf 14967070927)) (lf 3293511))) (node (node (node (lf 1335431) (lf 756688309610414104) (lf 1335431) (lf 1335431)) (node (lf 10805829785) (lf 100060390408220) (lf 10805829785) (lf 10805829785)) (node (lf 129207314784459) (lf 1144050653250650184) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 6494019608349008805910) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 24740957888517) (lf 100064886702124) (lf 24740957888517) (lf 24740957888517)) (node (lf 11342766217) (lf 92363809046568) (lf 11342766217) (lf 11342766217)) (node (lf 123709085556881) (lf 6051162634893771505672) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007675) (lf 7231871364596804927524) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 1053962168901124186) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 981896874993221676) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297449857048) (lf 8781559980984648679432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195173) (lf 8191327257303536304202) (lf 3195173) (lf 3195173))) (node (node (lf 119307817394327) (lf 83567716024344) (lf 119307817394327) (lf 119307817394327)) (node (lf 4765294659) (lf 8855491097756464660534) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 5903651739295679725588) (lf 123710025179297) (lf 123710025179297)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 1008889888743620632) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 123151745351708) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 8634085149367948017748) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114734831) (lf 6051252716781923729434) (lf 17114734831) (lf 17114734831))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 8265060171711282511912) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 7453367401470543560740) (lf 3195139) (lf 3195139))) (node (node (lf 5704425477) (lf 1144050653854679160) (lf 5704425477) (lf 5704425477)) (node (lf 4228309015) (lf 100060390441014) (lf 4228309015) (lf 4228309015)) (node (lf 12765696389844703002650) (lf 8781316788803793485836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522861)) (node (node (lf 85231410240267290920763402) (lf 1116976278525247512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 1053958868151468090) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925347) (lf 7453205263087864905748) (lf 1925347) (lf 1925347)) (lf 3514795))) (node (node (node (lf 581639) (lf 9060286492) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 1080987063388209180) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 9371972930014716657754) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 7453232287984164061210) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695903) (lf 125353654517818) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8855446054063609479208) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 7969687068957837836296) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244301) (lf 7305703380186586021930) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 756688304174596120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691323417) (lf 1080963973643829302) (lf 3691323417) (lf 3691323417)) (node (lf 53332690034719) (lf 7969687071156861091852) (lf 53332690034719) (lf 53332690034719)) (lf 3359035)) (node (node (lf 1279039888305586188) (lf 9150566928849641881624) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027628456416746422278) (lf 954875276826345544) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859751) (lf 6494019607249497178132) (lf 1859751) (lf 1859751)) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 1008898681950502940) (lf 14966579351) (lf 14966579351)) (node (lf 50032947060803) (lf 1026943867054456904) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 6493947550754970746902) (lf 1925227) (lf 1925227))) (node (node (lf 756688309946753158) (lf 954855489039663144) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670247) (lf 1144006672784916520) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395977) (lf 666609718919331852) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 8191102054232423186464) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1026932874555457612) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 112155286781996) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 7453277314084833198088) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7674755366246876266558) (lf 3277083) (lf 3277083))) (node (node (lf 2214797333) (lf 1143997876691894296) (lf 2214797333) (lf 2214797333)) (node (lf 96114251522628260181950494) (lf 8634058111277509328950) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587295) (lf 7453367388276404027404) (lf 17114587295) (lf 17114587295)) (lf 3244363))) (node (node (node (lf 1597579) (lf 819738704393715736) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 1026920777309929500) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 8855419052257054507084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 7305703369191469744150) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 128652189450284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653513) (lf 1116985074618155048) (lf 11879653513) (lf 11879653513)) (node (lf 1008921229322190992) (lf 5534689829625983565832) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 8191102056431446442020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 1117015860944044039) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 1117009263874179116) (lf 3959840803) (lf 3959840803)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 119307280490633) (lf 1008889885857628184) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 9372062982216054931510) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 7010456383720266088468) (lf 123709958062240) (lf 123709958062240)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 1026904287253135384) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 136347495497756) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 8855464092651374805076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 7231844337501482516506) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187979) (lf 1053942377423388726) (lf 1187979) (lf 1187979)) (node (lf 128654337392778) (lf 8265096200508301541416) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 7231799291609604079624) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 819738698689249304) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642841255) (lf 1008906378532044854) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 6272568601973985820684) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 86871821664394) (lf 8412634115505134338072) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377247941) (lf 1026940568519524410) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 6272631656766815633428) (lf 15772442787) (lf 15772442787)) (lf 3457381))) (node (node (node (lf 1630343) (lf 116557561364508) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 1117018059967332380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027448523) (lf 8855464099248444571744) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 7453250302382673575962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 112155286896647) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 9150611973642008690728) (lf 4228243495) (lf 4228243495)) (node (lf 14564352199) (lf 6125057697579801018376) (lf 14564352199) (lf 14564352199)) (node (lf 3211535) (lf 8781505956480817807402) (lf 3211535) (lf 3211535))) (node (node (lf 12282175639) (lf 8412471985918548705304) (lf 12282175639) (lf 12282175639)) (node (lf 991273) (lf 8043699250522946633782) (lf 991273) (lf 991273)) (node (lf 12913153249393756454942) (lf 7010483400919983849484) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506491)) (node (node (lf 4228128799) (lf 8855446045267516456984) (lf 4228128799) (lf 4228128799)) (node (lf 1468216364241534982) (lf 1053954470104891464) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16040878279) (lf 7969786154746709934100) (lf 16040878279) (lf 16040878279)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 1144006672784883740) (lf 53328528793625) (lf 53328528793625)) (node (lf 99739700883462732043010058) (lf 1144037459110920264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992209000575549482) (lf 7305631311597431685142) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 352267) (lf 1053934681110429736) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 7822239234749645635624) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192721) (lf 693636814241742870) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800631) (lf 7453340377673756033056) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 1053958870366240852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 139646432919596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473693) (lf 7969885260326791331908) (lf 3473693) (lf 3473693))) (node (node (lf 2214797321) (lf 7822239225953552613400) (lf 2214797321) (lf 2214797321)) (node (lf 17114325167) (lf 8412724203990356328502) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 7969903243938975268876) (lf 53332690018337) (lf 53332690018337)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 954846689523597319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 4832313372) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 7305793441184017317910) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918813498284261508) (lf 100064886734902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32438613270563) (lf 981877083783888936) (lf 32438613270563) (lf 32438613270563)) (node (lf 1080987069898653840) (lf 6124985639985762959368) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 14093884496544365527102) (lf 7674611236765148987428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1220629) (lf 1080989264223535204) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 1080987063388209196) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622493337) (lf 6493920523659648335884) (lf 123709622493337) (lf 123709622493337)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 1116976278525132824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 123151745351738) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 13221601413) (lf 13221601413)) (node (lf 6778363941) (lf 1026937269984591900) (lf 6778363941) (lf 6778363941)) (node (lf 114362968211596) (lf 9150639019429028773972) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 7969714100451206758426) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 9150539916047970631720) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 7969669054559328321544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178761) (lf 7453340380972290916390) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 1008889885857382424) (lf 116558232961156) (lf 116558232961156)) (node (lf 104465887019174) (lf 1116992771199549494) (lf 104465887019174) (lf 104465887019174)) (node (lf 122060489244874) (lf 6125012663782550487052) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 981871590588432522) (lf 8043735262827291246616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839618) (lf 1117015860944044090) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 195719848542244) (lf 7305649324896429572116) (lf 195719848542244) (lf 195719848542244)) (lf 3441003))) (node (node (node (lf 40134926082057) (lf 128652189450268) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 1144050653250650140) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893198023) (lf 9371999954911015813216) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7969786158045244817434) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 119856096297032) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 9372026945722454507560) (lf 11879702695) (lf 11879702695)) (node (lf 14564253847) (lf 7453223270889304653832) (lf 14564253847) (lf 14564253847)) (node (lf 3326223) (lf 7674755355251759988778) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 9371702677753190219800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 8855355989767643299894) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 7231862344203410636812) (lf 123710025195727) (lf 123710025195727)) (lf 3277119)) (node (node (lf 6375596059) (lf 9150611964845915668504) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 981901273039798344) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051930790) (lf 7674728321559367811092) (lf 130857051930790) (lf 130857051930790)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 100064886702087) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 125351036813340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416455883) (lf 1144039658134208584) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 7231862349700968775702) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 1144006672784883719) (lf 1400971) (lf 1400971)) (node (lf 92919941079177) (lf 8633895973994342301736) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298454544) (lf 972891876976427088) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040024) (lf 7674755349754201849888) (lf 2040024) (lf 2040024))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 11879653521) (lf 131948912115756) (lf 11879653521) (lf 11879653521)) (node (lf 66526426767385) (lf 7969885227341442498568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211553) (lf 7969903275824812474438) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929301) (lf 8633895965198249279512) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564833) (lf 8634103147273783115830) (lf 1564833) (lf 1564833)) (node (lf 1585320401457315872) (lf 7305586274501646270484) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 981868290979348504) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 139646432919580) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 9150666036628746534988) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 7674737329858134196246) (lf 16175194347) (lf 16175194347))) (node (node (lf 253969) (lf 918834388870463542) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 1080956277062434856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7453151213295266594824) (lf 14698586323) (lf 14698586323)) (node (lf 17114579134) (lf 7453277329477995986980) (lf 17114579134) (lf 17114579134))) (node (node (lf 46731190542357) (lf 1117021359777448042) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328146415636) (lf 1144039658134208556) (lf 169328146415636) (lf 169328146415636)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 32437673631771) (lf 1008889885857742872) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 136347495497786) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 6493974571253223391252) (lf 1876195) (lf 1876195)) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 92368305192988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92370051022980) (lf 1144030862041055260) (lf 92370051022980) (lf 92370051022980)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 6493992588950267789338) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 9328721978) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 9150566937645734903848) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 6272586614173472079880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 7674755353052736733222) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1116976278524887064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855784546461073558) (lf 981884780365283382) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999919527894007962) (lf 7231817308207136849932) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178809)) (node (node (lf 18143888187405) (lf 8855392002071987912728) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 1117021358502264890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7453232284685629177876) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 139647037456412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282306727) (lf 918826688060948520) (lf 12282306727) (lf 12282306727)) (node (lf 16040714439) (lf 9371999957110039068772) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 7453376403172240179226) (lf 1007699) (lf 1007699))) (node (node (lf 5436088337) (lf 125351037042695) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 954863182198259756) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 6494001586253917896712) (lf 14966907031) (lf 14966907031)) (node (lf 3211543) (lf 7453340386469849055280) (lf 3211543) (lf 3211543))) (node (node (lf 1677910037) (lf 918817891967926296) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 8265096208204882935862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 7453232280287582666764) (lf 17114603743) (lf 17114603743)) (lf 3162439)) (node (node (lf 10805829787) (lf 9150666008041444212760) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 1080980466318344264) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040049) (lf 7674755343157132083220) (lf 2040049) (lf 2040049)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p34538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc2b94783819a3ffc0b046f1819a1bb437888010fea1b5c3c18ff900f5430e29483d8a183041c85f4435814210d285fc06d05ee03aa85ec0812082088a85bc1f5012a42da85dc3451f8542e61a58fd4a16f047c85ac34b207942ce1628011038d42c601d80aea15f164c2b850ada07e1cf2855c29106323de47e143e988b601841d583e8a15301841f4c3fd07d1429685280cca14f1e5c24d4fcb9f960332852c6f1207e01f237bc6f70199428e030818102c14286308841ca13f40fc3cd509d80c21b2a84dc6ed019942667e2826ea12f061c7ea509580c20a3401f8078a1270ddc1c35091a07e1d32847c18101ee0a441718fd4a11b07a48454fd580c240443de873504da00440038fd4a023018436f870520213ff67fe8272a1171abc1c647778fbe1dda844c6710649421e2cc9085819a3f6e7ed8222a107047c0f9809706ee0d2c0e3907d20021c327f1c017019a3f8c36350818f7a1d023c4c77b0f111bbe37780cca0ff410410e507d823e057a15fc377057d3ede0368fb6a0f7025c15f5079902e1da64048768a0ef400439050758fbe1cfa839c069009a04340455071858241be055906d8e821ef4375506b8d2615947c650698136041c8184a59845a16d2367c6cf0f39256e4ad813d028229624adc9dd028a256a833c2f70509419635487f91012201a804c0d301be402236ac6d50f4d3ede17b8fb68f6320243d85063a0021cf23fdc7fd0ff51bd637a80cc8f4320243d04f778e723ddc189506184120e6a82fc371133d4176025810300d2406282dc32d07060df282cc1051fed204e40a88131f3d415e0d2808ca0ab11d4075505389021642828c10320493eee06980d91f75413e0668fe30e7541364008738a097013c7c150498b4a1412823c23904e941160668ffd1f85410e3fa8730a0831c8481fc7f50db540e60328291207140f603180cd1ffe059a3b3c8150ecd40ee39d900b062d40e601e80789e83200c37247f19f7e0c5a344c6890d523d043f846b5a06a1ad281bcf9f206b1aa47a08812a0670424818c055016940be04b80650472406c160872f205b200c39d4ffd9ffa1cc2815c065203540a61e08f6aa04b026c02580b48da31e24367c0cd0da21bda362c72d0e6a1b1436786d70f0e4092813c6f101991b2e06686ed0de21b1436586d70f0640967fc807ca0470e9c810c0cd07d21bc480fc7f50f05407639a87bd0f0d406e11c826ea03305e4044501787560fba80ac1871f793dce0268f72a027018c07c829b030e033437686f10d8a1b2c36b8701202301e4002815ea01f013c7a9500d81560c4c372900b90061d2a804c04d010d401e050900588de03aa801cfff01993fee7fd80cca0031fd43804fff8e023ff63fa86f09ff71bcc7b7815e8e9f1b3c3a74ff980120fa27fbc09b1f751bf640086fc9feb018c01f80f703023ef603c80cd1f7a1b5a7f9c7df0e1d3fc67bc83129fa33f443964fef83e6057a7f6c06901113fae400872c9fd301a40434fe790061c2a3bfc8010efd3f96066870b1fc7200c3774fcb9f961bd27f0c065051e09b410e872d10021c727efc21d1fbb03347edcfbd0e39074e04e81d29fb3048c0bb4fd78e061f7c3994fd582be01e47e9c6fd1fa3200436b46f990061be2134c09f04d13f3e0258fcd834a02227b2c0a11ec93f2e1368fc98d9e1cd27e3c30306b53f1639a80cd0d9e1bd2134c2ff05990986130801f04d1075e04e81d69f8708e413641d78256075a7e0c3131f7f03343a48fbd90021bb27ddc05301693ee603683031f6f08ec142408d80d202323f5c6650da71b4c3f54fb58d261acc797cf2f0d393ece010803504bd3ec60288f4a9f5f120c2264fad813a075a7d5c6470d793e3628c84951f193d9e7b387668fff14ac34f4247848a091c34846d58daa1ffa7d4c08503713e9e0b7835a9f4b0ef422b4fa3838207827cfc6931f391d4e40487528b431aa42d08f9f100d3e8634b86b49f3f20243df4f9d8d421ad27b3c8150ea11d563548f670ea91fce3f986889f3712a433947158e2a1e8e3fe87a29f3304c434847af902a1eba7cbc7fd0ea93e56191831d01d53e4e17f82c89f230bf41654f8f879e11323f2c6a10d62198c40988150fc93e3634e859d096f1fec3fe87c0895b12b406b84b69f17007401983d89f1308f41644f8789fe13e409a4f8580d2043415480869f0701a4156808c9f03049c0a74f4f876a3d3a7bfc0a108ee0ed421a4f7d833e3dee091814e9ef31cb47bbc8010e913dd606b80e704613dce034810b035602227b8c7851edf1f7c3814f6d8bca1a427b5c5db1ed31aa43e68f678ffa202a120c23f04821a427b2c47908693d8e24080ea9ec3116c24e4f5f821608040d282309ebb042c03481b101111ede40087b69eb7067c09181509eb316a47abc47309693d56034810d0552022a7a9c069055a022a7a8c77f10021e5a7a7c0a108ee10b27a2c0a1075e3d127a6c47109693d2e034810f01153d2610285a908e616427a3c069021e02227a2c44908de10b27a1c5450d521ebc7a0c81510093cfe18082cc9e7b090c16446198d4a104430c47cb90121f2a79dc6a51e730b6479bc6a90e8a1fb44064f358d1e3cce13f835a8a9b1a942b6854d08ce1ac2798c6a50822152a797c7f71e5b2054409453b8a761a7a0e8c13303a13cae26084c3006d3ca624884951869) (ReplayFast.packedGroup 6 0x25477f82e31fb237c40668d8d01e60b4c02181dd20e1033673c8fd91be23bb411c80951dfe0b8c04d8105019a344c07c911502f240e436b88010e720b0416890311d890336082806b1f9d02262b680891f86449417280cd0db6399c6728d631cde394c148809305a608e41608fd521651b6e0fa86db00ca1b946858d831d2203e4148803b03b6065c376d07f00f11b9604a82e506ee08e416286e5052241f2372c2e519da1d0465646db812a0b947678d011d1a35fc1bb80f903b600ec1698702819b446c7378d831a163f646f4819103ba3b3c685829101f201940fa8095007a0b9481c86d70db21b6c40088030fea1bb4372874d019a02b418c843708b2197c24491071ded446e17280972236399c6728d63047203e414882d31eed446e04b8fd905ca07d41bb912704720b1439e87f5223544a665f81dd1959449e04b8d7f1bbe0b4c08e81dd05861c3c0e34fd9840201ac0cf8fd89f8702247e191259cea3b4c398cee9012a0ddc17782390e61448604a811d03b2071a7e1c0890ada3f0c6859121074942f62cd84072179448e2e68036a2433b3c14880f900ca0b9404d8105222a05e40cf8de9068a40e436b88010e5a09b411a90311d691d163f687449f873f0c1d2511f8a320dd2398c2c50e7a1fd4398503383de0a4407c823900ca025c172809b031a40e436b86db10021fd437687390e421d3406682c104460c64168848d1cc640cc740511d831a076488bc70b04393f0e04b82e5011215b488b8239222a05e40cf911b0fea1cf4162837719ca36d488c8fd11f85446e17287318e623f0e032834521fa3f0a88cc0f92071445e08282e5011215b46808e6700c203e41bb911502f2067c6ef829b007a01e436b88010e720e3a88ac201221f01ac0bb8105221d444e08280b4a21f007405ac09b0169442e0358201034a05da849c2ef0e77025411c8377058a1cec401877303ea0d1484940898ada02241d2474181e60b4c0ed8740a1f30464091900b217742ec0ed81d91a7d42ee6ba81dd1b8d1d0604b8377058a1d043de86eb2016001405550b385ca41ba83ec73d0fea1cc403282e5217541be07e83129eef3ddc1605025868a43fa80cc2d305a235e2805c09703ea0ddc88581c69fb7042c812470b812e1c8c38f87df10061cfc38590b29fab402c39d408980d608040d28177003a0222381d06f0585022603581a5021602222b6c56d1fb63b5c77f8e791dda38d417181f304721c0c74b80fd20a236340ed834903063f82381c239023e07cc04a82e300ca1c0c6c682d305821cf43fa873106923f52381c2e300ca0d241478fc30e661f7c381815f02fe41646f84fdb9fb639d47698ee91c6202540fa837705de08e41a5910e9fb70b9482891131fb639bc7148d8303ea047c1a580f30e6a3ad480c8e9103b6060c83bc1f51dc641dc10e5019809e01a4085901906963b8c38187df0e6643e239ac065046a0a2413687350f7a1c140b34fdb85ca025c11c907d1fb6384a83ec239012e0194172834b222a0d2c11c809700ca0b941bb907d058944566b182d3058241f683e873ca2270b947678e671c4a35fc04b81f506ee047c16982c30e821ef438881c703b6077474691059ee6377a87cc06505ca0a3c1368233046a3ad4871c2ad04bd41f63fa87311fa93f6e1bb82c50e7a1fd4398806505ca43ec7eac28f1f853b8e0fa8065069641f22b6c56d220a39e2386c0350066099c7c781568e03438c2cc8fda8adb43e47ea8ed31d9e34047338e2521f605f21c7c09701360b1411b90311d5505f608f81f501f201841bb809705ca05f40e6838f1dc61c040c08e8d020a15b2380c1f500c20b9483e87010fea1dd4849456d82f206248868ee0871f40f40b3856d0e0a1de41c7417d80c21c343fa870120fa06040be8e8d222341646ef4fd5a1f243ec7ea50978b5612d27eac2ef212e339473a8e1301f20a440fc908f1faa394c0be90591b69425e177809503ea425c1bb8239221f0b1439d88030ee6424a84bd0971dd1443610285a70461425e17781f51c52342c1489096a2171c3c16251098b2241d6262855c8e1f41d43875107822612c287cd0f9220a07d487d91071da63b3c6808e2505ca0a6c07c8187212640443bcc7bd0ef1441e0fa82ef21fa441c6878e311b0e061c0778fd4a20f0bbc0fa90ff1c52342c84bc0f9212d43fe177806503ea424c87f8fc2a1fb0a3c87e51059dae3bfc6898e3505c603e41488187220707cc880c3491fa943fe39887f50ee943f61498d0ea1f70d141a38e24a1f3399c73c8ce51cea384c1778291069603e40c381f91fa91e463bd87909f0b013c7c24087809a021a384c8010e1143de7e182b91fe143d604980f305ae011405550f3823605ec0af50f1813a082c86e408b80d2022a7aac04f1ea943be10080eaa1db05a409a50eb8476098a511c2d51445413e82782c49e7f027c79f50e980a23d1a873c2d701e63f02872c10b1fd9438e080845f01991bce37980cca107019484150e1822a437e23880eaa1bb045486dc47301d54366157808a9f9b01ac7e640878342021a86bc6610935435604b903ca1a71dfc36b46d180c2026436883e8a157018485550d189c20542867d077044543361d590a09ffb3ff406650cb85d23f0a864c1152189431e3c0878d90061e32862c09f05ea03aa218c0a108613ffe08882309ff3)) (q (ReplayFast.packedGroup 6 0x1d2481f8f41205a01e403e80af058606740c381bf1dc238943be8f5b090a14a476f81130461432e07982d3012e42f611b8f76a16f0a6c68043b187660ec434850b180f23f4c7c94eff832640cc7554193867a44420bec57f0d750226044834102fa064c77f8e751dd20bac1bb8239058a1cf4855d04304e9426e81a86b08ffb042c0d5804d1fd11cc60ee870c8327064c1d2448b901a1f142ce43e585c60a24079804505ae40320c9c17d051e02240be87311cde064c6c1835d01e63bb40fa8095193a0b8c03283412136342c01d90ab0e5e3f247f587fd1e821b7c37a87491d6a01f403c8459063241fc0ce848b015a3be477b843707ca044c25750ab85c642a61a08272a0ff07746f4819f20fd1ff601d80f31f921b7c03e8feb0e921cbc3938f4105c608d416b82590ffa0c5c1e084910882428e3ca880ca1430efc26a509b821606947f8cff11d6a42660278fec9fe303cc171823505ae3fc4136473182fa0b8c0c98089068208e43988d6305a64264160473184720b8c39890998e7a410c147826ca0fb410c7e14731858a0b041bb82d31b19064e0be905103263bfc3988e748ee706047c94193a0a205f404483410ee639bc7768d0b03ea0a4407c81931d22200c0c68e291bd2014c83e817903463be482d8ef7211f042405a507d832e0d0414882e3211e09b411a907ca11f03e47e486df212a41f683f8eb483270d7477681f5012a0d0482c8de9023a064c11a8eb52067015488943e58b4e16ac77d845f1ded064e82c8de9007a03e414882e300ca09b43978fc90dbe1bd4819819300fa1b1c77c83e509ee3bd2819c0f9052201e401c91128ee705f4171905101120d0411c907d0ee6344c74b829110061b6c7e18e351be21cbc81682c105a23b140b7907e8ee708e4171834120660a4467283771f9e0b148168772a06708e417183411f861cbc3998fc9205a1c8c3b186df058a0b041bb82d119ca394c73180f92066200c0f78db51c2641fc0bc81a30102088c88f8e82a0ff3d341ab507d868241fc68982911f863f2436f905920fa37c283fc34121fa08e41718fc30e5e3f2481686df058a0ddc67290591b6a41f60c89118a0e341f4162470d823a402a1c7d01d07cd05f604483411cce3b5c7678ed306ee0bac0be8d7f05a60b0c39f87771f9d05f67338ed703ea3b3c17583771da602241a0809b20a2340407c817d1c4a01ac83f8e8d070e41c43b98ddf205a014c09182c5046608dc01b8eab071e02ec084870ca0ff399c0fa8377020a0bac1c7907d8e7e1ddc1c3470182021c02838c1eb2239419e03290f69fc303f47f0505b80c242f27bbc2e11eed1c36010870ca01b024c80650478126439a81cc06521313ff60328ffc8d6b1a8435a5037809a3fb2368c4630da140c617190aa8d8b019c3624ff583da3fd2805c2eb20150afe04b82bea05f0b9418c501b8132428280bc09921993fe62368ff89fdf0bbc85b4fb580ce411a7d0c465202d20563509036902307b4879480f80de4362404c06f21c1201e0f690a2900707b4847480188ba42a23fec09321611fd6174902e8fe71a9c82d47ed8d423ed23f1c6a11f4101f6030807c80f3018403c407f80c201fa03dc06100f5020603080808c371a8c30d46178d46185a30ac6a30c29152635285488a8b1a942a241c7812a071a136c06504d902be04980ae8583025c16041c9812a07220e6c09503990fae03383ea8157024c0554419813210621f3c06707cd0fbe03383ee87db019c1f641cb812a072a138c06504e109d6032827484df0194137427380ca09ca0b3c06302cd0586031816082c7018c0b1416580c605920afc06302bd105e04c84168837026420d40ad812602b2058c09301611f862498440858b025c162441d81321072358c6a10d610dee353837a8a971a942a545478d4a151a1bfc6a706fd0df6353837c8d671a8435946b78d421ada161c0970585021e03580868fbf1ff43f9475d8ffa1d723e6c7fd0f991f1e40488068d931fd436447ab8fea1eaa3b0c7f50ec11ca63fa87288df71fd437d477d9002426a361c8010d851dc63be87708eb71df43ad47478efa1d1a38dc77d0e351f163e387c48f6b1f1c3da47a78f8e1e9a3cac7c70f291c663e387188fb31fb43ec47938fda1e4a3e7c7ed0f9d1f5640a87d48ef71dec3f1479d8ef61e723dec7bd0fc11d963de87648e571ef439547bb8fbe1eea3d6c7df0f591d8e3ef87628e471f7c39146c790061b1a393c8030e4d1aa640886a8901b203c3544807900e1aa2402c8050d51202e40686a88d9b202c35440178d9a005a364c6c9002d1b1e36380168d871b0c00b46ed81ee01843764fcf86ee07d41758386831b01840f580f9031a0a4401e81d90dd93f0e03290ca9f27047c0318fee9f2307ac8904f898206012c7f44f8180da419a7aec09f1f213d6604f8f929e9b01647c04f3d813e3e223a0c10f1e991ce60898f58885b028421640bb813602ea142c06d050910be050842e8867028421942c9813e0b22165c09f05950b3604f82cc8e5b027c79e42cf813e0b3a0bbc06b02ed023e034808e816f026c05b40b9813602e20e8c09d03a1073e04e81ce83ab02740ea4703821e403a372c0511eb915b602581031fd903361839054811315b404480cd1dad1b6e14880fd05c601940c690390dae2004396901a819b0e9477682391cf2) (ReplayFast.packedGroup 6 0x41347e182c506860df43b38c991009364e0d08fec8dd703f4147874b1cc6015404b905119ca1bac6da8ff702123a046fc905b00f20204741804107fa39f48568e7e8dd703f4171806522321b5c36e86df0efa1c8c3a780b504460c64084848d1d011b6e0c68d631ca606fc1478fdb19ca40348198e62831b025c0df82e300ca022437580fd03d6063414786db02f2066c0c1818f1b2e354c69f820d024605dc27a834109ee36647e191111b251b6e147823901fa4454171911f1c0232b436d8d3f00b23dec0d18d971c7a01046c7911d00b20ffc6c985df20da137c8404e3d81fa0b8c71cd10f00f13806147911f047203f488a81eb0426013c89d90bb0e0306847bd418d8dd606fc04490512272065c148809b03d603f4806818d00a638047fb80d10212390c82d8df90e0201e4040804107fa38e471e84f509ee3c8271ecf2709fe3c7a71cce211c7238f48568e449c87390c0918f1d1e4a068c7bd4f1d8522403476580fd21b201e4040804107fe3c6478e85df075a41b401b84df04814366171910e9c07101c2cd80812082087a700c2911eb537e607e809705c6019486c418d852240340f580fd012e0b8c032818d1bb2015405a81091bfe416c70087011c0643646fc4701812e0b8c0328700a27307ac07e809705c60194147913902f2066c0c1818f1a46334c65f820d024605dc27a834109ee34947e191111a3544e607e828f0e9633dc02a81eb05c63d6c669913b03b202d465f81091a423dec0d18d230b3644e4111513b851e03f4171821d22731c8489bd043205544d61a48f929c4b0b5471251339f2244c6195837a837f399c0df8ece9e03042401c80411dc23c0200bcf6f002d449e893845d00de3c1277ecefd08ba01bc77a512f8ece20126fcc0ed01020ff42798df8a25b00d41ed511ba2361b7a292c5251ca544ae2038080a24f117c89382111e15449e22c8461224b03ac1838f0c9dfb117c77e82111df5429e3be90a69dfb116423080eb060e3bf288dc74f0631434631485c10b9e099a375c1bf051e14960df823905c2022437580f90a4a43446ba82d300760b0439e903f1d4201e2868c39f0111149637580f9037e0b84044852521a23a8604b81911b8e05e4032819d030e3a8470c820d024605dc27a834109ee3a8c7e18e9d03ee44467e490b6a1a3149437580f9037e0b84044900d1d1644447ad8e19041a446c0848e9f21a2068c7508407223b443c04050d182123a7c091805502ee0d047e18fc90dbe01e40408041080e3a6c8688ea0a2374034745805501691c3e0e3870f0589444629286eb037e0b846e39119221f1b5c873cfeb20553b360bb803104ce097c30485dd0c5227f2292c6eb037e0224292905903223b32840c24104cd3b3607c874b20663762763d03f00f914968409033201a08e41708f5b1c42069c0cf8ecd1bb2446436b86dd1fd61eb4136911300ae3b1c269840506ca1492840d033201a080c11c82e120b242046ec91190dae3fac1368341221d403607c82e105a24032375c1bf0472025c37590e7222235d416980f31eed44460bc911101da03cc65690991af20cf47b98d3ea22308e404b911b222232b288dc1790216426488d511185a63dda873c6eb02f2439c2b68ceca0fb41f439e50e78dd643cc82c90e6a1e7041480cc1791dfd1bae0df86eb01da03cc8798d75195a40640278fcd223d441e1d383e6a03303cc11c82e1203235e4160873d208609b41a0911f067a3f6469f50819eb6388419e8da08dd706fc11c82e1011243cc88e8d7519da0b4c160873d2102410c375826d068244448838f5b1c320834890c12302ed44466ba90bb2222371a88ec23905c2447465682d305821cf4840900120861bac136834122423f6466981f3023e0582890ccad2252444465f511d9ee6042c88d804f1fda069488f82d32239447e7ad8d52a23b08e417082c121021bac7ad8da11aa6010c0ee80aaa23708e488ac0970e963ddc1698d78a223010c05550f3837e43cc029905919da040c7f69107834243da879d0f320a233b281dc2e120760b0287bcf5b1c3143ce82890e7997e0cf48198cf6a16f11a437a4f5b86923f0c7eb8f929dff012c7f641bf837e3a3477f8f5b216d43862ef83dca19b1ebc2a24f5b850e0a54755804f1eb605e48254f5b81fa07ac1708f5b1afe076c10e871f1e8240b416980ab000e0b027adc1030115158e3d785630a893bfe0df8e8d01fa3d6c6808eff00c203f40f582e1012e065c3a58eab00aa432c6ef90cd00823b6405a81091dbe3b7404090d98dae1b7436f877d0e461d3c111848d0631433603080fd05c2025c03c86d70dba1b7c3be87230e9e02d411183190212123476f50cb83d6076401e86eca17b177c1304ee1889602da76ec40707fa3b8476e90ad89c2177c836c3ad07b9403611b803f058242b403c4f5b837e3a3407e90511dff35fc0ed82d305c2025c80680071eed38960228237015641b4160474b812e0b4485e41bf85c2022477f8d7f05a603cc0df90b7050e042c3fe8ddf03ba010c05586e70dc6400482682c1046e3aac02790571fd238940bc83611f2506fe6bf80f305a60b840df8ddf03ba010c80642c386e220aa0dfcd7f01e63dcc680803b037e05e40cf80791c4a1b5c0f9811f0dfa05820dfd0cb1d560164101803b00c203cc16982e1012e0c4c806874d0e96))) (q (q (ReplayFast.packedGroup 6 0x84486e4c9d8422390a37dc65d0df3171c31445258b361262244d0fb1f9d0f960f59116831b02241d0818c83473d54755419f821a3bfa0c6cecf1cce022476b837720a235fc0c68eab0552013c82b835d21f62a420c6c2370e6244120a4d0691d5502260a48ed31cea3ba403282e9012a02240c68d0f21fa065c0ce818703223a547848e311bda41647ec8d87068213d40778fc31e1613dc7e481f7216e3c120c6c179031a03b40cf8e95031e40dc6f6419f81da05e4244418d82f23b4c77482e920ba361c0c686f91d29063676982e907ca05e48724089829239d47748ed30112149468790fd1eb638c41cf8e9503d606341a18d86831b03dc0f5820d012a0ba4032818d02123c1c865905b1bda3c2409181a302ee0d040cf9044831b026c07b81eb041a01ac04a82e900ca06347828c9d0efa1b5c03c80811e020ff4783418d813603dc0f5809505d2019437d8f071e02033403c8f0d0dae06343be46fb81ee07ac04a82e900ca449c3be86d70102101c27b8f08819b083403580cc8a4b05247698ee905d239d42928e950df60a1c1458ebf009e1c0c783808b011a040c6c381db1d0a11746fc8f049d0b03fc0f5809500ca1df4813871d2002087c89a859b1c6206a47844df988c217a478646fb8292149474a8ed31dd239d40448f5b1c621bec07680f101fe361c783804b1fda06846f6833d0e063afa37dced31cea3d6c7188e9503d6025417480650df606840d48ded1e1207646fc8d871c4a3afc74283e51ea53a160d48f09021e3c1c2cd821f0e3a067c3be4df9841a01a417480650136040c6fc8f051d0a1df438e821f09fe165c7854e85841a116407583071e1a0636236818c9bf30ba40328c9d1fbd365e38e821c993b116423591248df73b4c73a8e9505d215b46c386f983b60f947128f831d7d14960a48ed302161494143828b1d7e1bae027808a8a4b042c0a48ee91da639d47ad8e31034a12267b98fed1bda013c19e8ebe87cb01340278ded1d7e06fe0ee8e24833f117422f8f05031b13fc7854149811206fc03282e3031a39bc04a828f0292067c68580f9032e06740c381911d223be47148de920b23f646c1834106a213d401d84f109ee3bec3488ef503ee11a437a877d1f921b5c136807d046a0fe475a8ef100b2177427083b107b9067e0bc828f1cde02541718065033e3a4407e81eb031e066c0c18de91df238a4091820d02ee13d427b83411df63bd423486f51f9209b411a904b1d69067e8798d83021605e4147819f1c523fc408581790682442c19dc01d1fd9067e0bf8f731bd105260df818d051e39bc044819f1d2207ac0a48d0b0676360c1a1c03b03b61bb219dc06505c6025414780fd03d6440c714833b1dee1cd4847433ba0b63be427a8efb08be421a0a4ce911cde07ac1718381067644d4714820d0a4a37e40ed83e51d6a05247f0823321c505267378e9101fa0b8c147833b226a38a40f581db043a1c8437d871f1e823f9c03280950e3a1df4392874f063205241a083430dd505260ed81a1035237a477c811d008644cc05681490eda1224269879308811bae7378e9103b607ac64e81770232071c36dd12f06f51496171833b226a38a40f580fd012a01946c1809b0206149437581a11bd2076410e8fe10e3a08d43be86db1d691bae2b68d828a4b360c171828f067644d471481eb01fa0e041a1856d034237a40ec821d0e3e1c947f3874f1f220c4c1bd876d0e8a0cf416d433b83d603f437e871d043a076c10ad0511b05067e0df818d051e39bc171819f01da040407980f91dee360c685804b0a4a08547c987051f9209b411a87031d69067e0448203037e06341478e6f05c61bac68591031c523a146c1803b00f21b5c3bf8feb033e03240fb8efb0676069c77c8d0b051e0b8c27f8ef507fe1be4137433b851e342c01d80790dae3fac3bf82e3220638a419d801d02ee13d427f83411df23bd413683ff0df300541f3433b851e342c01d80790dae3fac17191031c52365c1368233046a3ad4685825f04ce181c2ef873921a23bc477b84031385067e1478d0b007601e436c86f91e821b5c7f5870905c6440c7148203012a01941c0877d033e3b3400e90a902ed067e0d3819f1df237a408e81dd0392071c0a480ad09760cec269837b0eda1dbc3c987b50882117c2a24ecd85c60a3c685803b00f21b5c7f591031c52080c1398d9786823f646f4833d1b2e3ad2742c18d1c8939f61a886909c8b1cd48894e43860e3d8a71ec5c10c51365e1a083651d991cd602980551b2d1bae0c68e6f021637e437587349c0340741f64df9809a013c6cbcde9067a3ad239ac18d037e0a3c73782e321ca06940d58e291bd2047c1a48f931b2e1cd43828eb51f9209b4119825e9b333f5c1394d97823a0b8c1a48735055a3ad2375c1f304291b6e77e87031ded1496025810b069208567e68e28831b06fc11c818d05a603cc04b828f1eed06360df818d1ac60a3c10a81790db614940cb856d19c91b6e0bc810520b236d40c88eff19c908560df818d051e358c04486db01fa1d2c73180550dd607a406481ed03e2384c742905119ca365c05a81091d02366410a80bb1ef610dc0d18e83080e020484f84989b33048c6cc81a31d06166c2038225208202026ccc17709ea0d047418fc30b361ccc39182249b2f0a3c11c82e3070236d488c86d71fd6) (ReplayFast.packedGroup 6 0x6340e48e6f05260aa46c183a11d2207ac1a142a9820e1cd405a41c9831a0484737814901120c2c77682ef03ea0a4c1a29103035e38a475a82a905de0a4c1a281af1d6a07d4185811d007a01e436b86d90e123d048348d8303ba0722154cde90552360c01d80790dae1b643848feb1e8209b400883e5039302ac79d81c887cb076c748907f1fb10aa61778293068a0f940d7c235212a3f44136418d81120e7404481211a1605240c6828b090d063609080891a1605240c68089024205247378eed193206bc75a8f85009e0aa46c18345021a3a0474881db20ee38a4321816b140906be1a282ef046a09b43998f6f1dc638a4086833d035e37a264cc1211b0605240448e6f1dda0d140fa82ef021a0c6c64c8eb5009e3a0474881db043a1c8482182729d03415c3fe835d1bd207745024c99868a0bbc11a826d0e663dbc7718e29067a021c6f4418d831a342a243cf551d690636776810d1cde06341f2d0691d690636025834505de08d413687331ede3b8c714833d1b2637a2090c149011204841f2818d090e358c149803b19320e04174823900f21b5c7f5904d1f860b141968d79a25e0df2243c293031a3b7c17490e6831b0a4c24381eb05d206341d08e951ae9063624383a1020e026c0fb81eb01920be4174818d1d4601ac76e8d8708fa3a7c74e83fd0d8a40aa243c293090e0ba48878d789b1f1d5419f4d7980f235e4020803b1b1e0aac85e4d79a12a01e401d8d78890f0e8414982f90136041c1748065012e3a0436b877d08b23b7437e8ee51dd2432c2434ee9820e3fda772d1031c313b76035820d01d53a0614981071d010f9609083e50112052476e8e790526358c01d80790dae3fac3764edf8dae42548348e629dbb39e41498107068a3f0c7e486df1d0301e401c80b49c0715fc35f43e582420524174809700ca02247408107022204541f28ed31b1a3a5c787803b03b60a4c7ad8e0300f238d478886d709ea1df422f8f129da70ba442fc23906ee0b14149885e9d0304840a482931d013b3e6bc87311bb13b3610781769d03052409082e904723a0442f82c506ee363474ac03b1c71217e174885e9d0305240908e811d2a3a5c8658ff71be13a5617490591be200f471c4e8185d239fe11c8da186ee0b1442fd1370e790486044839d02411c3e32a86ba8e170d240af47018742394a371c65f0c71190e03482a910be03ac50983250c86189a2b1c01b0115121e89a8da0843f190431341af809a364a0d1c28b1d1506360f581f31c3104860a482e90472025c0328089024204340838111022a33946898ced195a0f94690837703b61c2c38782c50346087c002902d0dc61bbc24380ac8243052417482390112048473c8ce5031a394c0f790511ac606bc7098563068a087485587208ac7077c6da81cb809a1c020d7c18d1ca60ba411c8065069606bc6da81cb102106be1a590511ac6063472981ef05d2025c032804d0ac6398c7c281af1d061c0c4078e811cfe166c22e90849d0b1ccc721cf6f02c9158e174823905aa0b0439e90431cea3f0a0c6c2e9047241446b185631c2606947c28e6305aa06322b1c2e904720d2c0fc85631b6a1ff414382a91f86398c39782d5205a0b022b1c2e90472046c0af81cb8e0a3f2413a418d85160b041a2907c824305241748239012e0194044818d1d0a0f9474a8e43191a344c676837720161c2c1628121043e1cfc8168ff30dde20142b181ca9c870ba47128e431eaa3b12721c2e91c4a08e439890831d9a3b3c0d08f851c863a2a74ac0a305d208e40ed90bb19da3a5c0268377058a1cf48008ee31c3243e40d0814e9d0b0ba411c8ed71d0a344c1bb87311d2a0b12742c2e91c4a3b4c76282a9009e415c7424ed985f619b41924ed385d208e41bb900b0e62420c16281190e7a410c76981a522163e141a08dd91f860a1c3fe4ed781460ba411c81dd1dae344c894819386ee0b140c9873e9daf424c6f8804d0ffa06ac1438f5b1ef638d2769cda10ffa0a1c87d8fc29d0b3a1471a4ecf9c86371a766ce431c313a5639f8cbf03271ddc0c94e859eb639d6143808a9bdb08e417482c10e7a410c14386ed868a3f0a242c06b21dd06360c6814887cb07d40f58e96831b02241748239031a363415ac37703ea0d14838418da0d2414467b8d13051640920a4c0891cce3b3c0c68d01029235fc1f28e851d1a07ac6f682f901de00ec03080950dda087414387210e3e1c8c14c903f1e823f9c755807b015602b424286f305da0ad47728f910cda377c1928e75022a3b7a242c43708b2121476f81150ce212c2742c08907420f926f6c1db07423a321f2c18d1a0205246bf80ef1d9e399c76b82eb06ee37b46fc83e51d1939d602c84031dba3b626fcc3a3011137b60a48e671afe02240ed83a31d19064e7e783411fb243ea0a4c18d1a020524044906905323aaa0a4c089031a340473381931d1a37b46fc803f029137e60f586ec83470ddc1758709209a068c00882c49bdb041c0ec8ff71bbd068e1bb81f5038d064e044906903263aaa0c6c0891d9e06346f68d7f1cce37e40d18e8c9c870bac1bb83e49bf335fc1438ecf0ffa377c6fc8e3187423b5a6fcc731046608dc755804f04bd37b60c6828701120434025808a831b399c767818d1d1a41446bf80890347068c07881db03d6011416a80ab0dd21c8c10e4d8785f2)) (q (ReplayFast.packedGroup 6 0x841f04e3190161b4c3344e258a16371a70cc4bf09c9384e213811c9c031e843e58df98baa1a0c26a4df1897e13a26f6c4bf1bd30f3c27444e7897a139a6efcf3705b5376640587d90c35371e25e84e49b6b1a4c34e4da1884e15726cac3cf0bc1364e25285b49b1b135c6c1c7a7101935fe2e086229aeb109c2ab4d638e3220326a9c7bf0b39349e0b7852d0a0515262b285489a4b1c6c0f24d2189761ecc3d184d69a3717142e180369a2712fc2ab4d0b8412073a680c64d01d533b60a281e499a71f644054cbf8262073a656c76f0f6a152264cc2ff1e793236353880506561d9c1bf485fa0ca1a723fec32b06fd1e0624984428e7b11cc25580ea8e7712ec2a5473585fe418238bc7930e2d1cc60328787203e3f24813800d04dd1c3604c84670ef91c0604d810501d51b6600e825e8d5b10c421a83af08ad1a267a087808aa30f9c2a0d0d300f91226102811321b5121e0318fa11ee2059a1f2c5c70c450de602083f9016f0f9c869807a8097012c05b42b58256442a154c58703a313142ab41c9840e04ac0e741bf8aa207420d1c2ab2111067e1a3815e8327043402881a282931a4412080370b86099a08ec4c50aea155a07ac17709ea06ea060c125011307fc0e7404781ea011c21f80ae810f073c0e981330aad01c61688237207500f6044803d00e2021c68583a3032e3a4205ec32501d212c2043c179021a0e8c748818f206e37a2039c09500ca0bbc0fa8fca80e300f40bc8089010e047407680c3018201c403980f701f603bc05e8e531d3e35d404d82a9030e3b4c70c8e9702460be476e820d08e205dc74e83411c023f0a05ec0bd1ac641640c88db4817b064c82c8ed30179030608e80ed007a05e41f280c119ca394c0788eff1ac503061f2811d018602fc076808705d208e401e8179011203040a481bf191a33b40cf80f104360be40cd8183195a07246918cd3013601ac091820d019a361c0bb8d271a4a0d041a884f11f861a4439787330b6e40b43dd82c50ade15c41bc85410d5a1a220dfc11d01da00f40bc9036829305e40df8f8501da05e47f6804b090e0524078848881830f9408e803d02f2022415a80c119da03fc69042b5856a03b40bc8eff037d0f961f286d91ee6339236cc70107cb00f40bc808907ca33946da8f850db10f9608e80ed010e00f404483a105d205e40cf8f85011e0a1c1f24701810e02241d08f73033d047601e811d1bf21c040cb8e528e0337e408e8087007a1c0401e8087023a37e40cb8ed31d2d1c262e791228e030ba414981971d410d0e2f78690855306440cb8dc683270e84174885f032237c208ec08705d2019404b803d02f204740c98ce519da07ac0df819f0336060c6918cd30246083427a81771a4a0d0427b8d1b08d21bd47e48fb4842b0d2c7e741bf99da063c65f419381120434043803d02f240dc0c98e53031e36d20c9c1791f0a04341749019217605247128dd9031e3a2a0a4cd3f031e35d208ec08705d208e401e8089023a064c0a48ce50742067a0a4c1491b6a05fc0ca8e131d0616ac7af411d8112021c1748239023a064e7b9819319c9067e17482390551064e1d081931a2504862bf85ac823b0224043823900ca00f40bc8121033e339465f81951a4604448868d25074207dc22f811d1a25067e044803d02f23e140cf86d91b69067e044803d010e05260bc8f8502920e8417483e50686067c6c681bf1d89067e11c828b1d9d05260889018824305e46908dff1f0a0cf47654087807a021c6808df9032e3a32043c089007a05e40869037010d047604b82eb06ee413a060c10d206d021e01e8ddf010e063c7464087811200f40bc8f851d56377c7338237010e35fc3988e30810f05e40cf403d824200f40438d0b01ee03bc7488e451b05021e01e81211bf23a440788214807b0484044808701ee00f41d18e52807b048404380ef01ee03040a48089007a04746ba41ab8f7615c208ec85f017b0e846c6403d824203b47fb8121010e052404481ab05260be404d80fb01ee08e405e80c101da01941d08dc71d3e047401e90f7041a202474e902b0e5e1b1c1d38e9b00ae3b820d5c121010e03dc0a48239018202246fc8e9706ee0b1439e904320d23a2c146902a810f04840a48089010e33940d58e7920a2358c078870083571c248288d6301e2394c0d587fd1f0a398c16a8dec8e1336d47aa86d9867a398a043c089073a021a321c4bd09c5122619e8e8a856b0ad407880ff1b290ad66ba80f51d3d0726143908883470abc0454087824205240d181c9056a190c0438cad01e233b215ac1a3029208e409080c10552014c07680871cea3d6c6c98e34810f08e406080ed06ee0b1439e873f20861ddc3768287010e12220e4c1a30112052411c812101820724154c2b51a25072615787fc8347052411c8121018202240d181c90e7637c47aa82a88c8736340788e96890f371c0788d3e87cb39fc6f882a9867a3b120e4cd130e1a32fa0d1c1c9055242ec834834303b2068a1a1c28b1bb10aa60e4828704723b5c1548343195a363482b828b009e3b3a1a1c28720d20d0c1458cf68687012c82b42a984720d0c8288d8d0552354a1a1c2391a26334c154c3771dc6418c16241c9855208e46d081c885530aa476b9051204a3632154c2391b42344a0e4cdf103b23a5a0c6c64b0d75048609080890292) (q (ReplayFast.packedGroup 6 0x1ffc777823102a239aa408c4910cc51b1e050809d0ab518c670381971989113e24a8d64881f036c016860305090cc6249848a865f028404d802f003622f406e80cf0142026c3028f0a82770f7422740a5802e236c052813b1e0e231a15bc2630786094c758413b827621920a1ce970b3d04ee46580d9019e00ac00d809d03821ffc77788c3105e08c40a88219027e369a052c01711b60246297869e802f010c05088a71e220d9443288cb119a005c08e88c6802f230c40f86a70136024404f809d038212ec35488050e361ebc3ea873b0a8e029445f80a9081e35646a481e503c60adc0a1813b002e2042052c4650382207c04d8091013e027478688d31f22234415c84151ab2383479280a5014e07ec3428331065e185c36386310ddd233643788c7038223327e5c2d503c9233635386a90eb6028404f832b06e23c9441782b90a6e08b446881b51c7a04dc4668257067d3ed625e857f0a053e46050809f1c7a026c017801b1179398e1c18e629f0b35241a48d569eef0d1c36d4f138f4e1352788cf13114e1a9c0218f7706ca230c354886f0e36231c0e08f111f0a164c06c80cf013a20bc118821903c205fc7034f858136027c04e852d1ace39c416982d51cee39941d18f5503713e0e2b088149ef718b43594f778a1e3d6c3d380a1013a051426b84b909760d942ae88c69ee718b47b1c3810d793d6e353880c914f0d9445348bd87ba11521a6cd6d117a0ddc1a64e4b8f9e1d5a6d6c5291b8d21de3de86f490eb028404f809d10ea38f443b82b91c1a36b40bd8e4a90eb006c016809d04ce21d412b8da91c8e05ec7044f539b72076c6984d259a4a1aa21a6c09b013a0d3445e4f3b83be381a78ec25104ae2252787c2b91e493c36050809b094a114a77bc5b90bad39ae4388927057235b26dec0a1013a15e42ad4d6d813e3c346b681db03ba36f26b6cf0d0136027c69a81d91ad9356e04d809f013a0704054875d1ab60b446ac4e5d8976135a437c0a1013a1c5a41ec86f027a051441e486f904605044374e398cf2135a6d7c4110c3535e63ad87a88ebb026c04f809d1aaa39741698e5e8e2f12fc2ae434d9e320d2c6cd8e0703be3522021c0db01b23bdc38b8f0f00860e6c0158e4d0d4e05dc777887d11b624ac19681c11af103be25e852d09c9010e01580d902ee026c04f809d1dde21f446d832d1e3a39ac6ae837d0ed61dbc7cb875d0f6a010c09b88b305aa0cfa021c09d11b600ac06c817702f2056c45e8daf2216338c021834d0cf21a5c4a48e4d0d7e24ac2b085468087026c04e8d5d01de010c04f8e6b05d20a4c71c4f1d83823c722f1c5e30d213c76783892a9e33026c04e8e491b56077c6ab4f0f87021c5c77b802b01b205dc78784f50a661afc78c4f0f9dee036401581770e2e3c1c7878f1d03820e0435380a101361a7c46d83831292380c35e862d1f56251445984b308a63c9e2418d6590161b4c33144b3928a24cc06e80cf0136027448884b31ac93c96353912f06fd3c8615c837f0c2e3c7e3ec876c8fd71fac4054f1d9dde21f278cc8db07062522787ceef1255359624980a91ac93c3604d809f013a356472581df1b593c163ec861699a7334c30b4ef5a06a1aca778c80b0da6199a72bc5311df93936050809d098a16242af4d6f8142027c10f46db8d4e1b6a45ec09b013a221e6b78e4c8e2f3c4c77b802b01b205dc72b832b1de2069c29685310d4e070438b83811af11c5e06e80cf074a1c5c25a832106ca0dbc44347178382028404d845306ca230c46588bd117e229c24783bf028a1c5a778cf071e1d395e7838e571e1d37061168efc9adf3bc46e081dd1add395e06c802b1e1a371c77b81771e0a08b41b28e569c9b3bd47264e5790ca230c0e08e570a2622f2782cf0d1b8e3bdc04e8f1303820d944618f05028a36da789c36510c9395e04d809d1b6e395c0ef8d669e23146445e4f0d9e0e3c34787c365118d3c3609b8ef70d4e0d9443281c1114e0cac40686a90e321d6c3b881e5067e0b541bf4f0b896a114a784c5650a8d3c1e050809d20e93c16461850f11951b5636a84d69e03028404d84529dff360c26a4efd8afe16ba77dc69d0ff23be63e587c70cfa175a77bc8b701b200ac0bb8eef06ca23b277acdaf03be3572778c1d903b634e2777c5330d3d2b467e9815e958b2b4456283c115691b6e15c86da8497092412586909ddb025c17086f49dd3118c1d583ef218e1072361c065046a1b0a772c46707560fba770c11f0f053b7e72284349dbb0264232877c9daf0bbc0fe9026831306240b24ed38b2a15c2767c1111d97080c0754ec5822208140754eb585ea3cf2409c10b009e3fa23fbc8130fed3a7e0358e9e9d5716e42ec443b887610e469d4ea38782104478c4ea19a8606246954e9f80de141a74ec113020a35022a0c45d07fa15041f64de585c60b9c6f245ef89e617bc35d4e9b87fa0fb274bc7c510193a5604f82ff01d53a463128f7e9d1b046c08f8d2c8f07018c3c14e8b80ba00da741c0d701aa1ae432e4e8185c20c4c7ea907a85830b8411b82d1058139fe00f808a9cf3198418c4e7583da400c0b24e6f85ee0a8c19247178152111c38b81e49cc70ae43178eee9ca70134045481d8b3e1f1440e4e45898a15620acc125039d054e0ac801d02a538d631786b28faf12fc27143e18baa1f343eb43d787ae) (ReplayFast.packedGroup 6 0x33541fc83fd1c75411625d84d49fa308d47e84e979d2e168a81dc5531f5940de0f680fd0f053dc67b883ee90bb223c0a2885ca06b07ec0b0502b851a3af280cc2e31ff9403634584e8a01712f42744cd580d601a466783f519a9400e012801902ae14dc0a74f778696200a367c2d7015d1276367849c835b06b47bb4ff78d1e14227f8c0f905220b8c3be87830dae001403c4fe1847240e27efce4b0bb53f6e174902a835f0a340d74fd580260fba7e8c2891c513f360c281ed04453ed616982d719e13e1616a8d089eef13840a84f3b8f0a407c7b7902700160582792c68b0a093b8630685bf0bc1394617790b89ae700a400c90e09ac3358472881dd1ae535860ef81d91ac137ce37e815e9bd312f46f44cd98d261ac2658c4270c4532960f98ee09947328c6598ca103b632c2651cca3194a077466c4ca383be07646514cbd84ae176a436c015000e1542429c69f0a56214c01280191dde0552433c69f0a66210a429c867197a1a7c4368029003237cc65d83dd0c0a14cc4294df3997a1a7c299883290cf37cc479814510cd37ce65e886d1dde17fc4294cbd804a00640bc87ff02aa3b6c7874cbb80de32ec1fe84031be532ee0378069197a0fd465d4f0f80d601a47874ed186c622ea429c843092a214a1bcc3a706f13aa675482971da13c66037806b097a1412436c69f00d601a443681790a563b6c0a88f0f9b3a3c3c0c78f11830632ba787c06b1b3a01a4663ccc702fe32ca0a8c025003205426cec1970322061c6ce4f0384ea3f5c0b34edb81be0344118486d8a1614cc2fd87ff1db5208643688209de73bcc1b1836110493bce416836d11093b6e41988431096354c41c4ec780da3b1c14d82991d493b1e036806919fe0a546774d538fc2354a753c06d00d60e541ae4e6b855e023a731c01f050938ae36e878507fa0f9c004807a9c530b8c81c4e1f830e4402703c6c504dd37261d383f707cd369e11a8d9b85e209ba6c8cec70f35362e028808c9b03171c3154d6d875e10b26aec58907353566123828494af150c0e6494983e6047c0b3492980c607ec37a4927898e0ee43484925824e007c0a7492385d209d2489c05b07b523960fc81668553107c154487790ee18e2471c3d500b21782463c22f118d23861ca8e0291b711ec30e83b9085d234e0e48502919b15fc0be8e030a5236b477e8fb51fb20d4425e83430a01232e159840b0c55185640587d90c291ab63568452918f129c2d848c3918625640a08a56918704f40a289da904320840a2883890db04f40a0886c917f1fe43e585d4917b191c35d48b7897a1a42456c3c3114f16e42ea4881872a1afa43ac3c10ba916a625f85a90b5615640608e18907f080c74a47e18a1a0f0c70044d18d0613442ec475d8f2a1f42318c0a90967202c3c98446881f18bc1f0c5b907c218521efc5650a890cbe85187e0856f065c0ce85a2814b015c05d403d8a721a7a00bc017007a23b41b288b6807b005c04888e5081e22dc02180dd019e00bc00d87ff11c6237c19788e107b212bc3184017807a024401e80a5002e037406d80d9013e22cc43e82b71e1a25141ef892b10de36f47c8839b12921974731893e87bf22cc43e832d0382207c787893e856f010c06d80d90142026c04f809d122202a415b82b9127e38f41ef892b038235241a385c71aba18ac327839a87bf24ec48880db01b2026c017801b10de36f448f83df073625241e283831b150ade02180db01b2026c04f809d1ab2353c0e08347125636046de839a807b029419680170086028404f803d11660adc437892b0eba2444259893f057210447bb8e288967005c01e80a5065a0adc3ae886f125622cc43e89110086036c06c809b013a02a40e08d4909660d1c6b7839b1ab91d76437892b1166037406780a10136006c04f802d107e24fc71e86271276114c25a866f10fa099c0e082570eb920fe45982b910de24ac79281c110f90ade00b803d1166029402182b7103e24fc4a2893301ba033c25a809f107e1254484481f8142027c37c42b7802e00f440f80a101360adc229486b865a21961c186da856f22cc050809f0cd6189c49f82b90c0217e444e8909123e22cc017801b013e00b449d83dd056d207e00b803d11660294021881e90c31f343b5483f865a0ae436d83471c55207e488891f1266037406d80cf013600bc00d809f005a24241ec84af091e0efc3188ef31b220a1416982d51e060a747644631891e0efc76d83491c750d3670f83491d4d04ee12985da807b1ffc01e86a701ba033c1a688730d3e142c09d832f095d04ee24588690142026c017801b092a123c43c886b0c0a04ea1a6c40f014a010c06e80db01b2033c015801b1e0e3bbc118815110ca0d340e0839b1246207c489883f11ee35bc10c813f125212d424a8dc8807b028404e85610ab6029402180d9019e0284017802b0036027c318803d124621c449387ff1dde38f4489823102a220fc47b83dd124a086409f83c31b8500f620780a1013a027c01e80d9019e00ac00d85430ffe3bbc118815110ca218443a882290cb027404d8f851e320d2479d8d9a8c63183c40f87ff081e0364067802b00360274432886103823bbc118815110563fb431883491e3121961968eef0572158406c80cf0056006c11881511ada21cc2b288810d7e0e0436d481f81b2033c015801b115a))))) (q (q (q (ReplayFast.packedGroup 6 0x495e1de84eaa4ab0d94552525387e617da927c62f249d49462c686baa49f1f1c40291650fce1f5433282d1248d49369168750a323095c8c84bf1878a0f0c5f850cda19a1f22541c2551505354e2868d52903b20747ce524b8cf2151a924c4931d2d491e2dc8616a38b1a8c8e24d53892a354a922c7e122793c1640585b91e09490e35e84810d7d49062088440a3470f148d1523f8a06141423e8590a47b1244220523b8a36300291cc62d246f158435d523586021af27d7c40b1f5d48ce23c8430a4630c3c332522f898e1a42916c7af0a8d476e24991daa08b1ecc3d190448fdf1f143f7522b8926123c5ff5229877e3bfa913c6a10d463222912c479085d488e28683bf091e135422087930f49488625d8546a43f18bc331521d803e00d41ec521b8cf23bfa90cc5bf0d213c2625d8f08a41f483c8fe52178a1e144c28b89be98831a943518c40a42b3dfc28052138d2e1aca908c36516b9483e28885151829483624a920b861e38c2904c36f1571313662685191805481e18782d8a40b2e742868b68a4070d9454d4fd99fb2140a900cc5f0976312a8ffcb7f0a262d828fec9f1138e14344f04f0b8136028406780dd1e1547ee0358069036d47e61b28978a3ef11e423d86baa3eb0e041d251f3842647c618583a4a3df124425951ed85de06ba8f5c3810d7d456e8ad84549e6320143d78f3091bb0d9446e51e991ae0d8c42a51e7875e10ba8f2c3631739478e3178cd8a3c30d948e751df86e2263a838c37120e14776249848f1815476e2478b1ea3b30d945c851d78a1613aa8eac47509692df61b28b7ca3a70d945ca51d186e226628e7c371133547363578666a397146488b51978d4a465a8e4c4930152110a8e3c2571ed510ce1d784328d031a0419f51c59ed2229a8e1c25704aa2a128e0cf97237f1a1419f51bd8b961a428dac68b236946ee1b8899ca3730d941b78a9ca36f123c2ce4a8384ae2a0a8dac2830bed46c625f91b0a3670d945b851b189c638641d78912a35f0ef409b84e8a35b14b44fb51ab826e46a628584e4a34f12fc02e805909d146961b08ad2a347229c789cf130fa146861b28ba4a33f0f141e18beea33b050426b519b8a1a0f0c26a5199826e0cfa8cbc4bb1dfd465612b9164a32705148bb8eaaa2eb45d43e8519184aa2a3a8c7c01f1f0146361b28a2ca31712942d851898a26445a3aec4450eba17628c3c055017546161b28b80a30708b42d751818eb60cfa8bfc329067d45f64068795088945ee1ec85e0a2f3392c19f51778fa21f4c3ad87a7067e1a1c26c51758f4e136a8b9c5090a0205bc29e5171837a3912892c46f224945be237842ea2db1d643ad87a70d5219fc26c4d839b06136a8b5c1451b1945a61da8477085d459e2b28142a2cb1a8c2dc91639ed2175a30ac6a30b7218528b0c44908de138c26084bf0869452e06a80d72295457e0e08a48a2bb0d941b78aa0a2b710d42378456a2b3086474b51578b3e303c28f89ea8b3f146428e89c0896f167c25b869ca2ab0d945d040c1818216ba8a9c36f15b1453e014914ea2a319dc34e514f81c610d21dcc3b9086945363d387d0a2970b2c01a8434a293143c2898c16a28f143c2898c109827143c2898c12a28b081c0eb5143822612d28a0c47b0cb944fe24a8e96a27b1f9c331513b8b72436289cc2ef1c3d25860a2814112c144de25d83dea267132434851298202429a893cf970f65449623d8672a247142c34f511f8c5e1fb288eca75028a316a88cc365172d39d60318e74a22f1a8488ac7c70ff236d2888c6750f8d443e286850f149d4416286850f1839440e286850f184544063fc869ca1fb0d941b8836f12c943ee10983a4a1f30514460c91b06ca23026ecc6a30b723762692c1451a4903d610780f4a0b703ec82d50ad87f242b2715c0fb1c55387e1498e1ea1ef040473c4ed780ca3b5a769c45f1da5150607d8540890f07ec24346d181f61b42818c0f920611b3e02286ce94af07dc52b50f388d60fb2767c2f91d9d37062988dc0834704540d1419f83f2067a15fc2eb057d40be07e902ea037119c80d501788c6405a7fcc1fd1ff13e860338fa0a0ff017483f441788b6105a877c1b120d940ee105903a9cdf0434737480f821a203a295c52b1e3106fe10581be8e5b0bf439650e7886210bc25f83af09d14396249859ca1c71a9c40550e184ae0b6a86cc2550bad434e1ca86bca1a31f9c33246f18de2000c00780b6a1970d2485550c781f2381a856c3a700820a4c1a490ad0dae1dfc7f583e7019609ca85ec68f06b53ede14e8fb6a1770e9c1f550b7821202e2859c2d12165381e4368e06a15b061c03f50ab846a0a2c13650a98902084435c8590924708e4491509f8b123912657c05902ad06560ca8caea1270f141e18ab2a11f21643f68854a10f032c06490839d0a09b2081c23505de09b2025c1030095287e50d8a1f078a287283fc2ab0bbe08f4131507d897e156283dc20b02b141de34883b120eb172c01b4f2f8d263cbc3585071934a0d945004417875210e420b4f5d84863d72815c2ef068a3ff22aac1330aaa3eb2754cea9052240aa836c10b011d41960cb80f700f1418e2e684250c454186830825104aa287a830ca0304ae284282ec0a100d60d4c1238691077200da828c0570169369666181871b49413e0288fec9cd704347354cd580d6) (ReplayFast.packedGroup 6 0x28e435945db902e206440d87cb0ff61b4c2ed869d0802198a52ac16f036d28e61c0928a90e7180c50747ed941e180c53492ed0c021fb4185831b25e228b41b8895714ce1a843e387e70cca18b43178a6504fe189416482491f4d1fb6507860314d24bb4975918d05624bcc300860325de0e041c98a3914d2299c349887300460dc44ab8085148e03ac52a869d223e1fb43fc8a650c5a1da431282b322612956285851314aa12f40b783f30a094bae9758a0ea5e7180c53492f304f64632979c2b125e228b41c892eea5e3180c1b28a68a5df0d747af83a4a5db283c3018a690d1a0d941b88a2d12ae3e9c507860325d729a41b2827f14594ba63008a66a5cf089c972c393074948567b29214a5c701746c241d18b1207428acc6a722b1431e17190c6a00b07fc04e81132009435e08090d6a14b018485252e1853e08ec14252a388d23722922c45d1b91436e08780690422436a8b9c09f05fa03aa87bc46307560f9a846c12b207541060fd81669fef043c2d2923a9e4b17043124e9f8c821892720c495248938de07c807c9c2f0d8c46b4d9f88d608d47154cb78816188a49ac06d00d60d72498c36506e220b2464c32b06f921fe0a2887e918b0d944624843a08201ea0a8c069004a00640a84539828a136a0a8c157036d008e42188c9004624d40a88539126124d642188c90046142c0a8893100de01b4035835d06b63a9c1c0868f126a45cc47cc5610fed008e037806d00d6006401180271e4a141434792a28a7314b429c489380da01ac433c68d06b5210e0a88365126114e61b88842835b009400c815682a314e4429856100da01a40d6852b1d3e14cc421817f030e054465b453990a61584037806d00d614e436788c88a730d240d6c1ad1086219c44980e301a201bc03580690052006430586091fee23e425a8e3f19a2100c2038e371c8214e41ee41ad90ce224c07180d100de01ac034860b11f212d47fb8e3f19a2100c0c88407032e38dc6cf8e41035a385a7fbc8671126182c07180d1096a23e430480290032335429583dc8dab1b5434e486786de0db443389308d9f3fdc1ad417b85ce43da08dc17b023503ce07986ce97ab1a845ea4be18d422f82833c2f321193fee0318ffa85770aec8334f3b80c63cea96ec34502054a8e94a835b245e4a8a850cee5203a09ca715c38f1b35046e0f6811a9a03100c020807a91a31ccc36e8079000e09ba05bc1811c560ff47b788070026001405b48cf812a32923f4d2e30a5e1fa468085b48fd34b8c3f48b75094e128446888cf25aa4b9435f47e989062d949708ba70fd202445d447e982fa18b496e851f0cc61f9c3f487a10ff61a74466867921422e0a970c8d125c2380c46784ab25a94b962d2869ea5c72ea41b892dca5c311d40be52df8cb61af296ec99f1a02395a96dcf950ce54b6628585b4a0bf044c82a4d019a020e7c35f4d019a02169c34f4d01975208b482f464b8c96340238ac4bb027e135c38a8fa2a5af0bec76252d587320e5c07552d38a6e460a968c5790b614b3e2ba8c47a28e2ff428c8c468fef1fdc6da52cd86e20dbc4b552cb8aca1f8a964c0d501ae1972963c625258b1cb42fb52c38136028422a52c182e63c92884d28d22651b1e04e80a101b24424363416982d20d6a95fc68f06b1211e6c2855c906b211c28c851d1069211e423851f11f94aae3468358a40b12ec26c51ff8ac216ba1ecc01900520f628bdd1ff240917162e2917aa26f131c1dd5045a08a44da911c25f04763e9a775c2b919190b6615c82d89d8715d47224be18d4e1a8c5f04bd58d4a1a9c5ea4eb9879a13042744d898c7e1892220c48f2446110433f90a29b0b02849554d7d9afa3bac6c482d51d8535f66be82d105ae36126becd7d05a63ae295ed28d25714aee17a82cca573131434852b785ea0bec31252b585ea0b22959c2b906f536966d2819102fe335a958c1b902de08341cd52af840e04ac0bb52ad84123eb236cc0310db14aae1d78036a52f0ebc892842c978b4a5c5db851317894a5e2879296a5530dbc55a517b803e00d48bd52a782c2002c3be411b82360582952c36f06e225da94fc3b7085947fe8ff8519253d4a8e0358036a54318b4312529f96ba2d842878b68a53b2b04574848f15954a6e9468690a5330cac36d52978a322eca94ac35b025e1a42322c6290c8a0b22949cb1d0a1e2c62946c33325194a465908b390a1a2cba947c4f10d214a3619a8036a47711cc257520fa41e26ec28e8bf8a41f145c28789be9fe301947f851fda41e47f491d8c4aa50b132419a8690a2934a14626d14918994a2e0b7835ca5131404943c68f06ad48169028b86a50b309c62e850d18f51bc603386f0a50705d42845281824e04a4348527f866a0d5a93ec49523ba2fa293dc4cb085d1f9631787e4a4f349e4289851712f949e658c851f130149de93b85130a2e270a93bcbfd0a3e277293ac4bb24c9333e71d8ccf07fa38da939c36124e30d8c4ba526f8b7221d2936c25704aa2a3262cc6a10d463162931c3c524c549ae2bf88bca4d3095c5a1513d8f9644f2933c6910bca1412932d22d1009498e1e18bf2a4c30f141e18be8a4bf129c25080eaa4bb0dc44f551bb86ca46ea5c6c36517193aae12b91791d553cc63518f30a0eb1a442e4c5c920e9496e1e484e8a4b31a1c2a35257826e495a8fcc37123f1)) (q (ReplayFast.packedGroup 6 0x11241d78e0904420f6c2e082c7a502053a110c2131b5a1384078803b000206e20ebc0451c5a01e484a8ea907fe3b52058c653058e189201dc2131b5a13842d785b5014e03c4000859303ae0894390871f203e40fc7a0803b0aea3d1201dc4e10b5e083c26f803b02b2157201dc4e10b6a16bc107812300d6120c26f805b0a460e94185814f044200ec31682fb21ba21c443c86a51de100ee1d28221022a083c27f806b08e605bc02180b121ba00dc18d8241096210dc1e780ad20c200ec3744221841e01ac23982211f29148e27085af024613fc03584df00b6028c1ce814f115208842918391060e0c0c05880370482210c01d80791d5238b405583ff1af9210e39486e98dd233da394c04521ea3e1405546e999fa3b9467a45239dfa4ac2110c16f002d075e0cd82130b6a16bc10785751e8a13fc07881d7032e164c68f8d230756118c67381eb04421c84290d01f07dd0ece12582c8814f029c6d642bb87660f6a053c0a701e200040ed86e9042613842d7839d09be016c1c083bd0b2641ec290806b09fe048c0a7817910863384734869f1152337c15d8d8519ca184c66d82950a45184e2ef8a648a470b84189874d0e5201143a582370a46096430988c910c2175215dcce1048e090466e82b119b60a3c3a58523151a0d9415d48a984963d62421c1db01e200ec42183ff1ce60a6c03c86dd0dbe1c8c3a78223018e0c4c16982d71cda326473048438076076c0788e77053601e436e86df0e461d3c11180c71cc9148683d805b03b603c410981b91086053c0188119024e3d64454803b0a4239dc738829b05a60b8403c87ada1220c4a290c8430f5a3db429047ad823203c40f687ad1f9922a642180f1198a339c6708cdf015e3f3473482e10e4a1d3c1b083129087383467381811c291ba63748213074a36b427085af08e602442c084e100b6045433884b1079e183418d82a51e3203ac01580172516053a3d6c721200205823d5c29700f114866628e1507fe38420a4c7230445029e1098dad09c216bc02d80f10002164c83d80a703b605e40a781231c1a210a053c0f10002084c6d684e10b5e41ec2c984cf014e38b436e87ad0a42076c73340a7814e03c400081db042636b427085af20f6137c02d8593099e339c0a481ef04461c843d585208a4f0e0487d414999c60e746708e6912fa22a44558365029606e41b78afb14fa0d541a881490561029e078800103b6084c6d684e10b5e41ec2c984cf014e05e473385270f561eb439086dd044607bc7168ce3073a3384734853b164139a616982d719be326466d4e6781e2339c01d807b0dba1b7c391874f0446031c0f78e7b073a39dc14d8e6586260b4c16b8e7119323992716c03b00f5029e270805b03b603c40a780310246210c0538e0d8332061466240a7899e38344be8527079e029c3d68a6513821b7412b807b19b5210e0788ce71c2a00ec0f681811086088a710c25714c5383e06980e7096138364dc80a912f9382e29b81ba9c1311bc8f34d4d8816155a374c2130dd13526054898c992f073c0e3c01d038d2c5e196837c94db082c0e74a23831e084c6ce8f108e1b0d541d240018426000408786e98a5216d2373c2e71f7e05ea291c23705a23a02225cd371a621d2c69a41c780660f6a058c03500660cdc1d840af83da433c0af404b812e0b841688fc08003084c82785370b5e00040e4907b25e50006109904f02f2399c29b85b51f620a1c2d7847300d2164c6e385810342012c05781eb04461c943a78001054e403c1578d4d1a960e946a882e31d2a0c4c1688d4e8003084c82781790b2602bc0f582230e4a1d3c38f8f411fce1c843d5871d0a6e16d42d785751e8a371c0d081370b023bf47338fb109060ef426781db089610dc25283cf016239a40568001000a2f540e385230dce202c36986690cc60c3438646e7855a3882291ca6d065645e465e444b82f20a1c239856100d212c432f8321074a0e0474a85231c66112c71645238a461a6c3738e2721ea403c70d46e78896403c35a8a231c39112e1708318815f084c82785370b6a012c2d78dc70342160477e81791cce3ec414384730ac201a42c984cf1c2a325c6a480af0962197c19083a51c1e0e0474a8e0d05c20b4c18c874d0f56148c34d88050d6a1d9c4648b16815f084c82785371b8e06840bc8e670b6a012c6a485af1f6216042398593086e02bc1568e08815f0a1c03480af0dce1ba482187230446031c1538e0b01e708d4137404b8896012a057c0f3008a383c05790c505aa3832734c1db008a02b2733c21303da164c11187210e3a40040b2904f02b614dc2da8fb125e616bc239806906824bd41d2801720f6436c64e82df0606399c2248f450962181c8d84e6780c6058408f8e670e1a0d247344e678692399a97ac3411f6211cc034831b002e160407552f38a6e06d2978c10f011d415e885801d20ad4bbe12182fd05094026091900902ed4bb639883e725d7003c00a90388a4b0fec29252e9875e48928c6c46d08c2167288fc5790ab13bee0b781b894cf116c24d4a6580ba099a531cefb0cee19d48b14a3988f210b2439c68f0a05206e317913d1ded1fb613f835c8bb71fb450792e9141e21cc534836506e228b42ed895690331a8477a45db849e0a842fe8a63148e176c316862f14ca171c312823d1eb24a2a2edc6930bb6) (q (ReplayFast.packedGroup 6 0x387c6958e67068a34e497e809523ce34b297ec77d20721b5c00390649ccf09cc7fe8feb0006399a97dc289052234c465092f7a5ea1c0c6a052f5851e4bd497b92f98e9a05ea97bc46b203e410c1f380151b354bd69798ca1055a013c17883fb011a350c0d48d2b069205ec7bc8272a5e70404178829125af0ff44114e09889238223fac28905a21fd237dc21108e601a40878e95060e1ae464e80a10cd61bea958c46308ba34fc6a080a121b5499e2248d3aa497154c7bf4c9985c640e47e882391a62326469a52178c7210dc307842ea41f34ac8fec4ff1a89479e0958d0aa17334ac75090b8a11b07b40f5908ca2fb0e7c69c81f503f24236696908d1a55429e00782e70cc2040422e806722fa429a8e1c72d1a6945f61d583a7191e45f214fc29f21d545e669b911b85ce040414383fd104634cc33082a11a6200fc88d807ca25b0b9c330828702020a9c1568d331a62369c821874d06314426106910902ee13d400e8d4307f60ffc6a08f4719414426106806b220232840d48d4307f60fdc6a08d3b021e3ec42398e95050e0a9c69a8fdb1a6544061ff90af89ea350a78dcf551da70a2c69847dd85e6118427f84f71a8a350c35781fd0c763b4c3dd87dc9c3b042c0d2808f1fda006c00e910b040213dc6a184e709fe351427e806f07e603ac3018d510b2638743578d3906a23db270ec57103fa0e4469c4de7874e11ac1f74d2989fe18046a284b508da1abc0fe90ae9a3334a468c83fd1e3534a61fa83f91a512f463518bd09aa347f44ecd20f242e147c28c89d889df13bc3484d4b9a960b541688d509a97352c1698e1c994f25844f1444b8896379c69a82d71b9d112e6b58ca71a6e03e422550fba51a0d6287ac1750a05287687a813d0282287287ac981028a25325e8c6a50d4e2f426ffc43b1bed10fe21c8dff087a350221cc43f087234fa6c8c0fb1b22299a729ce53036943760f68164a19f11742cd83fb093d4336236877ca1230a4c040507780b6055a533c43914cd417e4b5814512954036028808a9fbf11b47fa4fcda53e10b478886909b3b2c0c12b8b96998f164436380ea97831a843538bc0944736745118cc69f7f08b41d24fb58d4e1a8c4744f858ac2335a7a9c4930b45135e25d813f09ad391e1e792c29b73158444046c781ba1b1a6b5c2d505a637426b4c0a1013e36026b0c0a9088d34267a98da899e335a472381dd1b7132ae0ee8d6a89c335842704ca99952329e6788ca705a232aa678c2d305aa33ca2b1c0cf0ac532a66548cf105ae3422788c03500660cda77ec3cf201a365277ac03309963bc62ae8a6d0aad3b9e04f80a11c793af62c486ba9d670d240574ea98b3207c41114e8193e2124c4e94e7b8ac23cba73bc4210c452cd68e18b3504a22b8a739c36f152d39c61b789689cdb0dbc4b74e699c0605f40908efd072e0e6482f4e678dae01e2732c145149d06362c6818c9cc329a40a28c4a9c9f31448828c70988b144c6224e33981e44145fd4c458a323112717c25713ed38b60a08a5c8dcf04043734e1586560ae41bf4e118d2e1a841c18ef49c1b171c3124e019102339c8694dc58b8e370e327862499fb33f44f8869f0c0625b41b0899b1b77434c44083950bd636ce27a835c9b6317dc6ac834f0d2136ae1298ef69ab30c0c6ac4d89a50200da67ed1e119fa34344f64cfd930a33f48ca89ea9ae3162435f4d5f897e13946abc55d20f6155a693ce012201348e00f912c9a1f0f044df4d0d8c9e434a67ec5fd0bf625b41b789f099ef0f3c2714cf5a21200da673c48125ad339632786ba99c7163c35f4ce1808a0a5c3d64cdfa5ce0e5435e83a50456192a66ec4bd02de1412589c56519b129ee589825514f5335e25e8d26999b12ec2dc83c50baa10448664cc59b5a14a44a8c05b09c524961c1832d06f524162e38d8890f318fc1f24871813e0c0482f486183be07646ab484385de09ca411c46b1c0d1eae0f780ff0ded1ca618082ca8d63159479687af24961ac238fd2d50d7d1ba637481dd03b235c2374cd5f03be393a270c4e11a79137e26f8d328a470a8c38641db9b62076c6e144e19b8a076c6d944df9b56076c6dd42259a7634cc69e846b046a0e9c1fb8e2a844324ec12b88b2824f184448240a781d600b41424045807e1eaa01dc03f00f5000607880011b5a138401d80a70089047e183865c814f060c0cb819b19ad011610980f10002029c6d6803b0b260894390871f1e820884291812709c216d42d784730e3a40fc83d8045023e016c26f81b9029e25340188613014635f43748cf307fe3af2374c2d31f6a0ffc75946c38522234226fc21301e200040538dad0076164c11287210e3e3d041108523024e13842da85af08e61c7481f907b008a047c02d81b9074a053c0ebc0311eb1047e27085b5022a16bc2398137077a02b425883cf037225444ac832b1fbe0cfa056c6710b69011602280ab015a10dc08f811509620c840dc82511295047e02280ab21ea024c26f81d70e5233846878d0d0e5a047c1d586c319fd075e16a824f0146075c3968d7d07fe3b9a26fce33199a0ffc7174127842636b427080a701e200ec00081270372208a093cdad09c203c401d84df00021ba409392668dd3084c1d6806f00b600dc83b81b91249148e078803b042636b427080010372029c4a94221842636b427085b500b6) (ReplayFast.packedGroup 6 0x22c0d28d3b003600e46958ecf06920a2c69b826d05a21cbc53e872704b2139c1e18a808acf159c3cec5ed1a65159e23b8d3f08e2350423e84590bd2351c2b38d37101e064c157931b2641159e178810b201e34c411a826b00ca34fc04c8d451a820a3c0808661125234ec21d833b04da1cbc39b90430f1a1e7481384170ace3d82494cd31046a09ac085904f034a0cec695826d1f9224a219dc341021634cc1a48d2b2216069419d47dda4ce12c224ecd470cc2118408082df0fba34ac03181f91e0634cc17e85f31a6a3bb43de86390c7618443578d3f1a8a3a44279849c9e0707e4031834b001a409c81e8e29a086004413a400d8016003478143178cc2040416f830305fe34cc69a92f525f634c47ed8f79062d21de04b82391fa238a4698828705221bac650449d87e20acc1208d47012e0b7c06a84ff0aea154c6958d2d00c607cc31b8d37093a48ec9128d410c1e19840808876893b154c69686371a6e07cc7468e190a7e350c04b82df01aa10dc24e8d411eae17fc6a88179206e058469786ff1fce07341bb839f1a7118de16f82f705f234cc69c823906961fd224ec1f300c619840808637093a146c46747f584ea3f5c4a446378cc244a2120cd4701aa1184235846d08ce350469e8d451a7e13cc6a18e0d09e63dfc6e385750b123d5c2ff91490c6e4b3c6118c750a1a315a079cd2b03f635140f98d2d0472350c9988d3905f234dc1838d4701c2036c28283f101e6492c69f86110fea34c4120803702623db2998c2df01aa07e41a582750e663dbc0b2818902f23fb465040f38566194c706403b9a860b7c028805d194234c475080fb080e00ec36b8feb266234d417e8d33051a03ca998cd31046e34cc17b827d1a6e0b4414b8a7ca65f197c33084b51a814cb60f681ef265734ac1aa8d38846f08dc174828d04dd4ca60bc818102ee34aa991c9491a553e660378f98a297387c6994f99837e11f41088e95264634fc2a9914b1f5a18847cc532388fa084474a9323264f13cc6a153258c1e0b2a991c0ed00c6116c04c86f30e4606142cd8222a64343bc69d84510876350c98fc4011565432e178931f0e06432c698531f8e663dbc1a48164a63b00441374ed3850e043c3758ed2a637013c76952a78f361e5c80092a6a633403c69885ed051634ca98bc069021a03aa980c34106aa4c04695531587fa0ffc6a085a51a854c4e02e90eb8bbe43aa987c1ef05ca1df28f3c1ef012e0bac37987771f9e45160e78d2ca193187c16550af8cd6045a81dc09705d6409a7a8c2e305d234dc8648d349d1740ec69643b187623a2a741c06d008a01e469880390476010401b83b11a75299e0ce90ae8a4b06c4085910c853f019c22d809901fe14941fa83fb056a34ec6a18d4500a2064c69b930d0f1e409c3be901f0e3a1d249879307092a0c6414782951a6634c42ef829e8f1f07b48f3452581fe0eac033845b013201a42928d37261a4c443c7879b204e07bc0f881ed03d634e46a28d2b1a5a299c86790ae94cf027422d865f0cc2351c64e8e830c1e107429f91448a4b03fc22d8193087639ac53381ed1a5606a46a18f510a49299e0c98d3b021a0abc07f83ab00ce116c04c83e7203e1e6c8138a6705be197c1925311a03e43da987c45b0132412c69884f31a7a4c3c6c58d3b07ea43da987c2a71fa234ca15ac09907ea34ec0c98d37261a44b469780ff08ba019c0f8877d05694c3617182e71bca34ca15ad12d1a5e16640f8809907ea34ec0c98d3700a203fc22e871d260e02348258287054e34c469982351c510a26144823505c61174033810101ae120423d8d451a7e026415a8d2f03e216643be90270e3a407c87b83f51a76413c983c17904454ac60d48d42856b026422e8067225a43dc3c3901f1f92409c13681fb03ee0d0469582b51a5949168968d3702020a5c01f807d0dae1dfc1f48d3f08f643cc6a3511b88d24ac46a25087a0da34cc08590ef201a350c69d82e303160a3c1a490871a621c0c6a092450f0a1e1c7b78fc902c6004413650878692062c11a90ab210e1cdc3c48dc8a0db10e46f2c5eb1a8d10e63168de51a5641b469b911b02f24c1c69982a70c5a3794695906d1a6e446c0bc93071a6606c46a1846b0216403469d83f71b921e1480f8f6f0f3610e41a083471a720c0c731443980d2058c0b28e8d03d207e40fd809d1a72351418190db01d6350423c843921ad4c1e173846b25f60d2413987330e6e3dbc3c48fd502c541b62358193055e34ec8778d431b921e143c38f6f1f9241b40bc93071a660bc41a482750022058a983c10b260e0d048c7530782ca07e4981506d855e41b288dc10b260e3d1c7f4911b1a814c1e085904f1a76013c698901d1a660a9c047501d8512379c3c38fc91b4d37966a3810b034a413c69d93071a821c0c7a38d31011e007415782a7221634dc6998de50682379c80e90aaa60f0694983930b9cd634da984d0bf1a663c6c11253079a8e11ac08581a5209e34ec1d3912d07ce407c3cd82010cc2040424f859304614c1607d807ca6070e8469c4f519ea243da896c3fd07f60fd46508d430dca34ea88dd12d2236328218bc2d105120c5a879c3fd21e5398e731808aa31f0a8c8c7808aa603060c7c9455586820e4c1d08d2f0aaa07b40c18e8d02bd4bfe1d4900d1a753f8604b8fe0a3cf13d46954e67832e)))) (q (q (ReplayFast.packedGroup 6 0x24a46a181891ede1b7404083ff15a317b469e4a07830e32821c6cd2f040634e41028d4503fe34b40728a07050a17ac1a08d471f260e343824a079a5e080c69c81ff1a5a004c64782431a6a0ddc5038d6303cd24a64948de482c33a340b049299942060407b801303d2336413c89290006001401f8ffb1a620b9c1768d371d6a34d2494c181002609e407b81e9125201e40058ad09253390c030801303d203dc13c90b11f7a34b417982091a7118ee01f8d30803f034c0728e62802707a406980e5050e18ec695820d041e080469c8d451a5e24a40098ea9050a007c7f481a91a8617ac2cb8d4708da1abc80685ed1a7639d469e4ea9850e24a4009863b1a56034c0b58fe9009e34c414a83151a6d24a614380d302f224a46508fe9009e34c414a930a9253366431dc287125218ec6508187002524a614380d301ca0a1400f892902f23fa47218ca092530a1c0728285003e034c04580128c770a1c06985eb0bda351c69e8165087305e4047416588d6034c8068d3b0682056c6978165087235020b2c46b074e03fc1fa892907ce34e43c2820904223dbc74690411a8901d62358d468027328403081e901a603942f585ed1a8e34f423580131a560834103820f040234e46968d451a5e0bcc357809501ee0de437786f51a7640b43de863b0cbe01d414292ef046634d415f830f064a34da03ac0df01b20a0c14c835302e20ec469840138bd6351c2f68d3d08d632840098ca101ca0a1411d87aa802734f46a381e906820594383878907da0fbc03a800f00263fec17983931a7139fe100819b1a5d39d695185711cdf1eec3c24e43832e34bc1008e1d830e34aa6cccd2b040234a60cb8d2e99b311ac2368d3d09e6351241fc6d70dfa067a13cc34101a6039414292ef047634d4698809705da336441f8279194133661a38d38925307a4179846b1e7639d4438c00f07dd017602e85df04c920fe10182111a5e3f7c6a2427984f239fa409c08b19411fd61768de4871b1de48334315871a0c546a0438d832634ec1a985e70d22056c69783551a724cb41a080ff0bda0e341fa8d3c871b17b42f58d3d1a8e019c22e83a705e60f9c3c2901f0eee409c1c680950d5e34b40df8d448f570a646984485822212123b2c0fb032e3aa2138c23504e21fd439945558a4a056c697818303da15546998e85046a09c22aac15b1a5e060c153843982b634bc0f68fb1087234ea292c21d1a72056c697818303da0a2c14a8d331a6e064c181810d231e34ec88d834108730e9c7b88164870f179c1a78691032634ec1d383032236056c697829f07ea34fc1f387851ede155210ec15b1a5e060c0f68067068e10e46a0845d01fe1ce4699821d052a34dc0c98d3b074e0fd42f583e71a8e1e143c482f31ede14943d5421d80ce056c69781ed0306117407f87391a660d1c3fa88130e0a40043bc87650e4240ec1ba8223043a16641c380950de60e261798de4870f07943898f2d0ece1ff41c3838905e63362409c15b21ba34ba3fac15b1a5e060c0f68e428e730d1c11a828b05de09b4319c73320863dbc81385258016057a21cc34702b634bc0c181ed087234cc11a828b05de420a21cc15b07020e9418ac6711cdd09ae15183a483630d1c695415b8216056c69e84390362351c69c83151a6e0abc76c415b8f3a15bc085900f1a6209ac14385251a724b743998f6f055e34dc1a287391a56056c3198d428e73042c8078d3104d60a1c2928d3925ba410c3a682af1a6e05ec6a084710e661c9e3dd8d288c6734e40c581f902c909ae2928d3904d6042c877900d011e022c6a18d3b02f2069498d8d2b06ba17a41a581f91a8e2a4c20090cb1a810c5621c906d1a8e34cc3198d43062a1c9c234845d1a8a350433587388e4f042c8068d3b20da34cc9868dc9210e1e1c6958fc90e4d18ce18a90ee836310e46a386331a661fd415682af1a6234dc0d88475051235023fac4391a8e0c1c88d86331a66042c877900d1a8634ec6e487871f920e8469b82e3210e34ac393d057034a0d0440986e5a15634c2319c5ed0bd634f421c8d468acf36640b245258ace06c20adc1f905ca056c65080f91c3e061c14d8d3320221de43a7838d06321cb469a8097202618cc1a1c5f51a8d056e0fc85251a8a056c3ba86e482b740040fc894902ca239469681790306061c08c8d2f194214940858d452132023c698828702b61dd48218103054e34ca0adc1871942060c697810b02f2023c7f6801f03fe07e40ad83810dca34dc1518d3306ba0bbc1c686af1a8e3eb419b84c506851b96172838d0d5e15be2f48d4686773cf469843158216403c698828725ba410c3a687331ede0abc69b834505de10e46a383151a6a0cec0ff8201264634b219dc301013e042c03488711a820a2407543158872042c8078d31191e0b4418a8313020235920d8c10b201e34c411a826b00d2080c41f8d3505d21c9c143833b04da1ccc7b781b11a7a10e46a3830701d6027400d80171a5a3fb40b79322836301a4085883f1a6a403c6988727055e34dc1748235050e09ac101833b04da1cbc81682c10c1e1ccc3dd85e91a8e184469f80a1076a3dfc07586030bfa09040d886e500a238641ee41b19efe131429f8d471c3a402c69587f51a5a492c6a2850303f606c429e85930add1c9e034810b107e34d4174900f1a6208d404790ef201a) (ReplayFast.packedGroup 6 0x34dc14a815b1a5e19c469b80fd0cd6351c173846b0e0634c432f810f00ce01a400981491a6645cc69a809705a21fc20a4c6711a6e19ac6a382e70e0634c4087816c8207043c23980ff1a7a01a400987031a62040c69b82af0326158c69d80eb217e0e9c1fb82fb1a66351c7698d9e82071c0c698810f08e6056c69780fd261a040c7d88287054e34cc0b68d470df619ac69c84b503de4b742c9814882db056c697823501fa01a40098d9b0e66410c391874d071a0c6469a932f1d2a164c69c81ef0445040e18587031a62043c23980ff02b601a400981031a7e0284075829502da351c1128303074905b60ad830b0df60e92081c0ff1a7a34ec1fb930d02b634bc07e87031a62043c239806900260a540819173054e34d41688a7c820734f4231809900ce056c6978d33044a351c37d8d3903de3f1496e40ff82b603fc01083ad076a05b47a3810309fe06d20b6c021101e34dc986815b1a5e03f41da8d3f01320eb469d80331a82114421f845b09e6350c2cd8401093223bc3cc87970f1a1df4987841703d634e429f92ad1a59040e22a8ff681ff1e7427f8d2b09f2056c6978069002603fc6a0816d01f617942f48f6d1a8e0bc44678f03020634b469c828726360274098808b25363eb406a8d5c820713fc69581ed020634e407d8fe1119e34d47cc8d2c82db03fc6a084610add040e1a58e85108503fe27f856f018b056c6978d2b03da432a009c1031a82031422f8d4502da34f499380131a66040c6a080c508be35141088d39041e34ac1a582051a5e082c74680fb0b36061405740c58206350407d80ff1a5e031469c820d1a56060c1088d450b32082474680131d6634ca062c1031a8203ec06280ff1a5e05b469e80131a6601940f482ef0de61c8c0ff8d2b041e35142cc822309ee39fc6a141ff802634cc0818d4101f60bbc78140c58206350407d80131a6602540628d2d040e08246958f031a71058627b8d2a81ff040c6a080fb002634cc0f4815b0402080c6508d2b227234e207dc0fb01fe05820b6c0131a6607fc695820d1a720bbc0818d41040234bc07f816d19420ff422e84398526381a0b6c0131a6601940818d4103fe34ac1008d2f01fe11741038d2d012a07a41068d3905de409c80f80d302da06a47f6805104f334ec138c3f5220d05b60818d4103fe34ac1008d2f041e35142cc8d430b6609c41fd816d137d09c66a181ff1cfe34aa0ffc1031a8207fc69780ff08ba09e469c82091a5a09c40c188ce84e3004c69982e31a6e040c6a081ff1a5e117407f80b71942004c6998f551a620a2c1a4827084f3040c6a081ff1a5e117407f80b71942034c807821d1a6107fe0818d4108ba004c699815b03fe080c6508d2d1a7203ec7f741659eaa34c20a4c1490e65040e0818ca102b634bc0098d3304f234dc17180fd02c909e606980e5055e42220b2c10319421c0c698815b1a5e004c6998165030634ac1068207041e10e469c8d2d1a8a410c04a8ce11dad05960098d330dca35146708279012a002c6968207041234ac69c8165069619ba372c6e5041e34aa372c20b1a5a084469c80131a660d2c771866f9fae004c699810319421c0c3724279820632843818d31002634cc03281e90de61bd47b78fc9087209e46954439802634cc1068d39068a42aa13cc10319421c0c69880131a6601940f481651d1a082439c8d3882cb004c69981e90e15040e0098d33020634e4106820904f234ac69681651ede44d20b2c1031a7208446a282790412080c69780f702ca34f43378d2d012a004c699806503d21b7484a8d3108721bca337c46d0add10e60098d3301ca0b8c21c4165820634e41048d2d012a080c69780f7042235141068d2b1d1a09e40098d3303d2039423490351fe23dbc69b86dd212a068c6984103802634cc0f480e701a60bbc0818d2b040e083c1008d2d1a8a34bc04a80f702ca19bc69b86711b321c741118593096936660098d3300ca07a43be8ce188da11a46a389298bd234f2337c165020634ac1008d2f01ee081c6968095041e35140098d3303d2039c06982910cde088c2c984b5002634cc177806503d2197c335902f1a8e43343a4466f82ca040c69582011a5e03dc0098d3305de1c8c46841659b32040e72180131a660d2c17781e90206059469780f71c3d040e0098d330e0a3f2414980131a660d2c0f480e51ca2040c07c8d310873068c69b42798406083469781811a55007e8648d3e8027007c0098d2f02b6080470e8ca08027007c009821304f2328415181831a5608341d24279832e007e009801f02e1062607e80f902c334bc0ad8ca0803f09e40c486fd0026058469c82a11942007c698416183d2083410481611a55062636b818904f232821c6c2e105a241ba13cc2a70025062600982a5054234dc69880f9008905c61528d3682cb08040ff8d2b1f2634b200fc0f905ca338416891c2802705940098ca1003e05ac069808e802705941008d2f032e05c40b282011a5e03dc030820f1a8a083469c801303d2034c07280790dbe40fc3a78189050a4bbc11d8d351a6242cc81d8d3708da117c1928d470cde35020c4c17502c905c60b280e501be036401f80411a6234ec11d828506a605c41d84165802634ac2f58d4702ca09e40c4416581a610e400f85eb1a8e34ac2f681651a790626695801303d23284721838d01ee)) (q (ReplayFast.packedGroup 6 0x34f48808822819b04ac69682cb1a7a03340fb91fc819b00ac0128013019a03ac1d48d2f1d3a03e46a384851a6e11840f480ed057e34e44778d33025634b404a8c98875303e46a3873f025634b40f580f91a8e07a401580250026033407580ed11de34cc03280950c4200c437a87bd07523f8456e43a9825634b40f586ab11de34cc0958d2d012a188401580250026033407580ed03d20afc1d48d3885970b2c69f80f91a8e07a401580250026033407580ed057e34e44778d3300ca04ac6968095025e1884019846b0f2234bc0f586f5083a3ff43de8e7f0682183c31e86ab07350b2e07c8d4703d200ac0128013019a03ac07688ef1a6601940958d2d012a188401884670a861aac1658d3d0f2234bc0f586f51fc21ef456ecd35264a18f23c8c0ed02b63a742f1d12d10463282165c5430d5603e46a384670056009400980cd01d603b44778d3300ca04ac6968095025a18847c38d4503ee0b2a2a1c013057e150c69c40f980260afc69c80f90a8705cc1cd441d80ca02547fe86f525da0d047e4910887533ff41a0839a81f300ac0128013019a03ac07682bf1a7223bc6998065025634b404a812f025a188401986ab0d721a446a281f701f234fc23282cb8a861bcc3dd857283d304bc09681e91eda34f20f4c02b002603344778d330bc6351c97d8d37262e106207cc61d1cfd033615f8d3911de34cc032812b1a5a0254310802b01ae116407c83a903d234f41658d47019a120423d8e8d1a8107a61d4828711de34cc07c81e91a6a116406b8065025634b404a862108fa11dc23f8d451a7e351c0fb85430dee1e4480d92ff08330a4c65043a991de34cc07c81e91a6a1164032812b1a5a02540978621083a34f423e847708fe35142af8d3f1a8e07dc2a186110dea1bdc20c8fc90f222b747e183a90c120d94634441d9b3235044778d3301f207a469a845900ca04ac69680950c4210746a3848108f63a366a28d3f03ee0ad49889026883b08e422c812b1a5a188400e8d9b0e6e3f843c481f7083a35141d584791a7d366607c81e91a6a11644778d33025634b431084731a8a07dc7f040f9857e34e46cc8ca101f203dc69b8e85874234ba6ccc0fb1a82056c69780fd100306ac69b42cba5f634dc1498f1b194107a622c88ef1a6604ac696862103d207dc0f58d451a5e11f4239815b1a7a3504650912d087107a622c82bf1a7223bc6998065025634b404a8621003a1bd481386f71f92407c3c88d991a8e0b2c23b847908de34f46a28d41083a00541d38d9b1a764bec69b819303d2328220ec45901ae0f9c40083fb19424ac47f642cb825634b404a862108b223bc69980650dee1e446cc80310596106669f8d4708b2025431080650dee1e44813901f0dea1ef43078d7f0752150c6a2847d08e634f46a083ab0c720f9c248841887531164019801d083a106c1d4843707b634ea6ccc459006211fc240847b1a7a351469f85430756366215fc2bf0bc704bc09685e29cff156421a484390861a4273ac4ff1a7939be8648d349cc70094015801301da03ec07584751a810afe0958d2d004a00ac0098d47057e03b407d80eb1a8211c4239846f1a7a351469f85431dca39bc7fc46ef9eaa328215fcd47025634b40fa838111de34cc0328095025e04b431081190066007401886910b8e16fc1658d3504720ddc37782bf058a184469f873f0de63f847f98287039a098c29f8d311eca094c6a286c10d5e2f7239fc12d025611b42358d451f0e34f2377c0950c42046439f902d1fe61bbc0e6846b08ce14fc69e8f7f1a7d390e37a87791f9d38de1538ca1054a45e22f9c5f30d213666992841c91df04bc09688ee9abb0a8469848ef8bce1a42310c6211aba351a310cd990c5a0f941738d3711de0b7c0188621054a0a12310cd9905da34d431092849c3b0094015810f21bd36664778d5d1a8e0bb47ae8d34856b0ff415a8ca09abb17ac47745f18be21a42477cd3305de34e417481d71a69210e23d861d1dbd1fc619991b523791e66230846b08ce350469e8d3f014220223b2c1f900c603ec36b800b0efa0bbc3a0c5eb1a6513be07d807b07fa101c69e8d430bce13ba39cc1f900c603ec0018009000a057c38390010f12200469e85f51a8e118417990268e17019404b80fb05260d147e190431dae40ec6a281f91a5613d4533912b1a851bee17a81a28dcb0a4471b455588fe004c17d93170036203a18acd33046a34f46cd873720863f243c4846b05e205e4032815b1a5e379c1f783ed1a76003c02883151a8a040c6a080fb07f61bd43c78d42862b056c69781f1204e03b407e808b055e34da0d5c15b1a5e0454157808f02f2040c6a281f1002601a42b1866f1a8e11b404581931a761c0c6988671062a34cc11a82f10aaa34f4404874126360be42c9826f1a721ccc35781aa8aab3b4c6cd87370f12379a18ac01300d2045415785630cde351c04781790206351423687031a62463c2f68341062a34f42aa8d2a8cdf0bec82a441781ee066403d42258e6e3fac3c486d707ce002403f420788d6019c1768097040e07f4106c1e91a71081e23582ed012e019c07d86f70f123a6a0ffc0fb00ce056c0c98d2f1a7607c41fa902283d303ec1d08d2f03e23f743b2416d85ee0a941924149852a34c2081c0ff1a7a056c6978473021e040c6a1878f0b4a12d438186711a62) (q (ReplayFast.packedGroup 6 0x34d404b8d47050a033469581fb00f634f40318621023200943c186f71c6e1e246a08fa11a7e060c8028d2e87531aec39a41cd801a34cc0958303019a34ac0fd807b1a7a188408c90410e0e1e2424381cc825700346998d3902560ea40c48d3705ee121a1d4cd3900f634f408c80cd1a5604ac82087070f1207ec31081cd90e240f2006c41d039a34dc1d480cd1a5607ec3108119090e003481e43a9819a34ac08c82f505f234d469c834b0362410213ad3031a5d007e01880970132007c69a41cd819a34ac0fd8621023206240e68ca102b634bc13a8d47075212160c18782875300c404b80991a6a34fc30f872884eb06240668d2b03f601ec69e862103eb4bec09a41cd83120334695862103f6387a09ac73125d60fba07cc0f903ea351c09a8d33019a34ac0f986210056004c17d8e63039a4c5c70f8ca0839b07d46a380cd1a5607cc04a807b1a7a018c310845908f6120423a86f71a7e35146a0878907560ad41f340f9819a34ac09a8d33069234dc07c81351a6601ec69e80cd1a5600940158013039a34e413a845908ba446c0758e9d1942200c69742759a6e062406685431a55073607c8189026a34cc0668d2b1fde01ec69e80cd1a560094015801308b211740758d41021e3a746508f771a5d03e60c481f51a8e04d469980cd1a5607cc03d8d3d023200cc00980e9060e0c0469c8d3506960ddc07c8485039a11a4231845d0a7e351469f8d41086a195c82984c9209107d609a8d33019a34ac0f9809500f634f4310846b0ace18dc69b818903ea09d4650834b075234e231bc567019a34ac17a86371a69159e09a8d33019a34ac2b38349090d159e0668d2b026a34cc1a4827580f634f423580cd1a5607cc310809500c61bdc3c486f51f9204d469981191ff63ff413a92fb002a08d469b83e71a6201dc377448780f634f40668d2b02320094015801301da03ec0758d4108e611bc6a284871a7d04d60de80cd0062159c181863d050a0cd426481348c7b1b9c69b8567060618f40668d2b03e6025403d8d3d00c618842f58d47054e11ac1508ca10efa34c436b818700891b9e01886e7054a3e02373c095019a34ac0f986210ace0c0c31e806300f634f43738d4108ba1bcc7b793011d091b9e2b383030c7a02540668d2b0c4200940158013022a03ac22c8ca503560e84511463d80f634f40668d2b023200940158031002603b407d818901d6350469b847308de0a947c08d451a7e0d042434567819a00c42b381891a6e0a947c0833506b1159e0668d2b1a7217ac6a3812b00f634f4235854383e6188404a8119207912160668d2b012a07cc31080631c8501ee03d879c883b03341a48d2a87530be417f8d371a6a0e2e0c482911fc101ee0668d2b069201ea165c2931a650afe69c8e951a6907a60668d2b004a00ac0098d87022a34e485f834b1a6504be1a48d3280f701ec23e8d45019a34ac22c81fb08e2350407d81190c4211dc69f80991ff605e406b801d1fda281a03dc0cd1a56188400e801300f635040978ca102b638740878d2f01163fb40f6828704fa05e42b38d32825f04bc69b84c9019a34ac08c81e909e635140fd81671ede061c0c480cd1a5618843618d330be617d40988d471a5a11b446741e9825e34dc0c484c9019a18842818ea103d23dbc361879c825f01ec6a080250056004c0978115101219bc862824080f70334695862101f60b2c6a284f31a860ea4650838b03d23a842038d370e0a3dbc15f8fc90dba34cc03d800704e90ea60ad80ff030a34ba1c5c2cb1a8a13cc6a1862103d21c147b78fc9080e1b742f682151a650b2e07d84c9019a34ac310811903f6117c81e8095001a34b469981310be50afe009812f05ee1e641a141eb83d601f210ac2910dca07ae003826c83d30334695811909e63a840b1412f819a34ac08c812f05ee0be417a8d331a7234d447281b19fae248a097c0cd1a56188408c80250056004c075931701da04446508d2f030207b47fd80951a5a04c40998f6c825703340d840f98e221de410a40cd8c420464019812b025a04bc6968095019a03e40f48d4705f60c1c18083051a6e34e469a8d3303120ddc03281eb1a7a13fc6a288431a7e295c2328fe483d703340f48d4705f634dc1828d33051e0c1c69c83011a6a1bb406681e91a8e0c146998065025634b41838d39060234d41bb823905f634dc0c480f901d20254310811900661cbc821902d1fce409c16281cd08c6183c0f541e9819a07a469b82f905ea0bdc69c8d351a660afc397834512450afe0958d2d019a07a469b82f91a720bd469a837705ee34cc11c80f901d2188408c8033205a3f9c16281cd0c1e18440f5c53f086a34fa0f4c12f025a07a469981eb0be634f20f5c119025634b406681e91a660c0c69c82fd1a6a0ddc07c8189012a18840f58ca100c211ac3798ff3039a14fc3bb829b06160e2c37386ab0d5e35041d28f491a8907ae06681e91a660c0c0ad91f083d3033406a801d03d20a1c148881283d306240f58d4508da07a20fac1891fa24bdc69841e981f201940f441eb83d611ac73a41eb80ca062407c81e9819a04ac69680950c421bd47e481e91a7203e40958d2d012a40aa0f4c2ff1a6a08e46cd40f9819a03a406a812b1a5a1884012802b017e07dc0f581f51a8a34bc69c8c9d02b63b3c1818d47194234dc699829109fe) (ReplayFast.packedGroup 6 0x19841fa87bd0f36485c86b41eb9a7a0ad469992f51a6207ac6d342b582b634bc14f8d3f01421984173862d00d2117403380fb0906004c153817b0e9a1d3c80f8289035234ac0f686f525b62262144c45d1b1609e20e6cd3d1a66073469882350512351c6cd81eba0864be20e6c2e300ce03ec22c92f51a8e11ec2408d3f1a8a02641d582b52042003400981f103f634bc695815b194243dc3c387891f921b8404081eb02f20732144c2e3061611ec69f84811a8a0ad404c80fb08b20a24650803f248a429418bc1f11a5d0c4e80f83e6860707ec0fe932a81ef03dc1a08061001a004c1818d3705ee479c3cc8de486070c2c29342ff9a8613d46a242c1a65a088a112c03f01da105c03e8d2f052e044469b41e985220b8c0c4800d002640fc8218081042a05e475081cd868205da0d8c49f0cc215ba0b8cd2b03f242e2062c0c51a65059e2e085e082bb00fc1738189104601f469986d700da413400982e70582208c69a91731a6504ce0998d370906057406a8e9d021e34bc65085eb1a66059c69a816305c6065c0c48341035e0cea0b1cd371a5e328469981631a560b8c14d8061031200340b84167826634dc241815d1d3a34bc0878ca10bd634cc0b18d2b05c60a6c0308189001a059c1a0817181ea351467081f11ccd059e0998d370c5a120c6478d652061058e1a4880282bb34dc23a801302ba350c0b3817101d6027c69a81630e8105c66a1806900d601bc65081b71d4234f41ff883282c70a3c6a18fdb051e0b8c0c4816282cf062416f830706020c1469c8d351a660d141478fc302c7410c7f5874d0dae0c4c1688d310e0632840ce808107fe24a20aec66b08ea12d469b85a50b5635146978ce103e217ac699818900260194171828f10ee399c69a8ca1013e0c0403480ea826719ac23a8013022a06ac2f585e9194234cc69e8061096212d4149815d1a8616942d58d451a5e33840f880f7032e0de469d84491a7e04cc04c8d2b25fa01ac7a8415d85260ffc0ce815d1a76112469f846307560f9c11287891fb61b8469a807f0df618ea0aec041074e004c0ce8293215a01fc69586d700d61dfc06180bf07cd04ce0c180f7052639441ce8d3882570bdc14283551a56061c2f68d3d002617ac6a3879906f203dc74240f981f22b4208ccd0b1a5903e623383ab0efe0fba066cfad1a59030e08a866e817f028469f8463125101ee6508741018603240658e1e803f0c141838d331eee34e2006c03300f634f407c8d2d026204cc006845908d611a42318d471a8a34fc2a984350c3a1a42006c0f91a5a03346958621023200940158013001a351405f81671a8e007c24080eb0256350474e90f1021e34bc69b8ca1030240da095c0bf001a35140b38d47003e04ac0668d2b0c4204640ae8d2f03da12120aec171017e059c6a3801f001a351409581631a6601ec69e80cd1a56018c31080250056056c673912d194234dc36581b10f0e1e247e486e1042a057404041b180f634f489681671a8e00346a2817102b632840668d2b0c42018c05f812b003e1b2c87b917d1a7d05c60b38d4702c634cc0068d45004a00ac14381711a5e056c6738ca1052234da0b8c0bf02ce351c00f800d1a8a04ac03d8d3d019a34ac3108119003a07b405b81710f05059e0068d45017e04ac07c8d2d00f634f40668d2b0c42046400e80250056004c0b38d3721e235040d88287039a34bc0f680b719424c5c08684791fd234fc0bc80990f05073605f800d1a8a059c69b80cd1a56058c699812b0c423c0c98141b1817e00346a2802501f234b40b38d3721e2350403d8d3d02c634cc09580cd1a56188409a81ed1a5e056c2f1416780f634f40b18d33001a351405f812b019a34ac310802500564bec09a81ed1a5e056c2448ca125e6350205fc1631a6601ec69e80cd1a5618840e680bf0606351c7818d3905f20bfc69b8d3525f60c5c7ed8d410e6e1e247728de71a7e3d1469d40bf81d2058c699800d1a8a03346958119017e03ec0c48d411a6e07a417a8167036234d2181c1631a660334695862102320c1c1808d391a6a07e41a590d4839b058c699800d1a8a03e469680cd1a56188408c85531a7e02640e683031a8e0c1c69c81f921690c0e0e680f91a5a00346a285531a7e14fc0b18d3300f634f40668d2b0c423c0c7748d390c220bfc69a41cd81d200346a280cd1a56046405f80fb0312350469b81e905f60bd40b38d471a6a1bfc3c681cc82e305e40468ca082c7058c17e8d35012e188417b8d370312033469583031a7207e408c8171090a34ba0e6c0f91a5a01ec69e853f0aa6405c69f417182b632840b182f71a6e06240668d2b060634e40fc82fd1a6a025c06a800d1a8a188408c878302f24434750416382e200346a2812b00f634f40668d2b023200c40e68ca107fa0fb43c287891ede1b841d482850682061c0b143a980f634f41fe80cd1a560a1c0c38080839b03e4696813300660074012802b00620a9c14285e7253505c60068d450256033469580250056004c6a0848908e634bc07581ed021e32840c0800d1a8a03e4696807b1a7a0334695862102321e0c378809907f234fc69d85531e8904ae012802b002603b407d80eb08e63502006c031001a34cc0958303039a0d0414283a9031205c21d4c0f91a5a158409581cd068200c40068d33060604cc09885f10752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34bc36b906480cb0bd469a82f91a72018c650800d0026073c149806483530eac1d387dd1a7d029e09381331a8e019c031801300da0a9417b80a7217e43146b4809d014234d46968d3f0c2223a41bb8d3906aa0e840d98a2310a1066e22484b0830b11ac7158d9f047234c437d8d3482db018c65083ff096a16ac6a1412780ce34f40098d4102da34fc0938d35013e431485f8d3300d634ac0318ca107d21e2437083fd01f6061436882ef1a720e847879090830b07b40fc8274824f0acc0b68d3f1a7a018c6508d4107fa019c00981851a66179c2f590bf0c56049c6a3418580c632841f487871f920a4c7ed416d9a82019c00980a1217e34cc69e816d1a8e0bec07580271cde11740318ca107fa03ec174843883070bd4192416d80c63284178829300c6328407d92d68293018c20c40679a7a019c07480631942052419282991a6217e413041499a7a018c65081491a8203ec1fe816d08f634fc1f487890dc202041d18d2882db116469e8063194205246a080fb07fa1b144368d471b3634cc0b68d3f08f2351410391c282db116469e8063194205246a083fd01f621b43628d471b3634cc03383e9203e1e240b6879b0dc2197c0ad849b007200fc21d8165a1d634c20a4c06701d24222033c06319420a1c15582a51a6234cc01f81491a8e369c39b8feb0f121b5c0ad80671a81056e1fe93048293018c650803f026615046a04103a65234ba07fc28d046a00fc98282590e561b7a062c17902ed02be173902680cf11bc7728d3e80cb4094696406382b634bc0328d2b00c607b40338d4101f602bc14382af054e0ab469b8d331a62060c986834921561ccc8218fc91ede1c8c3a6815f04460c64005848d0de902be0578d471252056c69780651a56060c0ad8d2f00ca34ac0338d4101f6031469b930d08ba07b479d80ff1faa40da07fc0c51a6e4c340328d2b00ce350422e815b1a5e07b407d8f3b10e102be0628d37261a019c6a080fb02b634bc0328d2b03da018c2308661015e34f407f8d43030a4a9c86740ff9a7a019c6a081491a664bec0e681ea815f019c6a08461018a34dc98680fb02b634bc0328d2b03da018c0c180ff1a8a166411187250e3a1d3c3be817b012e002c1478d35015e34cc1a092ee818b056c697856300ce350407d80651a5607b4031810d018a351c2308f55011e060c69881b5020634f42f68d3306920bc431990aa8207019c6a080651a560f8c0a48525062903160338d4102b634bc0098555043a34f414f8d3e80cf200403381331a8e0194695815b1a5e060c2f680c480cf4c340c481331a8e0194695815b1a5e060c0818d4508da07b469e81ff00a23cec69d83a707dd01960328d410e0604cc6988d4700ce350c0d484f71cd64bc48748d3d1a6e0a9c69d901d1a65019e0328d410266351c08780671a8a11b40b287031a62056c69780690026066c2cb827908e206ac69b829504461c9438e874f0f6e0e342b88d350d5e3a5469c427982b634bc0328d4100ce35142cb819b0266351c23681651a7a07fc0288d3b1b921e1439188010447062411141ff8266351c3818d31021e3fb40458287054e0c52033c15b1a5e040c27a806682cb056c69781f11a8a1e3c08180678336350a032c15b1a5e01940f88d4509fe34f414f908d1a7d019600980651a6e0abc0c9810d0ac6019c10e81ff1a8e351427a847909fe350c984816480cf056c6978d3f053e34f427b80671a8507fe2b080651a6e064c69d815b055e158c1448483002608746a381ff09ee203c6a185b30bda100455c931b1a6507fe22f856100ca34dc0c98d3b021a0abc14480fb0906056c69e83f5074e0f9c3c2901f0f761e6c2b8849f0c6a023c0ff81a90b6623ea10ec47b05f64c5a033cd3f0906019469b82af0326043469d845108764c6498f406585124c340ad80fb00ce34f410e817901fe351422f815b1a5e05e4111871d0f6e03fc6a2930d061605bc27e85710d5609e43be80651a660e941538d5884f3025c04a8d351a5a1cd41d2421d9a5e03ec24184f709fe350c6a285b30336117c42288412109019e0ad8d2f053e34fc006821d1a7601a40288d8508ba019c07d827907f6350c0d4904b1b1634c414384f10096092c69a427982b634bc14f8d3f043a34ec1d78051014211740338289261a01a407d800d002609e400790a70efa351c38e879708f6088c24c8179086e05dc46d92bd08590a260ad8d2f0b32166c17f427982b634bc14f8d3f043a34ec02883af08ba019c986831301f61c843cd90270446126447d819b086e430c6a1421d88ba019c986815b01f6003400983f5074e08740d4904b02ee34c41a083e70f0e407c7e49027052a42ac44585231a6508761fa845d261a03ec10e8d33051e4bb210ec15b1a5e350c2cd829f1a7e0fd4241815b054e0284034800d043a0a54698823b201e013c01b80d5011a0edc970905d036908762da8ab882930a9c0ad8d2f053e34fc1f1821d203e09e469b814904e234ea0a4c069001a01448068d8501ae08ec0a481ea84e31174138427988ba064c13c421d851206a4695815b1a5e0a7c69f82b51a6e04347aa918f1a6208741c38d38856b1c840ad8d2f035234ac0f6845d00ce03ec00682e7260e409c2cc80951d163512144c2a702b634bc14f8d3f08ba39ac0478d8b011a0a2469b80d71a7600843c3901f05ce) (ReplayFast.packedGroup 6 0x13ec6a240658026003401d817706a613f42f9403b95a205bc0bc8d37000e03b406a8063194200ec36b80451a6208ec02ec2a1050900ee3bf816f1a6e00ec6a2800f05ce3792007c4690efe001c0768063194201841f683ef07fa003c74e83170ef900ee0038063001a03d474e912d003f11741f6400780ce34f41f980071a82019c69e806f00c63284032805d1a660a440c48013017e34e474a8d351fb63fac36b801f09ee350c0ce912a803f018c650806500ba34cc14880071a82004c0338d3d00de02fc69c8e951a6a3f6c7f586d700fa34ec00f8d2b03e607ec6968d45013a13e427980eb007603ca05fc01f00ce02fc69e401f803e34d404f80071a82019c69e806f00ca004c0628e9501d634e4180849c818b018c650806100ca062402e8d3305c6019c69e84771a7e0a4423e8d451dba1d240038d4108fe39e46a3401f803e019402e8d3305c6018c1c58ca080fb01042019304800f04cc03e8d3f1a8e019c69e8471002601bc00380f91d2a34d4308805d1a6608e400f806505c6018c6508291001a3f6c3978737205a1e343bd82c50c72197c2588437083614fc0e180cc800f01f469f809900ce34f4238801f00de019402e8d3305c6018c65082910312004c7f082bf003e019402e8d3305c6018c650829103120184006801320723ff4003834106963ef40628d2a81f334e405fc1f903fa483a03ec05d0026019c69e806f200e01941858d4700fa0c2469c83b50142007c69982e3031200347818d2b09fa13fc12586c1006e00e403e8d3900ce34f400f80650312017469982e31e0634ac27f8d450d5e07f427b8d4308e2018c650829100c2029c7de88d10e4e228a053c063033a328203ec0671a7a11c400f806f00c63284032805d1a660a440c480131d2a34d40538fdb10ee34ec7f580410dae1b942028d4309ee13cc69581fb1a89007e00f80bf1a81007e07c8d4500ca017469982e30312018c650829100fa007c0b88d3900ce34f4037846108b6351c69f80a1193902fe00980671a7a01bc05f8d4708ce34fc803845900ca017469982e30312018c650829100fa007c0b88d391d2a090205fc0f91a8a019402e8d3305c606240318ca1052201f400f81711a72019c69e806f017e327207cc06500ba34cc171818900c63284148807d003e05c469c80671a7a01bc009845f08da11946a08d471a7e0c1c803401f80fa34ac22c80671a7a01bc03280631942004c66c8d4701f2351422f84651a8234fc803801f0c92425c69740f980ce13cc69e407d80ce34f427f8ce11a89019e03e805d1a660194171806319420a440c4800d0026381c1ff8d4301f2019c1a080fb1a5605dc27a81a7062e351207dc06700ba04ba033c0671a82018c65080650312017469982e3052204cc6a38e0707f234ec13987370ef6428469f846f1c12066c30786e281f303e403ec46308d234fc03e8d4481f3019c6a0806500ba34cc171818903ea01c203ec0671a8211cc0318ca100fa0fe498a9267095d01f60338d4100ca017469982e300c632841488189104601c60998d4680cf017469980631942019414882e308ba06241fe8e0680bb018c65080650312019c16f83051a8e0bf469a805d1a8217b469e83fd00e234c41859179262634ec020829b00c632840ad86df0e9e05ea038c03f052e0b443d6807c80bb2b4403383051a8e11ac17e80e900ca06240318ca10bce09f4140805d1a7e029c69d8041074e0fe40388550814f066c4828e0880bb351c69a80631942102c308862b00e22af41fc8d3b00ba34c41688a8880e3018c14d8ca080cf01b403280631942004c0338d41200e34fc2f68d3d0536019c6a0806d00ca004c20580a71a8a11cc8b980eb1a6a04cc6a3861100e204cc6a3847300ca018c65084b5262a05746ae888c80e304cc69a81890cbe01c43138d310542225a053c0671a8201940318ca1001a004c05383ff0266350c6a380f9060607c40fd8d2f1a56069c0bb40f985ce0eac23180990312018c65080610a42409a053c4630132019c6a080650312018c65081331a8e0b9c84e806319420034009830303f634ac07c81770dae05e4040406780ca0c2c0318ca10bda34f42f58d4722f2019c14d80631942056c01c8041007e059469d406780c6328436b877f21e5019669b80670f3a018c650829300ca350469b806700de018c6508013014e34c40938d351fb63fac36b816101f634fc05080eb05f60be46a38d3908c21c2a07dc0a71a62049c69a8d371fb63fac36b816101f601946a0806700de018c65080130816116c3858d3905f203ac2f285e90c56351c308889682c30ba404b80651a8234dc03380631942018422c847d0e1608346a2412781f601946a08d3700ce01bc0318ca1002643140c1907f08ee197c69d8d3f0082100c6c840a780ca350469b806700de018c6508013014d03ee0328d411a6e019c03780631942004c14382ab054a34c469980a7814e1b5c7f582371b4e34d46a3847f2189029e0318ca1007e03ec9829095080e061c0b08d4280cb34dc03385ed1a6619c403384710266351c009806f218a34d417680a700ca0c92053c23900c63284009828705560c6c1378d3110123fac01f809d0dae34b4832902504e9019e0318ca11a7a019c09381330ce2351c0538d3305e206a403281a3064a34c4143803f046a0614137816d1fd6)) (q (ReplayFast.packedGroup 6 0xae4492400f884e18a2006c6a524e9002e3468356801336940c5819d0329001e1838eca800b03f4057400380120d040078d330006001c00287f51a6a0c7c977400580c60014001800b000d002603180050006001c004800b9a6e045c17380708013003c699800300121fd469a4009802234e40078d33001600246958063194200146978181000e03b400682431a1634b48588039007e34c414e825e8023001c08a8d41001e34cc00580091a56018c65080051a5e060400180cb018e03b417987391a8e01e436b87651be5003e001800d05de34e408c80091a560d2400182e91a6a001c1718d370016018c65080051a5e060407690b1008200fc69d907f1a61002e0318ca10596000c00583891a71002e00180cb00c63284008800b0f550016001800702224c3469b4003801234ac00380ed00c6328400180c9001e00140098e9c801f005469b806319420a440078d32800b018c69780091a5632840078d33000a1b5c37e8feb263a201a002cd2f001e34cc0048d2b00c632840c08015000e34dc0768079000a1b0c7b78806801f003c0014015800603240048d2b000e03b40318ca1022a3504009d14b002634f4230834280270024695806308d601ec6a3400f8bda17ac03a8d3c8017001c11d828701a2033c0318ca1001a0d3c1d8829b1a7604ac69b4003800e034406780631942003400580031a66003c1438011069e0a6c14c8d371a6208ec00f812b1a75004614380091a56001c076806319423ee469882971a6e045408885ed1a8234bc05b8d3c801f002469580631942061c00780091a5607cc696800b001a342a007c00b000634cc00780091a56001c0768063194201847de8005007e3fec698834100b9003e00680950231000e0318ca1001234ac0c3800b0006004c36b40038292001c0768063194201e40088003001d004e37e80091a56003489a81188023001c0048d2b03da34bc74e81fb1a8a03b40318ca1010244b420393271a79003e0078d37001234ac0318ff11941003e0048d2b000e03b40318ca1022234bc0f68e1e80170024695800701da018c65080611a7207e40088d37022234bc0c0800b1a660d2c0d7800f1a61002e0048d2b00c6328400380111a6e04446978181002a34e40768fb71a6200fc0098ff500f2002c41f401380c632847db8d31007e001c0048d2b022234bc0c081151a8207e40768061050e3e0497782451a6a40ec81f84ee802300540318ca100220a5c14880451a6208ec6994011800e03b40318ca100c200246958d3903f2004c8139043200200ec699834b00ca0044472403b802a018c650803b007e34c402ec23b000e035402e403b801234ac69c81f900c63284030800701da4054009c0151a720024695800701a2018c650800d012e0264001800b1a6a34fc01d8d31047a4b8c69d804500261b5c37e8187033d01961a5826c808b001c06a806319420a1c14882851a65004e00380ed00c63284006801300fa01e474e8102807734e40318ca1001234ac0c380631942002c0048d2b03f2001c07683470075005600a8d388077057c7e98044802b005404a8d2d001a004c0e74015801234ac0fc806319420d0400a90131a6d007e11d83b0802b001c0768063194201840048d2b03f2409c8008341001a004c0888d2f0ee64512007c00f204e38a47fd400f800e04546a080091a5603b40318ca1012e002c69a815f20fe3dbc69d86dd1a0100260038063194200240888d2f032e007c699806319420a4c00f8d33001e3fac00a83411f8634d40038009022234bc08a8d4101aa018c65092b5076608cc278826d1a86031c82d401f80c632840038009022234bc00a83551a7203dc69a828325690056009800d02ee001c004811100c60054007877f000e002408a8d4100c632841fe801e802b06ec27b8d3c801f001c00481111a5e04546a080ed00c6328400680130dae003c69980151a8613dc2788d3d048e0ff401d8f8126520a1c040403b800e002408a8d41022234bc00a8d4309ea35142cc800f1a661c7407680631942065c1604015800e018c6508009001e34cc36b81111a5e04546a080ed01a2033c0068407033208946808d311a763edc11d83530761003e36b806319420a4c0038009022234bc08a8d4101da018c650800f1a8613dc69e83fd032e0202007c40703320202004c0091a7a13dc6a18d37007634cc171806319420a4400380ed002a101c6a08e9d001e34bc391819911a100560048d3d09fe351427b8d4300c6328469b803b1a66001c07681e90e421e6c0078d4108be16540d8400f801234f427f8d4509ee350c69b80631942001c0898d2f033207c42cb8222801334dc01d8d3305c6018c650829100121b5c3bf8feb001e09bc00a83ea801f002436b8d37007634cc171806319420ffc6a184f5001e3512004c063194234dc01d8d330522001c076800d002600240bb817901020ff474e81628013018c6508d37007634cc148800701da0d040048d4509ea350c1ff80a701010026171806319420a44003846900ca07c46978e9d225a056c10a8009071d019600380ed026900ee69b800701da033c0318ca100c20034009803b02ee0d541a98d3905ca0a6c0328d3d00ce1b5c7418a67032e3514697846906063a7489686cb0006056a033c0651a7a34dc01d8013001a05dc1aa8d3905ca0d4c2f3800f0d22) (ReplayFast.packedGroup 6 0x1584237835d1d4e0e043fb887f124111c622c840708df0d94236d0f910c511ae1ec840500de01b403580690a7a00244128833056235cc02e43d988b201ac034846707b220cc78780090b4e101c49843d988ce1014037806d00d601a41ec805d001211b441243d988ce0384068806d00d200a40128019004e142c41083f907ba0f6412683030592453c792862d08d6169c2038ef308db35cc158446b88ce0e942d88f0f070215fc847446780d601a411681b288b321ec48d8069120e01b4202889b056235cc012801902ae05141fcc06f00d232ec6fd8df707f23302202c36f050e10ec1b0840508b2235a20dc22d00d601a420d90030365118e2968f1888c3439491c807c88b70a641498eae88b30e7449a443b8032009c12f4405880a0a4c76344399dde101c779440388063342211d14d0ba9107629b841b80d601a411681b888331a943664417877a1f5a203c06f00da01ac367440580d23b1c14583ff851e33ca1a4c06d00d637841a48da287f7038c068909687ef0d9451343f58f921f4c3b387470eb601021f7c52d23f50fb6311862906020eca1f5c6a51ed5040e08192d50d7907660ec8d0887d3070464643e786ca2d9a0efc36516c5076667881df03b235521f1c74705b10ede1a39290876b31e46098c48876302a400143ad8a72051413743ab8a9e11e494f43a9a45e33d21d3c4cd099600da1c7c50b0ac24392003c6bf0b5e001c2d6438d995e41dc2f0438b878248f21c4c16d17ad0e1e35086a717c909c6396826906ad011e1388689008d0de61fe90c686ab3adc6bd82d31d810d2e2e685cf04790ad615a8a3902de17347e643478a26143c58e434580d201346c44343898a140a19dc0031bd60b4c6f7431980c605144ae43179ad6000a18acb0906c62632189c5770ab50c261e18954860f045425a430595362a8c2878a96837f06fc83d84e48607114c828844c85ff19b479242fd8566370a17dc08505610bde67b868b1b290bd66bc8e5c85e708642888714830b1dac3b787a30e321ed472e81850b2e4882178c4bb03821a9c0068d8d0b2e0262177c49522b10bb6288850d12a50ba625e820705bd0b9609b80ee85c706a433c885e85bf12f4077852d046608f41d684e285af143c72e42038406338a168c33d14c50b2e2b280fa858b160487a42c192c2329c09e8a5e857f0acc70642bb8566241207dc1c101f50ad67a7929f0a090a9606d928d05490ab6512814516950aae51f814517950a9e7c59076854b3f1c87d42a19e9212f4281429f853e04f4716429f93c205144af40c18a5203046d6429d86e227ca14bd12f0fe50a363e387bf077e123c2868d830b46077c25942898ada362c978845684db13142c4909f04da0a140e485ef0a1109d62ba8274850b13142c488d3213d0a062b0917084fb06f42b087f320f21f8a13dc5f306b509e60e38ef084eb13144698e4484e7136c6bc816c84df35e419f426d898a162484f86bf04d71a4412cc209197d09367618575011216c2122c4f503923912060cec30aea0302121c6411d7909061c187e2847b052c0a68036800f044c00341f983fa07e211dc4231de908e61168e0a846f026c86040b18b9602c20d0c1a1201108ce2968cdc844b12f46624223866a4a5210ec6a1249d08561cb9234841b0d949394207866646f20ffc2f71d89016e0a7815300b61f5a0fdc227074907e6179908a80bb017468c83ff07f60fdc68b405d80ba07e420284011a3907e678a84071a29017602e8f1683eb0f142878d2683e71b3442f87cd0cee21d20f6c519236e1efc3e087cb0ff6454443a41eba43602020f4c7c7092a1efc6b292390b39073632390d28363217c34e867d117d06be141824c835704dc04c41a9838249920d3c4810cb906962df8d94834701941ed419f827e1b520cec5312305001e23a80068337380c003817c80af114c02b9112833306f476141978982019492d4195877a18c20c5c5850b063e5435c864b045e0e9202ec05d1e4506263478333039e211a0c2c14503c1060e2eb8e4b02d904c60988088830302a479b82dc82f7193c1f2412d825a0cda0bbc62f227a229a07cc0f91a96353a0b8cfd90b5d05b6195833e82cb1a7c27a86be82c70e0458b416187062c520afc16f1f66013c946922280eb1af4312838100e905762c4815b898a35d20a4c2570f961d4c09ad1bf0bad04ce2db86771ef61892097c511028204bc0a08d8e825f1a1c6c6412b97e22ffc1e08c2a824f3cbc9524119897e109c6ab84e88223109c6ab4103a5aa338c32540fd8b06196435d40fb9f3e03de40b87690f6249641be40f381e603dc56440f98146352c70d82d71c4d03de56280f3077e2aea07ac2d705a63ac2079d0931589033608280b881971a9c3e340c98c82434a063c1a506b90316135835c817f08ac7d440b784f60e4494540af8afa16cc2388506814f185c78f837a8133358c7d14097a4fa47746174035806a0b24167830120c50206287885e80fb124c331407b8c821af203cc3d109d101d6159837a80e319e433a8d8c809f016402781b680cf04fc6c64065806600840a74063828204f452d406196862ce42498b2880bb34642018d1e808b35fc15d8622803f01b400f40418656095c70a82b921c2077419f403b897a33da01cc0a91bbd005634285b7079e3654274824f2331004e3168f248023))) (q (q (ReplayFast.packedGroup 6 0x1f3c3a28603156e44ec86c9207181216dc17e41c5804e04d410f84bb0d3e142c04882e1038a0bcc26b813f163a1ea4195825723010b864be8953069a051416bc2f502d90b46004852f1cd1087e60389c1097629240e0869f0a1646743cf83630f5e2d8c6dc8546826b2ee45da8b0d097604d477789a6826b095c0a0869f0a1646743d287a90f9e1d6c09a41c580da291c1768953028236320e1c21f1ded009e0138bf717662fec600921100da22042b08b1904ae290c36681a90f9a1a0c2eb4027838607140138c0d09762c8412b82d705a21afa16bc4bb05ae2da412b8381149e08e40e0816d1ece2c5a16bc25711020b462b08a4f04720704168402782c6070c0e28027181612ec1b28b671102158458f8a4d04ae07040a282d18a8e449c0b6402780da009c58d8257148a015e36681451f2e05b2013c06d0976202c36982bd072a220486985610c5a009c6b286650816120c18583a500ae113215ec06d0d521d6c40587cf06ca2bec12b8cbd14c6134c0b641c580da2ed45df84bb038a1a545a383951c062f141688d8c838b002446f806d0102217c5db850b1cd1070e6038bb9183a306c25d890111fe01b4405880d0da61e9c1fc8c19038a19dc34a8b631102434c2bf85610c5a303c93a80271aca1994669850f05ae125c20a841305c20af48cb8049038507161f1862d03890fe61b28d0d16c50fbe91b802687c701b4040885f1aca303c285848302410d9e55a8b5d1dde0d9c4dd421f87c61f4a071c21f01c63a7a1d5cfab0c8e171c43c8f4f075618046d841c580da02040be8c0e82c70fbc0b181c517de2fb43018ab307c309548b241c587de10140e28bf724c20fea0e2c40507de0fe420383e10389106e9158bf8880f10141f7816317fa467c25d806d22463bfa202c3ef07f210145fd43f997762ee45d983e11769058e03683f917d22ec45f388050ece058c0e08a4082c701b493a856111021afc0b18b5a87f30fbc1fc8bf717662ff45fd81c58822376415c8b188387070c0e28fe287c310441e283e087f30fbc1fc8405078a0fec1f783f9080a12ec1e291c5078a01b46118eff228e370493b43e1999a48e41f04405980e306425d915f1e610fe65dd8bb9176a2efc20883c509760f848d1862d07f1100e316817c87f7471460443f982fa2f121d5d29f07561c3a1f7c17b1e9e37142e3864f25890f662e3864f0c550dee1ea88e309d102ee05d80a500aa059a007c5c7001d0dae6009263183909ae25f86bb0d7e41f4689861d04d50d3612b89c086930024384433b801215e46de800702a108e67328c00835b14b470c41518af21aea071c5cd1471037e159801281a30d945a3406f8fde01f2036cbc10d4e1a8c5dd86a5176a01ae3278ebc80531afc35d83810c5a0dec3428616804f1a947a140258792138a00cc37115dd002600c8091001100660a8800910a6158401380e301a201b40358029004a006406f860b096a14ac777840702aa0f7403783f907b205fc41c882d10960f0c19e834c82a3002430480df8012214c2b0843880df3b44419402780120064013843b0c12099a011c51914c5002600c80250046053c004802300de01b4035837112623a9c85e889301be142c28240df80da01ac1ae8381004601bc2fb862d211d01a635286308013008c42a800900da01ac78783a106ba385a011c41b08c6008c06f80690472230449a8ea7080e0e0447c892080d3118c01180df001201b40358069004a00640ab81b304260e841ae81ad0cf21a542368150835b01ac036835d0046143c03784b70ac2142435f84c511ba1594462415181be143c6c680e18cea19fc36a40df88c621ec06f800900da01ac03480250032246c0ab81450366119c1d0802306ba235c004840511360c844a1890707f612541a440df801201ac03483a3037100260d6800901c2037c00c8025029e10140368069004e3c3c41282b10bfa099a06fc0df01a216ac11840e1835a00242858483080a0384109822d07f6008c23185a30f7e1f043d087fb0c02226c42e888f1c721a72070c06b00d2009400c81b308c6055a004c06b00d2009400c80e102a2053c004885481c303840a8c06b1e320542070c40501c20344036806b00d2009400c814f1e3211644108009056202d4414883910663cf4289833a8473146428788f2835b10140368069035a0dac1f7841d11360ac4034823900da01ac8f48403217a13a220ec069047201b403584590562100c27490bd1261100e013861287df06b41b58025003210740a743d980de01ac0348cd5199e100c71f436b835a01bc035836b07de118c25e8f190a1614242b08edb1e1e0d941ec445986e220921f7c36b035a0fbc06f80d110aa08c4787436b835a1014036806906d6226c158824f08b2118c8f44459826e01b4035835d11d63a9c4a38381112601bc203856102da1d4479686b70c5a17da1b5c023035a01bc0358463097a0dac28c85090ac20d941b883d980da01ac416835d1d4e0e043fb885886d7118c01188330a3a11bc1b588ba835b06b422c806b00d211ac0db850b07b211bc1b288ba88df01b4035835d1d4e101c1c088f912150f66235806900d606cc10983d9036e142c0118459080a01b423784711d4e0d7420388a107021584349881c88e30d94442446f88d601a403581b70a1601b41588d7307f201b422c806b08e2) (ReplayFast.packedGroup 6 0xa868bd911683bf009c5138b4716c6034426484cb054215845b18b47144e009c5b584c909320dbc11681df15262d7c19091f501f5132e5b18b47144e132424c8a27168e08b429b92d303be364c2da81bf16be2bec5ad90b7038202a46b344c996ba01b4195814515f6095c6c74171897a05c225bc3bd03c314a432141719b5a14a40b8400183c200040f242a18a164b4c2d785ad045216a4712912105410af628591fe81a3009c03682bd01a2309c5b48bbf149e127424fcc0d0937079c40242e583be126a0f3c3831e5a1d9c3f1856103ce2c5a16dc5650d69079e0de907c83bf12fc969822d0a6e06fc2da855d2362109c8b040d1857a0d9406881df004e01b45b58b67144e079c1c0849905b62d8488b80cb0d9a201428588170f9a12f41728b5f1c321f5c6ab83bd2362109c4538b6485cb1ebc0e085650d6232342a491e30c5a0acc2058d8116c90b6e5b3806d045a14dc2da83a509060c2c71841e796d60dbc1958b670d26289c45c806d05b6142c24c82e5026e127c5b080cb0d6a1aa43f388170ad215ac2cb85950e361d6c33486b303ce0cfc1739046893f4b4c2b08f9d15f6052440b449d83820a5a172cb6b144e38645af80fb0aca36b45b042bd804e0b9490880d1057a077a172cc27184a2da45df82e50ee224941598e110c5a18bc7068c2285cb01b435442dba22e2daa035c6510ca603aa013c0270ffe01aa071c24b059d01ae0718c1d05ca009c5df8b21149e11b403582db18460fd62dc83f50bad0b6e48481038c82040c03dc3231f3501ae5df8a4f16422fcc16d8c2300f601ac606407b8a7e01ea16dc32b015216e415c82db087a1d0c1bf87d5037a070430d8c0d08161c5a21ec5b90ed61db43e687450fb21764870843d0c35126e1b189c681c7038c0e682e481c70b941b2836f0c022a4a03dc641097a01ec35d88a901c5125e23883a4891b0ae492342e5804e1ffc172446f84ae05b21f3c1c1168d0bf618f831b01d5030e1ca90d301860e92172c2e5184a0f9c1728a4d08de01b4354875b0e8e20143b390d3177a2c7c020864f18410b96013848d08de01b4354875b05fa2efc23682e502d90bf61b2802708de123417e806d10161b4c24b83951102434c31684810cca0c2c0fd83a5045608b424d849f093a03aa24fc02d003621bc45588f71e16099c6ad88f0893b0e5496f449b91be2c3407591950cae2eea24bc06d10161f3c354875b168e2bec12b8cbd02da298c1de813723ad0bf61b28a2721a628648ca82fc891b11bc036848d0d521d6c24b89c7027a11b40b68bbe892f01b4354875b0e8e20143b383650932125c869837112fa010432789c289330dc44c9449786e2269a246ca4f06e2254a244c7c90faa491a237cc1b183a11bc036836506de2d8c55d83951102434c316848109120c2c3f54489920607ec1d2822b016e03aa243c4bd08cd12161de8f6a800f001c35d447f983a167c607447b8c9e1b0223bc58d01d511d61b18a9288e30e5400b841488df30741b889c088db095c5904103831a040a1d3c1070171002600483a6800f002400343a980120ea21a5c00906950b7e00482de85d3002417441ff801207fa11ec00904790a9600482a4833700240cd415f8012057a0c4c009031111ae00485c888cf002483a41038012040a061c0090185118e004929a88b3002468d443b8012331a21cc0091c011076004871e882b002496a441380124b6a203c0090c9510160048d8487f7002495e43f98012497a1fbc00925190f8e0048e94876f0024380436980121cf21b3c0091f2903ae00480ea806f002401b434d80123caa189c3c513710bf63278a4a85c315e488f927b0ab50b5e1e28a4084df162445e41f58d9a1f343d18df8838b002407e871e831747dc043831282c71efc3f3846080eb0f140fa86770cf23c4c2ea402784da058c01380750c16062c1b381c502c6009c03a826f031700240c5426f8c1609bc5af8361156d09be16b826f06c2182c1b18eef12d109be1378a2685af3c34168426f96c20bcc7778992838b002401380750c16058c5538361168e062e064839521a6490c326866b0cda1ab41d282030e0104be25d814104de467203ac02700ea300400488f506e20d941b789bb16ba0d3455a40758012058c0138075031607141db812f031a0b84287910f181a24240e0810309520c8c339862d0c820b5c61142e18012062c0c68c0511fa291c08181c109520c8c339862d0c82304416bc5b906563c820c5c0090a163c34734412f978a2efa03ac02700ea3034323860121a62adc1b48b5e80eb0bf416b802705fa062c25d83e300ea00240368a1910d2291c12b812f07ee0dbc1708cdf064228221f1c90307c5062e0b1802705fa12940c58c071636291412b814506560eb40b683bd0eb2115c38c80a303ce084c2bf918a83170bf40c582d7983a2c8411c825705ad062e0b1802703160d9403682ed144d062e0048f0d1102062c86943e380120dc41b2836f13822d8c55d834d8642337a17ec06d176a28dc176c4bb22d5087e1c088c880eb01b403a81a8838b441460741358b8e4b1a03ac5611179009e0138075026a3bbc4dd413586da180c55a4075804e04d460d8eef177a2c7c4e2832b0282095c19f875103061d9c2db85b91842193c03a4135804e3bbc0138135043e071458d89bd0656050412b833f0eae)) (q (ReplayFast.packedGroup 6 0x12262448ef688f73714454847a8cab195c32a80ea8e630ae4310c6db1ee61882397cba1172e11845b9472b872e4b7a394ca11141e283403a8a0a8e4f2b340408ada86ff0dfc39d872585661c8e2058e3c8e43094c8b140559bda015238fc0a918611c7635286a7162101be0378f52842b085479e47178d4a1a9c4d6445387f2114a38ac50d1b051bbe28d82ee8b1f12442c7436b8dde0daa297c52f18f9002600480368e2312542488a508dd318a431186571e79076e37481db00051c3e35386a317bd1c2e5a091c516791b3e79f82690d7908260e9820904161afa1ddc6c30d9d0d2600d8348801300241dd4349805e0f749614035869200d401b42fb85f603aa384c06b0c491c1e2db83008e0b46c46af459f8d421a94636447f88fe147c2cf470393aa278c03a89f28e0327f44ff862f140110ce4fb83c313c109e6219827885af290c16b8a48862726ec18989c08d1316dc8b141b18cea06c2297cbdb05722cf2219c43325d214bc87344d198ae1a245e444259016360c77f87cf09a100d601a84248df738cc6228e4e88571a8484d43bb88560eea377c6ef0df6314237fc53104e90c0631483010c451bee1df83c318711bbe1e083c318591b4679486d08c8b038432541879952061c07c459f93ee167c4f544058c8a188a022c4050c8a0112019c0330ddd1bde2f586248deb195492846f38d4a1a9c5e946f18d4a1a9c5e746c7990e459464045e58d42179211dc23b0d8e00da377c42b1de1109621286288ddb1a9c5ee42f395b22ac4575897715c20bcc50b46e78bda0ac2235c0d7060d069e0d3846a8dc71b8c14c82931d591b96651829309bd1b8e67c828b1a0511ae23585f68dc311cc25840d781d2035c19246df95ae14544ba432da2660cb401b443f887e37fc6fa46d78b8e22da36ac6d512ea14644b646d58a3e146c57446d1984a2fcc2498c148d9f27144dc8493137d1b2e2f582b08d871b0c4f7849113991b1606780db06491b0e247849513a11b060b384051c791ae620286288d6f0a2c683461b8c362dca180c301059104fe4b18a871512280c09f8a808d6703c4842428f8d660a3c1498d108d67341414d8ed481cb035407282308d632c3c5938a1b164a1c544bf46af85360a641498ea48d1b11cc2d740bd822a02f209fc13f0d170f0c8ba88ac8d130ae45974687891e30fa338c491077e3582337c80b0f9e0f0c2ea86831dfd198672092391aa50ed660983b517fd196e351864a8213116405ac3f7116d015677e83cf1d72456c02a80b501ae042421a8f8e8cb300cc0e7464b80e2217a321d059016a129c2da46419c8e3bf46ca814b029a116231ec3bd0c7118ee2ea868309b118e629686428c6f14c400346358c2e2712319caff1cba2c0218cc0a90c65018e18c806313bd18ce24884468b1f125461944778b1e11da03ac50f00e9172616285c88c57009c60f46278982496a0d4c6a7035118863518cd283d7143c0f540998d4e02620c4c335031111061df84408aa31a8c7824347868e4a42217c05322b50d1e94983470a322cb20acc52b085e039c0ac85508c3f0f0c1e089ca8a5f039c297461d8a26147c4f1461b87862db21dac6990769185e289851f13bd163628c851f19f9067e35386750cfe1a8c51d8bc7033e26ca20ac6bd0b1a10522e7c6a30fd2173a309c3711329184635386a316a5182611681ba8be708642d145f18376048c0dc44df89be21846558e488bdf1a9c3518aac8bcb1a8c62c850f18ed15be114856e8bc71a0c2ec45cf8d421a8c5d541718aea05c2265cdad00ca132a2e6c36506e226822e4c58102e1140e29685028b670d941b889648b5712f42ab855d0a46162c65f45a986ca2a4a2d3c15300051696701857f118e10522cdc67f09a9165e34c80d0885b3c9471e86550859007e00f83568b2b193435e4577879a15da2c1c1bd1c29130e261825d04b600da250c4a10b6115ee07280d3064915de2df83d50a410ed628c83b48ae34b248ea456f8af616c2162c4bd0a520b122b3c5c125090846108859082d70e4c0b545638a5a00ea2adc4a9094603aa2aac959139e02a44c3455380b6386224fc6a7093d154683e84790a55153e1b78ae28a9306d40dc804d1e95150e29b8a588a5f37c464b907c8a5712fc6ab4527898a162c941452581a6035c2c840198d3239b41b9801912dd148e25f86908a430d34231451186de2bc20b5c16b06b9141e34783530a11140e28184e509c60f2411e450389820d3411e83d109d5132e11284ca89f7254427244cb87b6190a0eac4bf0995049609281d489df220424090d2800f15fc00344db863e0e9226bc37113b505a619a8168899b196c32c80ea8997469c84044c986de2bb2263c6a10d4631fa24fc6a317b1029e1c080a68933093c09b816c88cf0e4c0b587ec88370d948bd432d898e119a172c41b17cd077e317807c8357124c318419f8a2e067a068c02700da03446138b69177e293c0ef8c150356127c07bc383259615940e080f6835703445b48bbf065a06ac60e41df949e2efc0138c27183a077c24c82e5181912660e087f30ede11b638c82399b5a14a432181370001077e19681ab80da08e42368d8e81a30d94068802700da2dac5b18b47144e077c5b0849906de2a4c19091170a1606ac5af87d715f60ef48e341ab80da0b2c1c083a5042606ac6e3449996d6) (q (ReplayFast.packedGroup 6 0x10f2081cd6f02050c8e22e8378830b05140c242ff8cb245ba16ac4e715a90b3e32786bc851f0f148c94279897e1d0c13c82ce84e32cec59580751661092628c91b683ff3c4449341bb8bda141a07fc513077e03fa0cfc68d0b690566408923d021318b465b41019dce059c2b3810881ff03fc3fc869d0cea486a07fc7a10b3503ee35386a3178d011634c80fb008a03fc056839521a604040ac850b037608cc2fa928a82b3142c6a8816f021b4a2c95f85f50a09040607d88e1015b040407f850b008a03ec08680ad033e20d495d81590bf217f40ff41af8a3206ba0ffc4bd0af6035c91f859102e614042df818907e2138c1ea8036835f147c4f9410987aa0f34084419f8bfa067a0accd5f1c321f5c1d78158833f011407f80ad021a040428580fb0bf215ec0d740ad821a04042fe80ff0a1603ec05686c5017a035c2d685b503fe0e841ae928709ca13ec7be40ad81fe142c056410d82020c2c07f8045021a49dc30e86a30492185c190824c821b03fc0228101061603ec34c819f188e17948a485bf04920ed419083230219067e07f80fb0a16067c08042498c5e1faa0cfc22d04e20abc77d4101820203fc285804501f6067c12481bb906a12f40dd84e28493067c0808045049203ea114c22925c909266d6822503c2053c01581ba833f040407f850b008a03ec973819f035f08cc07491691abd067e2fe828e820317f40804127845a16d42d784730962043c05f870d0561040634c80fb008a03fc0808c471aa20d1c5e2832b0b7e1b6c1c083a5045604362f0900d024d040607d80ff0a16093411682490b6903fe2fc85bf0202011407d8699257606242fe86c501fe15dc77040ff820217e407d81af0bfa02f402283a705fe434c316872b0b7e4aec2fc830b0ba21a6436283250872043419681530a7a067c3f585e90bd6018c1f38ddd1bd6330c7028de31bfa0b541fe80fe865b06cc182d28107190bfe0d788e101f50b7e0ec8887194647b426f41af81f616fc0808045257606242fc81af222e17f436282df25490a9e9698543022a1b82138c22d02de02d42989073037102b61d180ac836705bc0d941bb8b7e15dc0718188820303ec2df81bb02020e548698881074a17842f583d506ba4a1c27a8f7d09c904062fc86990bfa3b8415381bb02020f541e680fb008a16fc97382ff07ee148c13881d3031208f401b834d21d90bfe43780e8859f1d0c6f842a781f617f40dd828f020317f4080428f845a14dc2a1824982de15220ddc0fb008a16fc2fe81af072a434c44086cf074a158410980cd0bc217ac7c592e906ba4a1c77884f517a235f40a188e11ebe0a3c54241af8bfa01142fc869917c206bc1de8ee0835f445c406885f0f4e19e426a9152832716c427685b483130ccc0d74117865a00dc34783f10a11038e1348f5d059e3cfc07182490fe213f41af40e9897a14b40b7923e818f031c15840b5845a14c40b781b4808b03ec77381670b8201141e683d50169031e06383a4808b17f4074804502ce03ec34c81170326049e2858d51054e295208bc69901f60114074850b02ce354490e8f8b054e06ea080d117254903a60b38f8b243a01142e080fb0d320a9c05d85f9095a03a408092b7064a0e7495a80d31e4a370c0e7862d0bd60d74943855902de158409341018b82059c77381010a7a4ae426292e7197e06242ac805109e6045c09a822b00d504060b3860f0376362c08b80e505923c946be85eb143a0a3c6f78e051bba37ac080874a822f3b9c97283a5022e3d640358f248377059c0dd822b201a29520ddc167074a06ec7ac80510d81093696681eb8a2e144c738417b86de25ca022c04502ce03ec2e083d51dce0f3405a404581f601140b38f8b049a03a2022c0bb0b82059c77385c51f16101417f8045224a4a5c028817b07220e7c7ac83931e4a42bc075417b874a022476140e98b82487407486510ca635b4164862882a31a943538b4c81f717f407d83651ce603ec1b285fd0d3217e40a8915d06de16cc5028a9f028a1a8c32d850b060a3704552862f0e9e35920a8c167077a03ec2fe869906ca0dbc54b8a05028a05443b2830501c207aa0a8ca971526054428991171549054607e864f02f605446b6476586de480a3a9c0a91af50da61b7836506d103ee2fe80fb21fa0dbc1b28a9b152a281453c8a93091e2a44353863d0c610da654d8519152503ee3a985fd01f60dbc1b4420f841e15221b4c7650b660c7496985430a6e08b42a48017041f083c1b440fb8bfa0dbc2d992d3045a15841d288cd02e20e041b28a99140a2a9407d8a908ecb0d94550473f8e7e3c923a9c7530cbe150c70792d308e612c406a8115045a0e94466839a8ea717f487e44038d4e2ac21f3c15300c6000a19dc50b06760f9c1b28b6d0a262d6a1f3c40306ca1fa45af8b5d144e12ec1f38f308807144c2488c41080635923a7c48314b11d365cd851916cd1d261b28b990a322d923a1c06502b11d0634c9070849b3b0c1268e0f039d1cfe12588a9256a0e9232ac2270456195204bc4ad0d4a1a9c64f80971799166e2cd87c68c6b102c3168d7e8c2f18d430b851717fd011690e80448e7b08dc356461d8c3a300c28b89c885ff4ad417f473b985a02a459740e99e4a35fc16480e91ad91ce6947835a8e6f193c79246559dce195239ac9e70822274a399c52d09cd) (ReplayFast.packedGroup 6 0x6c203ac09700d202d402281af00ea29fc12b8023156501d60228069012e02d40f681af00ea1a9c15d851900d90aee531825714f501d63e380750fce1efc531808504ae118454540758a16146453e880d0f2a1f1c3f386cd0f9a3e5c03a8257232a32f48b183bd0b6e1a1419f813705aa01f431684eb0e522b4c8e488cb007106be59a8ac722ca0dc4572896d035e343457541af8d421b348b18f6b1f2e1a141de83c5067e06bc56741ed816a073404b8069008a07b415d80850a322aca15dc04500d2025c05a81cd03da0aec042851915850aee05a804500d2025c0e681ed0d42445c35485190e8e29f450480a9232a438415d8abc83db2cd45428ac715d6283c350803922ca0acc4828ae4816b025c03480b5054e0dbc0f686a706ca2a420f6d15d02d2031c3b287c706d2058a05ac097054e01a43b28045016a22f42b081ed004d0c4e35086cc854f0dbc1b28a9482d30da488b40c786de495205ac069012e0da40424097816a1cac02280970c0205a4153827f072a434c277816b018e18b4327830b063e127c3f5893701d50a9e18980b5008a025c0348601054e44443f387bf054e1a5439743458426050a189c097016a01a4022802705cb146488c42a790be1a9c1b28b5082d301a402280970d3211fc05a82e5110215840348045012e0c4c92e82a706e227d40b489b0862702d44408561072a01a40228097064203241d2849f0426050c92e42e5812e01148dd42a786e2273a04bc0b500d2011404b82a704fe0e5494582a2854f025c02280b5054e009c28c8069004e0ad62858285056a2f443a491b31ed249ba15ac64f19ca0ad41f242a7808a01a405a809705471634013429d86ca26420d7c1370e6506061b28612812f02d404b8a6304ae06bc1b2818115f906be02281ae83e70e543f641af8362009a0c0c27f072a4a2a04bc0b500d201140c0860102b209fc1ca888106ba158427a826d012e009c1b886c30915060605a806906e233f20b4c6a706610566531825723f102d6034804502b202d40b48c73030214643154181808a30ec639837113f21804641849306ca2e945ee86a71f0a122a0b4c6930d4201a402281590c02217c8ab850b00d2011405a81810a1601a40228159016a31bc60783650b1e2e5c718827f19ae08cc18580c70e0a11f4108415983e601a40ac82a700d207cc0ac81690a1602d402281af030314640c041af967606bc60b82570cfa40a20d7ca6b1676095c054916319221a9405287d718c105a60d7829d0a3a27220acc1f302b21464022850b016a01a40b481818b2e09fc0b5870501d105a602281f3016a142c25e81a282b307cc28580b506ca01a40b4815916e2243405b8cd7046605bc23e80bf08ce03aa0b4c6a1101a1b343ca87cd00d2180414385db05ca0d9402281f30a1602d40c08b3716062c7413f838b02d605a420584bd1de203a20c0c6a104ae32f40c083bd07820c2c3eb82a30b2d0b961b889851a1e32f2153cc370a322fd2151d2e701d109c628c859683e7445c0f98e21165507ce88b8a6304ae2c8c0d8c1f3078206c20acc371139902d605a8069008a1a6437d80b5008a445c5388c53028a19120a5c5b702b102d6034814b016a1a643509148816b18041b2814b00d202d413882a3185214645f342a38a26143c5f5427180d2202c3e7869904e2142c256834722f605bc12b8cbd017e0f0405c8a4305ca1d4a138c699078a32f41a3420fa22e46820bbc6990835052e034911714c6095c13840b580d2011434c8d51016a0dc488b89f8816b01a41b891170e05021688b919114c501a605a808500d2049e116816f0a62152452c40b5810a180405a8068810b01a44708045010a054c09388c306e215544fc8003222e033485b92d8824f0114042837101fa049c160861d13c603846c141278d42445c8e3927881fb187c18940b5845a14c405a8efb024e013415182a702d2055a028c34500a237c2042c529099501a6107804500d2021407e915d0a86120c8dc88cd03c20ef40a5836f06ca49540bb8a9e829714dc6e3814b03c21b5c69183368747144c2cb40fd80d201141b78365152a0f5454b4085a1fa01a61078045010a03f42a192d30906158446681e102e20ef4034915506764682034c3a306ca0cec5858a3516f601a45ca433b8d260cea1d1c365160e2e4412b83ea86771a8435a8e31057b0e041858fbe81fb011404288cd074502160228365010a2e041ea8b72810b0d94107804507ce0af407e80850fd2165c19d85cf238a07cc30d40fd86ca011407e8b6d17122bfc3508257059f3dac1e0859681fb0d9402282cf16f628d407e8b0a87fb45b43408f6a859f46242cb42bd970a2ddc5188b0701fb0f140a2825722ee32f2042c0fd0c9e0b3c1cc8471057a02143738134800f142c00343e7808a0d941b88995063a0f5607f8596875f193c0be431d86ca265a18dc10f09610af618f831b002e03aa107c2bd0c92191c300820e857b180415e80fd117a3eac2c28471002e12ac20942bd857a0c74107d0fd045a005c1b79255222e142c52c820f0b5d0af687e822d074a0e041b79255102a0af488b43a38e82445c28584ca871b0dbc4524323851603ca0d1c4e509f6068c2714033897e00ca148c291064506262e58188804b130401242b588f20ad21bcc6a709390bb635282ec86bf1a94932432d84ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1042e8827b0a1603841308069004a016c25e82251b5a0b14321814f035e048c90a82a508a509ee061804101c2445c47092a481c3030c02083848187010406189d9018601c602083711c42260450e807101c1030e02085d101860a8c061805b1102158402083710e2e388442f894d130625ec33c81a88187030c02d804106e209ec1b8850b04ae0e2c35083428717095c28589e90d4a0d0e1d191c684f7261428c897c80b709b425f80410186142c70c84fb00ca016c1fb83fb024609ec960410986de0dc44b140c582463cca061d117008238848ef40418082049c02083df0a1602fe11685af14b205bc05b8efb21b60312042cf350555010605f83d5010a142c061810d17aa010403ac8050f5e042440b869b06de0e2c393833d22ca3dac8b184d30b6e1a0c5698075159d01061b78040821b05bc86983950219030e0b7869b0a16174413080690686158420286a108562054405862d07021f3c9558cb106de0e2c0618a81028a280a061c36f071632f48ca84d315a5021605f85d104c201a404290d3072a13bc136928b19c61334327822b01861cf41d2422784ae02d20dac0b707d502fe1ef850b07aa102435580bf036a04dc3508699016a095c1a341b582de06d41138f35247d02fe285816f016e0d0c05f85870b1603aa204c50b02de02dc05f8c4d08ee2202202c26d18990f7e88b83d5016e0f7c1f5c395110211dc11584da87bf298c71083df067a01c459843df9c42038459843d58ba2013a1d1d25701690e2e2e8836f016a2cd412b850f15010e161128dad029e0cd40b98f3282931f2c0a491af197909de1998276809f013c281833305063e9a027c4bd0a5a05bc034804f21010c7625e9285063a118a1bec16f1ca63bea19dcabf07862b520bdc37102f50996016801b04c90c760a7862685db0dc442d42ab817e0aac28242b7816e05bc296823319ae02fc1f9843a85570fcc0754271856e102211cc5c70a4222dc34784fa82ef15c48a084508107020c1fb40e190be298c19e80e082b31a8435382ab192902d636691c122c502c62c890531ced010656c850f15d5008e1b282390ba202d402080b102b2008c285817702a2174431c8597077a146419d4177884e357a0acc27106f902c611c8177008302d4058804102a2217c0ac880a808308e41c285d10b2e0bb41be831d0c22202c36686a90e8a3e5c3b881e916aa28c45d38041160d0df62e88b99169e28b46ce83f516050c76137838482b31f3c33b863d0ba902c6058815114c61b343d18257067a18ca058c0230162057430885d11d7a0744316840b0b2e18543378b82816302c451a8b5917121a9c0a2864a816b08e48e780b502b10bb60ae8022847302c4176831d045a395c176850b01620c7411685af0ac208e41ea431d86e220bc1d142ed81620bb41c5837c85db02c411c8151063a08b4176431d90be19e41b8831d22d6253a1eac151146a2d645858b950352095c34191628747001c3a0438b845a395c1c2c0b11c422c2a1bec8cd0e810bb672b8a3517120bb45ca42398162008c37f87410af236f446381c4823314dc2da40b186ca046405882390d4217442cb863923960ef419dcd9d1ed508e605891cf222e02d628c851d132502c61b2911700460cec285822d1b2602c408c8543090602d411c8b8f16022e4412b881a8677046405a837c81630d940118119002e02d41be80b10a8508e62a1848325a61584350833b0d5228c45aa871b047102c62e4850301620fe21bed1d10d421aa438d8371129e264411cc1c1047107f6350880d0f6a1aa43b8871b0f8e205c0e081a901320df42a681e503fa0e143594119a22e05dc1b285d10046445c08c83710a16129452c83a306390b3e0e08f08823304641b8850b0d421744354875b059e29640ce8597090615848c4833b17090b3e4cb899112f2253c150c32b04ae051419f41199b6a1fe408480b5859e0d9405a85d102320a8488b850b1abe1f5c2cb874d08160ef428c840f1731046608c802285431a6415042cfa22e05a62858274816b008c30090fd02d2129405a822d14b218b42d8850b1cf5046634986a10d32202c42f87cf023245ea15ec4950be5046625f842702323bc41de80310e0e1752084c7c71df2095c38e40b5894a15bc786807b0ce60c0c20f836680eb2c4c08483de8047174403a80b506ca01a41278b7100462d6a03ac0b500d2093c1c582cf016a01a41b28b7700ea2dec0c0c72b1e7a371203ac18100d2093c35086930f8e1f9c40b82bd00ea1a148b142bd8a864b4c24185610cd20af47ce407586ca01a412780751b1d0e2e1b28a2916ea2bf41fa8b48859f01a43008260856b0ef439940b5859e0fac1ea838b00d2093c5318597016a0ad21c5c38b23c10f566e08069049e0dc41b28a630a160f544c843eb80d2093c1f543d58d4e0cac3668f6b1f2e0ef41e283c107a90fae1b2869916b21a9c81480d087cf348c53243d5867e04dc2758b5c859f1a84034824f059d0e2e05a802685ab102c1ef42bb8d421bb213bc2771f4d07b61e284d8836318b470641af8b8e118a04bc0a921c101d6514814516d901a61b78075008a025c0d7806915c62b240f68aed092606c43538aaa836335940d8862d21a62bc20f6c097008a01d40d780690362073457841b195c6445c28c8aba835f025c02291b900eb0dbc03a40b58a32) (ReplayFast.packedGroup 6 0x183c2e88261166a0cf4005803500be0ef402d836d0ba22cd41798a81208a2a0a02dc25512c500d630780350d72002c35891db00de04ac6fb40598ba209841dd82570dc6258a029c5c70ded00b60b2835c8017094c225400580821744002800b003600ac301885711da21f40a7813d0136006c04f802d013a0884459826703b2373c6d4831706ee0e846e9405193fa020c4af400f83822322005c05100820014005800f026e36b414f400f80a2010400588e100a60e1c02086cd1f2e003c03a83c300fd014e005800507090146048800a801f2f242378b2e8017003c00580050082180c29e870f053e054c6a8805309a2038c6f5400f8c02003a026c3bb1d91003e005800500820134301829f098a054c028842700b23bc40eb800e80b336846ba81c9041632fc1ac404d9a1a002c00280410c060132028cd510a7a036c2568e04809b167c14f815300a2354429e8dcb009a014e3668d831f2e0f0c03a40518b3e0a7c0a98d510a7a171c94280891b6e025413f8de31eea450c70280e504260a1c3668f970216050c2b081f708be01441a08393074208c46f780ed20310146943928907da0ecc2f48e90809b2784625821914b9002e3ff800a80933a647478e5921fe3a4a005c60100a20014020805900920e54136800a8093016425e827f0e1e012400583910726016c1ad886706660cd408b83d100f204dc029804d02ee030c2fb83f305f9016e38787c70fce1b347cb84bd04fe05cc1a8805b2016138c09b814f0396014c27b810b018605dc18585f703f216dc8b192690cca38c424a862f1845016e1e88486801712f413f800b063a00841e8842f00f1012613f85d10552075402d8391072603ac17e82b1009215b40878fa480b709fc3f6927f048a154a02cc0db0e1e016c2e884bd0f8e1f9c0d1805909d204dc062814f009a0e74061405b877a012202cc27f0ba21fb400584f70bee18b433192690d8d0146002805100b60162089c20504024afc941410b9672095c1c4405982160e7413f85c7044622dc34783330b8e22a401a862500f2013402c86ca821709fc2e3823d063a0e941e880e51eea08c41db811308ad0146028805b872605d43f6405180a2016c25e85c71cfa09341f690a91e9e142202dc041000a014437984bd04fe1b5c11e83a50462042c158824f1e9a016a028c4bf04fe171c1038033044606bc11c8ef1234e10a402882b105fa0e4c12287ec849b171c1f68f4f026908f62e3831f05fa01ac929423b848a09fc1ad82590fd907e65a28c8914ee020c5f241a78d4e1a8c4d941698a2a125413840c5866a0312002c0050142026c015801b005a027402085d102d214ec11688ed10fa088413381d9065604dc0ab852b03060cfc969892b0d061d442b081c1245905a600280d9008209fc301893312124a2c1ca82b7123e0f0c2868168800b0014042c27f02d605bc29880b70109020e12b83f480ff3dac366833d0f9a1e8c31d40058c02001203acbbf16420a845274005836a01047778387016e05bc0bc828706820dd43b186dd0ebe3fac37e877f0ec201d413f87ed06b63cd40b583810556142c00288050ece19bc5df8169119244c485d83c712923f0c03f8e2319960fc40414117806a00dc08b83f1034d046e1eb84ad06d6036c71d8d830236168a002cc5d18b630046258919123a125489f848b1aca38c40f88569000907ce24a859d0fde198a0d6c6a703d105a61c381f482b3109433e867f1e2617620a4c1c1030a232208ec67d0cfe01b4211919a80eb01d405fc537017d042624a881a818709fc06182b080eb01d40da81ad04fe05ac07440db8da231e43438c248187093c05a407584ee08cc1f8823c80931744024870a80b7121427440498e1e471a020c5d1008200b404f801b0056026c06780db00b60124131810901863c740aa807500d220f478680031b9e0c946b5410991060dcc41540c380ea010400d805b0056053c6d6407580821744024805b02123c7441a8a62809301d4470804100b60b0c17680c300ea02842e8801b005a099c034811d222e3e447da83710091030e03a805b070901d6020805b0ba2006c016826701b2033c0348231106a445c1768395074a0c84785405b8082006c01686990ba2016c131807500d23c3430640758ba2010402d80c31e3a052403a810d0a16298a03ac01b0056055c2e8802d04c601a40618f1d071a056411d8075222d0526020813981b221bc070c52d021a03a2061c36f1105016e02d85d10082006c016826700d2030c34d83490ba2006c016826700d208b4061850b0b5e158452c84831e1a05bc46684bd1b5a078409b83bd04fe1fb440f8fa707020c9c07088b1115e1f9445a40e181c23e7c0a4881681c33aac4a040c38ba2006c016826700d20d242e8801b005a099c116809b013e4b4c29b856102de233477d87ed07020abc3fb8d7d116901c6350822680b7016c02085d1003600b4133834900d1016e02080d910de05bc0f980e88083010402d8071049a0dc4061807100b6010407088e10d3605a4350880d0d9a1e9c0248983143a260425d80b509b20ce42e987de809320143b3834104ae471c05a91630092134c34185bb0b7a275c41d883712aa180409c89ab0c2e26ec36481a903822324200877503f235920b4d1df058227a412b86a5016903860388169018501c6038805b8186)) (q (ReplayFast.packedGroup 6 0x12fc2e0852300660dec1fb401d9dde007486983950bd600b200ec0050d3e142c2fd86030bfe007402c87ff1186054c15d826100423e24144800306da1552010c5ff0c0617ec34f8005008200841ce846b006a01241a98a2313ea270490689868093014c371835d0b3213d4024405f8b8e1cb437b405995762aac576896f05de2842029c05305160a6467540498092116c35b404180b2017a00ecae306da27aa004c3cb07a60fda002c041000a002400e889d06da215c476889d04aa174430688b300f6032403f893e80f7174430688ed0d4e227412a808900f503162bd92e680ff36ac15c87c909121d9c3168f632261007600e807f0012001402081cd05d201ee936838722ca174405a8f6b018601ec1b540c394e6051462b407b90f2241431f84210e5a01ec0b583e32515027e0de821e812b051456b408d965e05145104089816a3dac09b82b480ff01fc004804101120db412a808d053e26dc4f085d102da060c3ac86830f4e025426c408d80fe02241b680090082023404ec1371b5902364c68255136e05b43ab87cf096e04ea044c041000a0024044897515ae050454682570ba209840a98c95044d02260048005008228544ba813d151a095c557816d0eae1f3c25b8cbc80ff02240028009003a010403f836d011a263204ac433138d023614f80710119022600e80050012010403f836d04aa018c4c68089011b2804064805180a226da044c6a100e220348ca91c722c604dc3da89fd077a1a0c6f889e705aa21e203fc975151a285409e807115f203245798083155d01e635086a515f209b456f407581964342039c36d13fd01ae1b689c680c70db44f8404d86da27fc906898c803b002400285d10c19002677780910bfe00247838009014217443ff801b005e0f7404d80cf01ba12d422880050d3e00ac0aa806304ca3fa406c86c5007e17ac2f385ed21a6164412a8507009a017c947801c80c70024002882711121a7c28585d10ffe22440a0888d078609cc78e888280130244004405b8f161efc0b440478d42100a01ac35906ae179c94740099dde002200ec19102fe3322004c5ff0d3e36ec01a836d0d3e1ffc00e800501ae17447358261004200d402381530af6002402d84c5048a018c08f806b09e636c42f3886680d713147228509197e3db2031c35d06b208dc65f81bb03b215844a9895d12ae354c4aa404d8ba20f5c07e804c80b72f8400280d7060e1744735804702a615ec13081d31ed60ef407e806300b60e44192810703b20c244a9405b86ba17b402d4063877a035c18384f700b715ec06b86ad089a041c11b83b91db217da023c1530ba22cd4830800b04a60a6410c8a1d196500d6002801d00421a7c00487ff000a054c735850b00e6288c27a88810bde17440a98073144607240238e4500b6063c11340219ffe17fc2bd401d8bfe008400487ff006a001403581530ba20e941ca8be104d24b94130806305123e2404692f1003a073c0ec8f6b02560b5c50f871106a9018e2e8800500d6054c1d2839504c200fc3868a2300ea017c03182c1043a256a03ac9891316263c4be8109130901ae0a985d1166a41840058253052a086450e8dbe806b0e941ca869f000a054c2e8826904c2142c023825700e600d451182891f1201aa01ac0050a162f842e8804704ae1a2401a407392d6252c4b48971028a1a2a010c5ff004101ae1eb80f31d7603d46bb405f9ba20a6c65a402180121a7c3ff802100be0e546d9888080bf1a7c00290ef1eea03942e882610a1600fc109865d00b60914433835b0bee04c42798e44808f04fc53e40218d3e1ffc0a980050ba2098400480e5059a06247ba914321de17ac2f685e721a62f8403580750042149c95c83b706a63dac1de804708ae28740c380fc80432f847ba8f6b077a4a140a9802100e6017c2189137006d01d60a98253052a0a6450e8cb880d7174400285eb21a62f842f385ed0d3e3dd48a180e50426142c02d852725720edc0dd856100ea01ac7b540758ba2050c59a405b97c20bcc02d8f6b067645945098971157a2b943778aac80e7115c010d113019a04140108435060500262ff800880df0e4c0ba835c80d70ef422b80f280b7174459a91671505016614a82991971012622d8cfa807f00fc02440539d120a4c67440498d5e0ffc677403f852a0a2c14c8cfe8017095c02d40099a1a1a7c2e3806f0d3e171c942800b0ffe054c002857b039e3ffc735846b01ae174495a80531c1a194c2f4806b01da041c01f8035217a14241088da107ae0164004403f82a600142e8826106820d7427a824517aa00fc0ec8f6b077a115c079812b05ae1c44371403f84c22cd483082df0dca138426f8ca3110e08640248469046a00fc2a080731ca9002e2e3869f001601be19982830e71002e3ff81530d3e171c94280050ba20984005839107263d640e780531c1a19442f48035217a14241088da1095a0f5c00480591f1243bc0378047143a03e41aa817f0775011e0018dcf1bae376c6ea8317008d01be1eb906103b60c8c26f40598ba20f5c130805f076e288c1dd80fd00b23b2201ac4f11cf9002e0a985c7000a1744130850b074a084c07290ef1eea0b248a186250c5218b42f485eb0816044c1ae83b7048a2f54005803500c6287465481910d5e25b489f8968806b374465a8dd71bb60a446e6400b82a6) (q (ReplayFast.packedGroup 6 0x15c00e401f8bfa007c004801d000a1a6401a8693099e164c46191170a2e2124426895913ca12ec4d8832b03f9007e2fe8009003a00141c284d680130074470801d00a6049c01085f9003a014c010806502a6019c14f802d0d42011c00f830b00120e9c001806d00e601ac71884910095002606b857b0b7e00247708fb30db241a475a81cf08ae115476184a70e1210d2004c5bf07a60f2c004846307520e741419286803f0074029802100ca054c033829f005a1a8402385bf0452007c1d28391250a073c761804100f2000c036806306da257a020c5bf250a0fe40c985b12432081c73e857d00120d3c07584570166045a00fc01d00a60084032815300ce0a7c023822f011e007c066804f000601b4039806b061e01dc65c401f804216fc00e805300ca054c033829f045e023c9428229005a1a84023839f039e3b0c020824f1f6640cc00f845722b6120c02f8357064e01fc905807280ff25d456b8ac10dbe04bc56f401f8012007a020cee100820ef456b8ac10dbe360a032c5bf1b5a089425e806508c501e68c380a51dc101b650a80a91595019e048801c8043014c00e80050122049c01040538bfa014a031c73b00c612ec38f8b3280c7019c0548bf300c6274a033c98d1642018e28a806680a70074048800511c2321460e86a114de014c6288145101a1e9c04289f70a2a3974632805784ea08ec7614053817e0e12027c98d13a6054c14f80b90762257a026c6a90eb601260b689b6808f0134546402d95f20db45004021808e2bba00ec02d004200741b88e7100f60084016801d009e00743498021005a0dc47389209000a012403691170102142c0af804505ee4aa200ec01d004200b40368ac1164201ac1288bbf06560ba46008a4f028a363a027c36f158501261b78aba805b17f40168021000a303a016c5fd000a00840168371138218ac349806d0102013c5fd402d803a00842fe8005183900860028021005a014c02b80630a9e01e40e6836f009101e61b7837112d9018e1b78ae680af18040298021000a17f4637405380c617e4029839521a6015c016802100f205ea031c05700a600b40108005039a132202bc5fd00a600b428c8005072a2204277856104da338c37882fd068a0e92029c05700a600b403180050bf21442031c02d0a320084029911706de2bda029c5fd0c02014a02bd1cb0059014e0168021000a320c350869306e227d40278081189d00b600e802d004231e400e80050bf231c2016c02d04da014c2fc8063003a001459e8251008e32143508bdb05d2314402b8a6e80a7018c010801d191601cc5a186a104a22f8c174911d0eaa05b2016c02100c6014c01685f9003a01cc03dd0d3072a01e62f5928a805b0074016405380a617e4002801d00c60a1c6328047190a0db403c8c510df62f6c537806f828a01ba03cc005235a335c0748525040a0df2029c01d0042018c1438c8b00e631ac0298c5b0a1a2f8c62d8a75223a01be69082ce80c7018c00e800515de00842fc8af480c717f4010801d000a18046404059877a3eba016c005039a3202010c02106de00b2029c0c501d1012e1b689d2805b008400e8005009600b46388b3904a201641368c7b0d42014a02cc2511896317c90086a500a62204534856117ae05140e0924d0711014e1878c7b1e721f1c15987e7246218b43178f2518e900b60258021003a00b4136805300b212545a283470d423a5c6b282130c5a18bc262873f168101661c3920c805b125400e802d21a618b43798d64805b0074010804b0b3e1254906859f168a0d1c0168b32809b0db44c6404b8042012c00e82e900c5012e010801d00960ba40264053850e197c306404d8cbe09b41c3804c80970084143865f00960314070404b80420a1c32f801d000a12f402385bf040e0dec2bb825f1dc1011e1b689f68043008400e8005008e2ba4571837112da2aa43538049110209b4086856115b6012c507404995d6445c285851302be16fc5678d950159011e01080470bfa0122025c50b05c5012600e800506e227ac0da804f18e61bec88b40478042007400285fd18e1008624a80210a32011c44085610b3a3e3488887be808f012401091cb254a011c1748519092a472c71887c71aca44fc245885f254a228c44f8a8f15b20c3418887bf231a07c433c81790efa45ac6cb40218092125400e80790f8e1f9c01090d3072a220431685610cce47cc2d04021951a125403c86a90ee22be40108ad70a1a122c2b0856515be1314557804b15963534220404b898a35d4722858315e500860028aef15f216fc03c86cd1f2e197c557804b00a6031411980e90b5600848b44053800a2bbc3668f97155e012c56587c70fce1b544ba913f031e05b4127810103be2bca025cde909320692024c5fd0091009601282f7098633da024c04921a618b424a800504da1bc46b24049803a1254002827f057601bc024817904ee02dc0b78fa725160adc1648f3510ce0c9c1c0804b167e2f7436d8d65254231fa025c00506821bec24a865f239620342458b3d17b60dd462887c50ac2159436d875f18ca31f437e8d750235012615d8495006a472c406880b0d5224e44fb8bdb0f8a1b4c3ad87710a3616742d185610aca15ac2b4818f043631940b68e45037a3234464804b239900d64fc8371190900ce35086a518cd00b62b2848a8043) (ReplayFast.packedGroup 6 0x17a000c12b01062634000808700990006041898d000e065c4af80b913fa279c0e08e150ede1c640f280010146456a003c95f017227f442b89e1009a021c4f381c11c2a1dac3d180071cb9013605c8a01009a27dc2fc87010189013605c89fd0d46095c026408392be02e44fe8137053e01544fb811d01062632066c3c1138d02e608e80b9049e036414f80cd02d9036605c824f01b227dc42b81131f2e012409b804b04ba096c1a685df09d1044e08e86a70d9903363ad811d0d4e1aa205cc0d913ee059c1de811d0d4e03444ff80b9079e017c4e980a523dd02e608989f101b227dc0b383bd12be047419589e1053e033405c8e1313cd02e60e092050f4602e2066c0d913ee029405d80cc822703644fb8167077a047435385c101a227fc2c980f913a636546a889e1053e360a07cc49302ce0ef419786351ac9036609580051346257c06c8a0101a227fc3538ce50ac203e44e9898d014a044c0e089e7010e27c400e83310966142c20b81388227193c35e8381162e1db43a280970566371207cc0d91402193c35e838119ca15844af8dc502ba0f9415989e7081644c40e08cac818b384406240d98d42174400486a90eb6012409b829f1ed60ef480540d18c02012a062c005134501c6128920680b719b41d2402186c600141b680c5004205e402f85ff022601c454d85fb153a016c3ff8a96818b180c010405b8fc20f0c02d4071812200861b881790042031409e80f880430dc40028179009617f45d1860100ce236446a805f06da008428d849501b203443508e9709163594718821b042e063c2b482e700e23f0207cc04b000a17f45d180f901c204ec5d783af1752020c5ab413b8d4202d2088c111122504e6285869f1aa1023e37a841d011e195c23b41358d4e2f22044c205011103e606b80f88263146c15e40eb880e03ac35e82f90ce500f654d836d007a266a097cb0500462c22094c0051745047608e800b000a04a208ec6030255043608680fd025620c4168410d80be04340d38131136a202c369812f12f50436095810d0bf626c2086c131136a04ac02f810d1352047489181e8823b057438b410d80be04c44da85d1086e0f0408687c310161c5c08e89ab04d60e3c38241318bfe04aa097c495025619a4187812d8c06002a095c9b7000a0a72094c3611321049e1c1921280af00fc005c967025225d40058977024e25b402b85ff0235015e353869f0a1607a402b4127904e0b42005c6a1025225d4093800b0d521d6c002896506520cfc3ff905e8253049c01a896e824f17ec0254113822625ca00cce470031031e00280c68127024c359411f800a455208dc11312e63bbc08bc0b715e9044e1b180051541015e08980530a66015a089c69f00a5043636987930f9e21d41e0814a821700143b24109874a07ec11584cc820f12347b992b2820b37041cd4101800a0d845d640fd800a2d3c07e836517ad03f677789af000a0d8c5a740879b7a03f4043822f0335021e96880fd0af2040406988c719ca021c1704101820203f424b4101a5a215e46de8115038903f62bc80e7031503e6002831481c30384584408585ee0f3c2ee84eb11c6021207ac6990bfa012a079c4ad1925021e17f808681cb001407240ed86c22e4a074c73513f9011e0238aca81cb2bcc1b08ba881c7170c2f040bf800a2ea2025c04b017d02964e98d4912bd002e00580a481c3095c5d1404b82f2012a06cc005035a2d5a06bc005004646ea068c0050e822eba066c29f0b4d012e1b6800521fa012a064c00502da2d5a062c363000a0dc451940bf800a43f410689a281731ecc3b5837e815b193c39580ad19c902de002915c816700142e640ad8e6e04d427c83b280ff00145bf80ad06c201fa056c365189502964c3825112dd026e8d58ad6803f007c574408f882a1aea045c53f0869022624080ea810b054c0a7812909c502060028023237101fe3018ace80f70c3c12981c280f31a5c1c182da80ef0acc391854a80e728cc0a28b8680db05141fe406b800a46ea033cbad00462e82032c2fd05f5018e9368aef04a22cf202fc05f000a034402f85fd00a5017e777860300af001402b836d08e9015e002899306c225a2029c053009f0014027405386de00142d4404f96d20d84560404ba4e22a8a023c36116f101060b08b08807708fc0964035800a008a016c427098a1be41598da1037a32345ab402b931a0ae44db40259b8e04dc01d8c71004a1f4c3ad810a804b12f427183bd007631c465e8b38804300148f2401f86c22e72004ce2f1319001600f807b003e00142fd85f90042002400d80cf0116049c012816f000a3b9c7da802b02ae06cc0db82130a1600b41c68db50ff23ed43e3402d928a24cc89f8908804b04e4004400580420024002889506de3bbc49d40218bfa0024010827f0c06001449d88e12516067449e83811f0500862fe827f0c06002406c800511ce24ec49686a725160e5449e82b70d26020448a401f8012007c2fd80210bfa007a010c02106de0db442b4021904e0dc444e401f800a002442780dd019e028404d802f0056006c1b8836d1276225430580910ffe12d448a815507ba11440a0843f121d007674089fe803314dc0124009801200740938009010a0072004c01d11c2007c00492a50d261a8442f80050012007c00c801d03d60194966401f803e)))) (q (q (ReplayFast.packedGroup 6 0x15c3308eef13d9015e3058eef13f501562e88027078600ec63a80c322062f7c139825716810126024802113b9012601d8c570d3e142c03f85d1004e03ec0248b8303d2315430591a48093174401d8c57004e1a7c2858917072a220486985610c5a07cc0248c5480a7144c032404f8c9e0e7c35e404584ae2f6a01dc0050076005c02a804f06d201e401d801700aa013c022826d17a21a64006810b00a607a42fc811680ab16942bf8e03073e1282027c5fd00f101160568078807701141cc839700f200ec002810501e90116701803b800a01e401d85dd008900ee03c804500aa096c12e805b009e005c1a68691066e4a042fc826d17a2017c71287c70f7e011401d885f0d2a01ec02b824903d21584059852d10e5015e34a867701fa2c0c02b8b9880f72ddc0f48b7080b709b403c8045042a1704374842d000a07fa027c26d00f201141278bd100f6001402f87c70f7e013c31686bb0ac2016c03f8519049207a4615405b8a2603fc42f867b0d2a2dbc02d8a28809f2f44041885f0cee19e434a804f1b1a48a41568afd00ae2dd2027c04f1709020e1da8513009d01ee02a860700f1015603c85f904da01e402282151f6610b45e8800502160a9c05b80550f8e058a03cc0d700f218040404079800a008c013826d0de23704172885f0d2a047c0f48b9680ef0084006800a80eb0f340714071872e1652032c51900fd00b60168dc100e900b60168fab072a2e1c1b0860115ad00b609a8c5b100a202c3b387d50e8a00b462b8bc909a20cac083807118a217f456b402d805a00145c3402d805a247c04780d301aa1bd41b08ad706c600046e2872d00c9013e227807e805b2f2406580050042205c5c3800100ee3174016804f04820a046214077849e2f2419590e30e8a2e1c03b818118ad01de48f88650db60b6462e83810616042435e407580422782037c7670f5e070403b87fc80b7051417a833e809f1a8414b403d990a29bc63880f717b500b662e807f00f22f22006c02d06de0032016c02d007a017c1b0836d1dde024400289910d4e18144d0869f0a1607a44cd403d86c20db4002803d1dde267201ec5ff005a009c777802d050e095434f850b06c20db4002899113421a9c02789970a6a07a401e404f800a264419583c3075a253a016c5ff00be00b41b6800506c23bbc4d089a50d4248344bc402d86c20db40028eef0122266a006c00506c22c24002802d06c20db400689a2805b0a1c002836104a201ec016807300dd00b61b0800514660a1c027836100f6001402d8ba304aa0f845d4802d20522de202dc287000a05c400f804f06c201ec25f807509d20ef402d4075850e01d403dc6a7005501d61b080051612094409b806f8d9a3e5c064405b879e2de42478631161100361b0800d00b6020c2fc836f00be016c00682870d3e01bc03a86a5000a01ec00a4083850e020434f8005010604dc6e3807281071a940028ba304aa02d2037c287001a1a7c02e8081000a016c5d182550d4a020c6d6807300dd020e02e869f026e01be0408005016a2e8a02ec22d0d3e17e402f91830b0215f40378609037217c427f805d010612c42b19077195e3b82041c22d000a035408a81050749017608c907700b901be2fc869f14b2043c7d886eb1dc10036777805b050e0d842988075000a0dbc1b082870a1614b45c3806f001a0e045ab8149146501be1b0836f050e00145d78b87146601bc015407b892a482c5844075800a042c5ce405b86c2001402d836f1725016e00280211dde266202cc2030732016c35e405786561cc2028c00523b10136002836f06ca2a62025c04d18da3bbc025404d800a474a025c02113d1003600685610d7d011e0268ade801b011c028802b1ae21bcc0028e03003e012c109805715be28540e081a9013200340a184b90135015e3798005009a0d8451981a90132050c25c8137235201ca025c04700a200ac0258015074a0c2c35e862d00e901467018d7106de1afc2b0805100ab00141b44051800a0d9454c8a0515220544171404b808e012c00280170091013600280ec80931afc35e84810cd619b40fd83a5045603aa023c021000a1a7c35f86bd0bd6011c302866d0c9a005c1d28261011243bc1158056808f3bbc2fd86bd000a17ac9218d710042002c0868361133220bc4d0899d04aa25e4130894f041201ec18781c1133e396c72f8657052615ec98b8cda805700145ab8361155d00760028046802b040408d40098042000600080d113fe002400e80b913fa1a8c3e387e7002a487c500401584da00044f880d113fe00244e980b913fa1a8c074880b0f2602943c04009801201342fc89f68013005405c89fd0d4627fc380800913ee35948e280590c29002605c89fd00121a8c02a86a9026e1d6c024824f0349005600480b913fa1a8c4c6805100aa021426e811d00561b341958f97002a1882028c9f7009b263405c8050801302e44fe898d053e1a8c354875b0092002412885fd12e9001e7ad87950f01000600080a50172001c07489d313fa1a8c02685f913fe017c24890a30885013605c8001000e029407489d313fa27dc00485b9019a1d72003c00713fe17e4004800713fe17e44fb895f0002274c05c89fd051e09e44f0400783320004052898d13a6257c05c89fd0d461aa438d880b0f2634940f289e1026e12fc27483bd0632) (ReplayFast.packedGroup 6 0x1584872850b037e138c974810c80bf143402f40138ab2004a086c55d0025041e2af80128207109c00940fb8aea004a06ec4c50025007e002801e81a3125402f40cf82ba004a062c551014f17f401e40a582ce0ef438a805e814312f42e383ec80b3016419f407b816a03541c1809a80e34714003405d8656041a02cc32b0652029201dc6bb0d7e18b4053402f8b12004a00dd26b0c8e22f47d58071003617e41ca805f0bfe00f43008261004e017475e807b002648cc2dc8ef70f921f443ea8795003a0f042088daf00763afc22282d3021a0d84097401b831a006c02c83668037017c038926b003600bc05080cf01ba35bc2578e4d002617fc2fc80fb000e040c01e83db091e3a8a038cfab073a191c2ff85f9007a016433984a31f5612a41f18905000e16e4351860100e2156c06887210189043e00680d2802f005c730403d802e00f2022c017008900b600b802c8057005c015401d802e007204ac0170129000600b8000802b005c00a40e1802e038200fc017003d01ce00b80728083005c020410d802e4a72012c0170049023600b808c8217005c88e40db802e036a084c017070d041600b829e80c3005c0304103802e2442080c01710f903fe00b892e81f7005c49940f7802e251207ac017165103b600b8c3e81d7005c61a40e9802e2852072c01714a5038e00b8a6881b3005c53a40d7802e288206ac017170d034e00b8af881a3005c44e40cd802e2cba065c0171685032600b8b38818f005c5a240c5802e22ca061c01718f1030600b8b9c817f005c64540b9802e2f9205bc01718f502d600b8c5c8167005c5e140b1802e2c52056c01717c5029600b8b568137005c5e44099802e2c22048c0171759022600b8a3c810f005c53b4085802e2b2a041c017151901e600b8aa280cb005c5194019802e2972005c01718b5001e00b80051752001c0118bdf168200f412b801914e6002c644837900a71bfc0094019802e29cc195800b1912489c63a86a9100a1d6c002833f1752030c07b8052800f005c00380c3000a0192003c5f9002e01b45398bdf1682002c9138c870ac630f4054801918ea001c20580ef0a5601e2032c01717520ca40058c8916820c4c1b08f9715e60cfc12b85fd0079002e00b8bdf002e29cc35380210002002c5a08f5b0d9a1c647cb80648017005c62b80090016321c3538c7500be440c0f4400b802e002c30380e48013005c6e080088017002c040cdc10045002e00b8bdf002e1a9c5a08a73007a002c7ad86cd0e323e5c032802280f7005c0724079802e31d40098c8914e603dc05f406d802e0022035c3cb01c501a625f801280cf056c0094017800a005a02bc557002501562db85d680a30efc02f403d807a004c5378bdb00a232141bc8128807b015401e405383ce004a01ec051000a2e8c01e8013098a014c5ed8051190a0e0c02b855704fa1572029c051000a2e8c01e801300a631445378c8500be31c4350828d1871015e5ed8051190a109c63e886b1679014e5ed8051190a1a8424d405194de24ec0288c710c6e008a028c05317b61a9c59e8057190201443e3880d0d9a1efc38c8f9700be04c44fb806581de14b41428137002605b40e08fcb1919014e61c8b3d14de02a40118bdb00ae32046e08c7100a6001c628840b028a0744178801280af015c02ec24302060eaa02bcc7d17b629bc137801303823bac59e40558dfe008a029cc8118721a9c02980550816344c6af85610a160cc202ac6a7101a1e548e48b3c80a732043538c390d521c6c24980130382014c3188b3c80a70ef402980a91679014e0f181e5043204dc8d684e680a329bc628814517b61a9c17890e3100a004c3ec876702ba162463e852f0051013684f801280770f049204033810e004a011c0d70011005e00b85fd0066005c0118368806700ec88b80c68047015403b4017804601ac01d802300a2005c01984bf009a03bc31c83c906ca04445d284c72229014600b80330046017c28c80c1223100ce00b805f00a21bfc02940178046005c02f80510a26461200bc03b0046005c0198365002628bc5a8880d038211b200bc04d004600ec009869900be03bc296801722320d945d2906b00cd005e01182e5024a005c011803b00260d945828a2f174a2d445cb82cb038215941c08eeb01023a1c5cf8321069607ec058404d8046017c03483e7009a0144289836503c22e02028c365004600ec028404d804600ec026820e80a3445c5d2404d80460b9402f40478782017a009c0050026016c0108001009a18f402d8013008e319459982570de63daa026c01300b60194023c05b002617f4023404b8ce2017a00cc54303c2120c0ca4013802600ec02586930d421f1c3fc805f0d3a144c5be40138076012c009805f0d261a841b28b8b0a32217a009c05f00ae017401d804b009a0d94580801306e20dbc4cc80191531004e350806916de093c3e3849100721f9c90f86630566004c5c7404d80b601340288c6b0046318a032cc6500b629846218b3304ae01240364063878a178c0f6405180a2013402ec0231719014602d8601008d013602d804d18d6016c5c983610c0e2b7a026c0510c0e013202dceef00420034096405786ca28aa001c30500050156298805c806b00d493440498786017a013c08100c5002e2e88049004e015402b800d00423bbc00540578042)) (q (ReplayFast.packedGroup 6 0x2c0034011800a0004008801380ca0e0c01640118d4e0004354875b0656051419f80050022001c3178e110065004619586a7028a00c401c400d8706049c4928e35006d000e35388050ece0024008856100061a9c00088050ece1ebc2c9865f020a151c2a281a90816035c00680e900260e041bb92430d7a18b400d803d003a0314003401d8caa0e9426d83070605006e31685510c9e001a009c32b22621b6c15983d9000d004635380010d7618b40688d64801702d408c80d48003003400586010001002e00085f90002006c06986a1004e02540214001802202b400580d90002030c35388050f5e0b3c3e388170d521dc4002809101ba090400987f2802302b419580bf01b20004061800b0196004400382b9003a07040c28e14803b00bc02680dd00761afc12c85b70d21004605f810b01b202b400080c30022002c17880ce8003004400e80ad019601cc00580d90042000411680530382007c38987510f3e33b40b68e5d240a028c127850b077a11540358167033e022a00fc76709760704037811c803b002c056832b007a036400e80fb009200a401a850b0759007600580ad0976007c2b0801c803f03640e080730a8e1ecc0028f97023d004600580ed000602fc35086a90eb601440568011007a00d40ac816d00e6007a008c003002202b40028091017e1a5c35086a90ee20e0c49280df021900460038003017e1a8435487710196000c05f8005012200440564039807a017c02481f4806f03e4003403381c217f403c402d8d2e1a9c40288190ece18b43178925057e001a009c1bd0ac2004a014c0dd11a6004a012c0250005007e061805f0015006600d80330a6205f43528637024218b479380f6801300bc026809f0d7d000e01c86a70032438c40287d90ece00b4003800305720fa40178028800700b40038009000600e400a859300361aac07a80cd00c2007a016c0390012005400c802d019a023417880dd005e11ea016c0390d4e002400a86cd1f2e0cac016814502da095c018803c8007006401c832b002a006c076810b0196002c0548047000e000c01b803c808f006c0658015021600e4195800d0236011c00285fd023d011e01c87511f2e1d9c20c92b3005e47aa00cc0e5007200543538009100a1d9c00c80d7020200340748047000e013c04784db070223240de81030099011e01c90e30fb2183c94c8381008e00bc35f401f8d4e20143b386cd0f46202c3c9810300be014492483311b0614e419784471dfe07c40788561028e102c206857309721ee40838f41037a38540554009804200046e080090bfa007a023c007082200e415c8daf0c321a0c31683ee80130024003803d0072020407580c905720cb402e87db01c61d1c04b4009801200e407180c90d4e006c023803d01d6036c0894047802a032407580e30152005c001c5c10176000a01cc021000200e46e080fc8073012c316801b015a011c20c87cd0166018c4068795016202248e4840b0822001c01c803d008a0154311404b80c602cc00d80ad10161b4c03e404780c6006c01980ad016203f4059880d0f2a02248e4840b03561f14023803d0072012c04d80690222015a031c01b015a02cc352803301fa124c05886a3000e018c85b80bb230e011464d40638112027400d80ad01661a9401980fd092603ca021c6a90eb60014092403784ae0f1419f91770eb21e9c03140318d9a3e5c19f824f0149009635286a3005e019c0034023822a02d200ec19d00d9005600e8023006e18e42248639077a1ffc00a803d014201c2011c01d002a1ffc01180ef0c720ef401e91c5000e3c041a580430a5a12f400280310a860092018c03d238a001c08480310d521f1c7b58771102e038401f92cb010e003c05c4043802a18e41de84bd0ffe00f48e280071e02140c1258dc4807f00f412b8040803b1ffc03686390ffe0ef400a803d238a001c0e38d23000a0cdc36b40158ffe0054296806c802b371c3ff806d002a177c31c40158bf206943ff8021000218e4296801d007e17f400a403f845a2964057831b037100760918005097a01d400e83cf0c82059c95791211d9a3eec0738e7f08a900762fe801c806f1ffc036401d80ee0014021812300ea00dc25e824708b217841de85f903421ffc1638015119a150c24180bd007e021200ac3bd001a005400e801f0056020c07486a7035501de0a6807680f302641288078824b0cfc006832900f1047e01e803522fe024208ece15000d0466492812701f30acc0d84039901603e43c9824f23921c9401c41178112051404d410380a2040a086c819017d041625d802d0199040e02f9196813b02c405480b280e701cc301810280e702740828dc1021a04540a280890d42027404686a90ee201cc0038011022d01ce04e808d0d421aa43b887c7102e202c3e7800500e60e0c4928697056620643168f25007a012412b81330bb104560a28086821b0274081808d022a02d43508019021a202c3a2830b013604640ee82dd014f095c0534119813a1a8435487710fe6045e0028072822b02746e08104821b02740828dc1013a041404d832b0d4e3efc1c0808d016a1b6c35480070ee200148988073056606c47084103813a01dc29d800d012b025407440418082031a042c0d30d420214041863101d100c60818301021a015c0188a6c8227011c318411180d2) (q (ReplayFast.packedGroup 3 0x1436640078002045c05c8313000b3e5c0028058800700042fe8044800300040018009000e00140058013010d002e036800b0d4e1aa43ad832b000600240028007001a01ec0208805067e00fc00f8052801b002c35388050ece01b4007805280171a9c0018009000a001c40287670f8e205c00080b701821a5c006400980e6005a003c06d000e0064353880d0e3220143b387af00da05e4001807f01fe038c25d8fa307d20704007835f0a9607bc1758d2508ca024a003c6a7100a1d9c004400380da1a9c354875b0656000c0038023018e043c053833e800f000c35388050ece1f1c40b832b00220334002807b0db6) (ReplayFast.packedGroup 0 0x2d80150006000405840038006000401540038006001c0128001022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34538 : (runProg 6 (evenMask 217) (s34538,get4 s34538 0) p34538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h94 h96 h100 h107 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),Z4903,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R Z5670 u100 100),Z1829,Z1829⟩,⟨(R u116 (R u115 Z2699 115) 116),Z7159,(R u116 (R u115 Z2699 115) 116),(R u116 (R u115 Z2699 115) 116)⟩⟩,⟨⟨Z166,(R Z4120 u78 78),Z166,Z166⟩,⟨(R u115 Z956 115),(R Z5063 u86 86),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u71 Z2023 71),Z5860,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z7383,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4491 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5214 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6812,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3425,Z7706,Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4774 u86 86),Z551,Z551⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6973,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3974 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z782 u32 32),(R (R Z4935 u78 78) u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1900,(R Z5702 u100 100),Z1900,Z1900⟩,⟨Z2764,Z7209,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4186,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1000 116),Z5099,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2058,Z6713,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7475,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4586,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1226 96),(R (R Z5256 u86 86) u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2264 u43 43),Z6869,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3471,Z7820,Z3471,Z3471⟩⟩,⟨⟨Z574,Z4810,Z574,Z574⟩,⟨(R u96 Z1640 96),Z5496,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7047,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z4991 u78 78) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5764,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2853,Z7274,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z305 7),Z4330,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R Z5136 u100 100),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6743,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7517,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),Z4720,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1341,(R Z5308 u86 86),Z1341,Z1341⟩,⟨Z2308,Z6896,Z2308,Z2308⟩,Z3524⟩,⟨⟨Z609,(R Z4843 u100 100),Z609,Z609⟩,⟨Z1724,(R (R Z5531 u93 93) u100 100),Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z7073,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4056 u78 78) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5034 u78 78),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),Z5822,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z7313,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),(R Z4380 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5171,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6768,Z2177,Z2177⟩,⟨Z3359,Z7619,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u43 43),(R Z4750 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5447 u100 100),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2401,Z6925,Z2401,Z2401⟩,Z3583⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4866,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),(R Z5583 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7102,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z4909 u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1844 u52 52),(R Z5683 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2707 116),Z7174,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4136 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z971,(R Z5069 u86 86),Z971,Z971⟩,⟨Z2033,Z5871,Z2033,Z2033⟩,⟨(R (R u57 Z2948 57) u58 58),Z7398,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4508 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R Z5220 u86 86),Z1177,Z1177⟩,⟨(R (R u107 Z2241 107) u123 123),Z6818,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3441,Z7719,Z3441,Z3441⟩⟩,⟨⟨Z555,(R Z4780 u86 86),Z555,Z555⟩,⟨(R Z1576 u32 32),Z5472,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u107 Z2439 107),Z6988,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z794 96),(R Z4955 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1911,Z5710,Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),Z7232,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4206 u86 86) u100 100),Z267,Z267⟩,⟨Z1008,(R Z5108 u93 93),Z1008,Z1008⟩,⟨Z2072,Z6719,Z2072,Z2072⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7494,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4640,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5266 u86 86),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2269 107),Z6874,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩,⟨⟨Z581,(R Z4815 u93 93),Z581,Z581⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z7054,Z2489,Z2489⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z4996 u78 78) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨(R u115 Z2858 115),Z7294,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5142,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6750,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7541,Z3321,Z3321⟩⟩,⟨⟨Z462,Z4732,Z462,Z462⟩,⟨(R u28 Z1349 28),(R Z5420 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2319 u46 46),Z6901,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3545⟩,⟨⟨Z621,(R Z4848 u100 100),Z621,Z621⟩,⟨Z1743,(R Z5549 u93 93),Z1743,Z1743⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7077,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4076 u78 78) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5040 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7331,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5176,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6779,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3376,Z7637,Z3376,Z3376⟩⟩,⟨⟨Z522,(R Z4756 u100 100),Z522,Z522⟩,⟨(R u28 Z1403 28),(R Z5452 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2409,Z6932,Z2409,Z2409⟩,Z3591⟩,⟨⟨Z705,Z4882,Z705,Z705⟩,⟨(R Z1788 u51 51),(R Z5655 u100 100),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u116 (R u115 Z2645 115) 116),Z7112,(R u116 (R u115 Z2645 115) 116),(R u116 (R u115 Z2645 115) 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R Z4915 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z5689 u100 100),Z1879,Z1879⟩,⟨Z2735,Z7181,Z2735,Z2735⟩⟩,⟨⟨Z194,Z4152,Z194,Z194⟩,⟨Z976,(R Z5088 u93 93),Z976,Z976⟩,⟨Z2042,Z6047,Z2042,Z2042⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7428,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R (R Z5227 u86 86) u93 93),Z1198,Z1198⟩,⟨Z2255,Z6835,Z2255,Z2255⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z560 28),(R Z4799 u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1584 96),Z5485,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2451,Z7011,Z2451,Z2451⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u78 78),(R Z4963 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1921,Z5730,Z1921,Z1921⟩,⟨Z2829,Z7242,Z2829,Z2829⟩⟩,⟨⟨Z271,(R Z4244 u86 86),Z271,Z271⟩,⟨(R Z1017 u92 92),(R Z5114 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2079 u100 100),Z6732,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3232 u64 64),Z7504,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4666,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R Z5276 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2275 107),Z6887,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3501⟩,⟨⟨Z590,(R Z4820 u93 93),Z590,Z590⟩,⟨(R u65 Z1694 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7060,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z875 26),(R Z5005 u78 78),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1973 u118 118),Z5777,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u115 Z2863 115),Z7300,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z319 71),Z4356,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5151,Z1077,Z1077⟩,⟨Z2145,Z6757,Z2145,Z2145⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4737 u78 78) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1379,(R Z5425 u93 93),Z1379,Z1379⟩,⟨Z2334,Z6906,Z2334,Z2334⟩,Z3563⟩,⟨⟨(R Z647 u78 78),Z4856,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1756,(R Z5562 u93 93),Z1756,Z1756⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3782⟩⟩,⟨⟨⟨Z158,(R Z4092 u78 78),Z158,Z158⟩,⟨(R Z941 u51 51),(R Z5046 u78 78),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2923 116),Z7339,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4472 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5182,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2219 107),Z6794,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩,⟨⟨Z531,Z4764,Z531,Z531⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5457,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R Z2426 u43 43),Z6938,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z4887,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z5660 u100 100),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨(R u115 Z2652 115),Z7139,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,(R (R (R Z4925 u78 78) u86 86) u100 100),Z771,Z771⟩,⟨Z1894,(R Z5694 u100 100),Z1894,Z1894⟩,⟨(R Z2743 u54 54),Z7196,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4179,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z5094,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2052,Z6271,Z2052,Z2052⟩,⟨Z3071,Z7458,Z3071,Z3071⟩⟩,⟨⟨Z387,Z4581,Z387,Z387⟩,⟨(R Z1207 u32 32),(R (R Z5248 u86 86) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2259,Z6859,Z2259,Z2259⟩,⟨Z3456,Z7803,Z3456,Z3456⟩⟩,⟨⟨Z564,Z4805,Z564,Z564⟩,⟨(R u96 Z1589 96),Z5490,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2463,Z7024,Z2463,Z2463⟩,Z3690⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,⟨(R u1 Z823 1),(R (R Z4972 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R Z2848 u51 51),Z7266,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4321 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1032,(R Z5131 u100 100),Z1032,Z1032⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨Z3257,Z7508,Z3257,Z3257⟩⟩,⟨⟨(R u26 Z446 26),Z4685,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5296 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2284,Z6892,Z2284,Z2284⟩,Z3517⟩,⟨⟨(R Z597 u92 92),(R Z4838 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1704 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z7068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R Z5017 u78 78),Z887,Z887⟩,⟨Z1977,Z5785,Z1977,Z1977⟩,⟨(R u115 Z2868 115),Z7304,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u71 Z324 71),Z4363,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5156,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z7606,Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4745 u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5430 u93 93),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R Z1760 u100 100),(R Z5573 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7089,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨Z162,(R Z4112 u78 78),Z162,Z162⟩,⟨(R u115 Z947 115),(R Z5058 u86 86),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u71 Z2018 71),Z5850,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7364,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4486 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5192,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),Z6801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3413,Z7674,Z3413,Z3413⟩⟩,⟨⟨Z546,(R Z4769 u86 86),Z546,Z546⟩,⟨Z1464,Z5462,Z1464,Z1464⟩,⟨Z2430,Z6953,Z2430,Z2430⟩,Z3611⟩,⟨⟨(R u7 Z722 7),Z4893,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5665 u100 100),Z1822,Z1822⟩,⟨(R u116 (R u115 Z2693 115) 116),Z7152,(R u116 (R u115 Z2693 115) 116),(R u116 (R u115 Z2693 115) 116)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R (R Z4904 u78 78) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z5671 u100 100),Z1831,Z1831⟩,⟨(R u116 (R u115 Z2701 115) 116),Z7160,(R u116 (R u115 Z2701 115) 116),(R u116 (R u115 Z2701 115) 116)⟩⟩,⟨⟨Z181,(R Z4124 u86 86),Z181,Z181⟩,⟨(R u115 Z958 115),(R Z5065 u86 86),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7384,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4492 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5215 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6813,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z552 28),(R Z4776 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1566,Z5469,Z1566,Z1566⟩,⟨Z2435,Z6976,Z2435,Z2435⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3976 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z783 u32 32),(R (R Z4936 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1902,(R Z5703 u100 100),Z1902,Z1902⟩,⟨(R (R Z2766 u118 118) u125 125),Z7220,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4187,Z247,Z247⟩,⟨Z1002,Z5100,Z1002,Z1002⟩,⟨Z2059,Z6715,Z2059,Z2059⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7476,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R (R Z5257 u86 86) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2265 u43 43),Z6870,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3472,Z7823,Z3472,Z3472⟩⟩,⟨⟨Z576,Z4811,Z576,Z576⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5497,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7048,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4022,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4992 u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5766,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2854,Z7278,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z306 7),Z4332,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,(R Z5137 u100 100),Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z6744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩,⟨⟨Z458,Z4722,Z458,Z458⟩,⟨(R u28 Z1343 28),(R Z5310 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,Z3527⟩,⟨⟨Z615,(R Z4845 u100 100),Z615,Z615⟩,⟨Z1726,(R Z5540 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4062 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u86 86),(R Z5036 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1990 7),Z5825,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7314,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4384 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5172,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6770,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3372,Z7620,Z3372,Z3372⟩⟩,⟨⟨(R Z517 u43 43),(R Z4751 u86 86),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5448 u100 100),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,Z3585⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4867,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,(R Z5584 u93 93),Z1765,Z1765⟩,⟨(R u116 (R u115 Z2640 115) 116),Z7103,(R u116 (R u115 Z2640 115) 116),(R u116 (R u115 Z2640 115) 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z4910 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5684 u100 100),Z1871,Z1871⟩,⟨(R u116 Z2710 116),Z7175,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4143 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z972 28),(R Z5070 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨(R u121 Z2961 121),Z7405,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4510 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5221 u86 86),Z1182,Z1182⟩,⟨Z2242,Z6823,Z2242,Z2242⟩,⟨Z3443,Z7720,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z556 28),(R Z4781 u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1577 u32 32),Z5481,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2440 107),Z7001,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z801 96),(R Z4958 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1914,Z5714,Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z7233,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,(R (R Z4208 u86 86) u100 100),Z268,Z268⟩,⟨(R u116 Z1009 116),(R Z5109 u93 93),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2076,Z6720,Z2076,Z2076⟩,⟨Z3211,Z7495,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5267 u86 86),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2271 107),Z6884,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3495⟩,⟨⟨Z583,(R Z4816 u93 93),Z583,Z583⟩,⟨(R u1 Z1672 1),Z5505,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7055,Z2498,Z2498⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z4998 u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,Z5772,Z1963,Z1963⟩,⟨Z2859,Z7295,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z316 7),Z4344,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u86 86),Z5146,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7552,Z3322,Z3322⟩⟩,⟨⟨Z470,(R Z4733 u78 78),Z470,Z470⟩,⟨Z1358,(R Z5421 u93 93),Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z6903,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3546⟩,⟨⟨Z623,Z4849,Z623,Z623⟩,⟨Z1744,(R Z5550 u93 93),Z1744,Z1744⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7078,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4080 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5041 u78 78),Z917,Z917⟩,⟨(R u7 Z1996 7),Z5835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2910 116),Z7334,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4414 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5177,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6780,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3378,Z7639,Z3378,Z3378⟩⟩,⟨⟨Z525,Z4758,Z525,Z525⟩,⟨(R u28 Z1404 28),(R Z5453 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2411,Z6933,Z2411,Z2411⟩,Z3593⟩,⟨⟨(R u7 Z707 7),Z4883,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5656 u100 100),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R u116 (R u115 Z2646 115) 116),Z7114,(R u116 (R u115 Z2646 115) 116),(R u116 (R u115 Z2646 115) 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z4917 u78 78),Z758,Z758⟩,⟨Z1885,(R Z5690 u100 100),Z1885,Z1885⟩,⟨Z2738,Z7182,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4162,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z978 28),(R Z5090 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2044,Z6083,Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z7431,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4560,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R (R Z5229 u86 86) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2256,Z6850,Z2256,Z2256⟩,⟨Z3451,Z7784,Z3451,Z3451⟩⟩,⟨⟨Z561,(R Z4801 u100 100),Z561,Z561⟩,⟨(R u96 Z1585 96),Z5486,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2454,Z7016,Z2454,Z2454⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z4964 u78 78),Z811,Z811⟩,⟨Z1922,Z5732,Z1922,Z1922⟩,⟨Z2833,Z7244,Z2833,Z2833⟩⟩,⟨⟨Z286,(R Z4248 u86 86),Z286,Z286⟩,⟨Z1023,(R Z5127 u100 100),Z1023,Z1023⟩,⟨Z2080,Z6733,Z2080,Z2080⟩,⟨(R Z3233 u64 64),Z7505,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4668,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5290 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2278 107),Z6888,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3503⟩,⟨⟨(R Z593 u92 92),(R Z4822 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z7061,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R Z5010 u78 78),Z877,Z877⟩,⟨(R (R Z1974 u110 110) u118 118),Z5778,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u115 Z2864 115),Z7301,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z320 71),Z4360,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5153,Z1079,Z1079⟩,⟨Z2151,Z6758,Z2151,Z2151⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4739 u78 78) u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1381,(R Z5427 u93 93),Z1381,Z1381⟩,⟨Z2336,Z6911,Z2336,Z2336⟩,Z3564⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4857,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1757,(R Z5564 u93 93),Z1757,Z1757⟩,⟨Z2570,Z7086,Z2570,Z2570⟩,Z3783⟩⟩,⟨⟨⟨Z159,(R Z4096 u78 78),Z159,Z159⟩,⟨(R Z942 u51 51),(R Z5052 u78 78),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u71 Z2012 71),Z5842,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7346,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5188,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2220 107),Z6795,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3386,Z7662,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z535 107),Z4765,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1414 28),Z5458,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2427 u43 43),Z6939,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3608⟩,⟨⟨(R u7 Z716 7),Z4888,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z5661 u100 100),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨(R u115 Z2655 115),Z7145,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4926 u78 78) u86 86),Z776,Z776⟩,⟨Z1895,(R Z5695 u100 100),Z1895,Z1895⟩,⟨(R Z2744 u54 54),Z7203,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4182,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),Z5095,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2053,Z6383,Z2053,Z2053⟩,⟨(R u28 Z3081 28),Z7462,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R (R Z5250 u86 86) u100 100),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2260,Z6863,Z2260,Z2260⟩,⟨Z3458,Z7808,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z565 28),Z4806,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1605 u93 93),Z5491,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2472,Z7037,Z2472,Z2472⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z4975 u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R Z2850 u51 51),Z7267,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4322 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1038,(R Z5132 u100 100),Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z6740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7514,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z447,Z4688,Z447,Z447⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5297 u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2287,Z6893,Z2287,Z2287⟩,Z3519⟩,⟨⟨(R Z598 u92 92),(R Z4839 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1706,(R (R Z5528 u93 93) u100 100),Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z7069,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,(R Z5018 u78 78),Z894,Z894⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u115 Z2869 115),Z7307,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5165,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6765,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3353,Z7607,Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z4747 u78 78),Z493,Z493⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5443 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6921,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨(R Z1761 u100 100),(R Z5575 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7090,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩⟩,⟨⟨⟨Z163,(R Z4114 u78 78),Z163,Z163⟩,⟨Z948,(R (R Z5059 u86 86) u93 93),Z948,Z948⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7366,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4487 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5210 u86 86) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2228 107),Z6803,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3415,Z7675,Z3415,Z3415⟩⟩,⟨⟨Z547,(R (R Z4770 u86 86) u93 93),Z547,Z547⟩,⟨(R Z1469 u30 30),Z5463,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2431,Z6954,Z2431,Z2431⟩,Z3613⟩,⟨⟨(R u7 Z723 7),Z4898,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5666 u100 100),Z1823,Z1823⟩,⟨(R u116 (R u115 Z2694 115) 116),Z7153,(R u116 (R u115 Z2694 115) 116),(R u116 (R u115 Z2694 115) 116)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z4906 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,(R Z5680 u100 100),Z1833,Z1833⟩,⟨(R u116 Z2703 116),Z7163,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z184,Z4130,Z184,Z184⟩,⟨Z964,(R Z5066 u86 86),Z964,Z964⟩,⟨Z2031,Z5862,Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7385,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4500 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5216 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6814,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3428,Z7712,Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z4777 u86 86),Z553,Z553⟩,⟨Z1568,Z5470,Z1568,Z1568⟩,⟨Z2437,Z6978,Z2437,Z2437⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u32 32),(R (R Z4952 u78 78) u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1903,(R Z5705 u100 100),Z1903,Z1903⟩,⟨(R (R Z2767 u118 118) u125 125),Z7221,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z261,Z4188,Z261,Z261⟩,⟨(R u116 Z1003 116),Z5101,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2070,Z6716,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7490,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u86 86),(R Z5258 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2266 u43 43),Z6871,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3473,Z7833,Z3473,Z3473⟩⟩,⟨⟨Z577,Z4812,Z577,Z577⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5498,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2485,Z7049,Z2485,Z2485⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R Z4994 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5768,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z7279,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z309 7),Z4338,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5138,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6748,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z459 26),Z4724,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 Z1346 28),(R Z5312 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2316 u46 46),Z6898,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3531⟩,⟨⟨Z618,(R Z4846 u100 100),Z618,Z618⟩,⟨Z1729,(R Z5544 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4064 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z914 u90 90),(R Z5038 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7316,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4396 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5174,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6773,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3373,Z7622,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u43 43),Z4753,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5450 u100 100),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2404,Z6927,Z2404,Z2404⟩,Z3586⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4877,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1766,(R Z5586 u93 93),Z1766,Z1766⟩,⟨(R u116 (R u115 Z2642 115) 116),Z7106,(R u116 (R u115 Z2642 115) 116),(R u116 (R u115 Z2642 115) 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z4911 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1874,(R Z5685 u100 100),Z1874,Z1874⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7176,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4144 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z973,(R Z5071 u86 86),Z973,Z973⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨(R u121 Z2962 121),Z7417,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4528,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1186,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1186,Z1186⟩,⟨Z2253,Z6832,Z2253,Z2253⟩,⟨Z3445,Z7722,Z3445,Z3445⟩⟩,⟨⟨Z557,(R Z4782 u86 86),Z557,Z557⟩,⟨(R Z1578 u32 32),Z5482,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2444 107),Z7003,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z803 96),(R Z4959 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨Z2825,Z7234,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4224 u86 86),Z269,Z269⟩,⟨(R u116 Z1012 116),(R Z5111 u93 93),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2077 u100 100),Z6725,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3228,Z7496,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5270 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2272 107),Z6885,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3498⟩,⟨⟨Z585,(R Z4818 u93 93),Z585,Z585⟩,⟨(R u65 Z1689 65),Z5506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7056,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R Z4999 u78 78) u100 100),Z859,Z859⟩,⟨(R (R Z1971 u110 110) u118 118),Z5773,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2860,Z7298,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z317 7),Z4348,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5149,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),Z6753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7553,Z3323,Z3323⟩⟩,⟨⟨Z481,(R (R Z4734 u78 78) u86 86),Z481,Z481⟩,⟨Z1367,(R Z5423 u93 93),Z1367,Z1367⟩,⟨Z2321,Z6904,Z2321,Z2321⟩,Z3547⟩,⟨⟨Z625,Z4852,Z625,Z625⟩,⟨Z1746,(R Z5559 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z7082,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4082 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5044 u78 78),Z938,Z938⟩,⟨(R u7 Z1997 7),Z5837,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2911 116),Z7336,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z334,(R Z4416 u93 93),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5180,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2216 107),Z6787,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z526 107),Z4761,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z5454,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,Z3594⟩,⟨⟨(R u7 Z710 7),Z4885,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1790 u43 43) u51 51),(R Z5657 u100 100),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R u116 (R u115 Z2649 115) 116),Z7122,(R u116 (R u115 Z2649 115) 116),(R u116 (R u115 Z2649 115) 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z762,(R Z4919 u78 78),Z762,Z762⟩,⟨Z1888,(R Z5691 u100 100),Z1888,Z1888⟩,⟨(R Z2740 u54 54),Z7184,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4168,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),Z5091,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2047,Z6115,Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7438,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4568,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u32 32),(R (R Z5233 u86 86) u93 93),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2257,Z6856,Z2257,Z2257⟩,⟨Z3454,Z7798,Z3454,Z3454⟩⟩,⟨⟨(R u28 Z562 28),Z4802,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1586 96),Z5487,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2459,Z7022,Z2459,Z2459⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4965 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨Z2834,Z7259,Z2834,Z2834⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4252 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1025,(R Z5128 u100 100),Z1025,Z1025⟩,⟨(R Z2081 u100 100),Z6734,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3234 u64 64),Z7506,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z436,Z4670,Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5292 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z6889,Z2280,Z2280⟩,Z3505⟩,⟨⟨(R Z595 u92 92),(R Z4823 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1698 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7062,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z879 26),(R Z5014 u78 78),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5783,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2865,Z7302,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),Z4361,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5154,Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z6759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨(R Z490 u90 90),(R Z4741 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1384,(R Z5428 u93 93),Z1384,Z1384⟩,⟨Z2339,Z6918,Z2339,Z2339⟩,Z3566⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4858,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1758,(R Z5565 u93 93),Z1758,Z1758⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7087,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨Z160,(R Z4100 u78 78),Z160,Z160⟩,⟨(R Z943 u51 51),(R Z5054 u78 78),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2013 71),Z5848,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z7347,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5190,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),Z6799,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3388,Z7667,Z3388,Z3388⟩⟩,⟨⟨(R u107 Z538 107),Z4766,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5460,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u107 Z2428 107),Z6940,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3609⟩,⟨⟨(R u7 Z719 7),Z4891,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5662 u100 100),Z1819,Z1819⟩,⟨(R u115 Z2658 115),Z7146,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R (R Z4927 u78 78) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1897,(R Z5696 u100 100),Z1897,Z1897⟩,⟨Z2757,Z7204,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4184,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z997,Z5096,Z997,Z997⟩,⟨Z2054,Z6471,Z2054,Z2054⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7468,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4583,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),(R (R Z5251 u86 86) u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2261,Z6864,Z2261,Z2261⟩,⟨Z3469,Z7818,Z3469,Z3469⟩⟩,⟨⟨(R u28 Z566 28),Z4807,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5492,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7038,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R Z4977 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨(R Z2851 u51 51),Z7272,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4324 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1041,(R Z5134 u100 100),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6741,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7515,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z452 26),Z4692,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5301 u86 86),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2294 u100 100),Z6894,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3521⟩,⟨⟨Z599,(R Z4841 u100 100),Z599,Z599⟩,⟨Z1712,(R (R Z5529 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z7070,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R Z5019 u78 78),Z906,Z906⟩,⟨(R u7 Z1984 7),Z5788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2875,Z7308,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z326 71),Z4366,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5168,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2166,Z6766,Z2166,Z2166⟩,⟨Z3355,Z7612,Z3355,Z3355⟩⟩,⟨⟨Z499,(R Z4748 u78 78),Z499,Z499⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5444 u100 100),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6923,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z657,Z4864,Z657,Z657⟩,⟨(R Z1762 u100 100),(R Z5576 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2590 116),Z7091,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3822⟩⟩,⟨⟨⟨Z164,(R Z4116 u78 78),Z164,Z164⟩,⟨(R u115 Z950 115),(R (R Z5061 u86 86) u100 100),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u71 Z2021 71),Z5858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z7371,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4488 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5211 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),Z6805,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3422,Z7677,Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R Z4772 u86 86) u100 100),Z548,Z548⟩,⟨(R Z1470 u30 30),Z5465,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2432 107),Z6955,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3620⟩,⟨⟨(R u7 Z725 7),Z4899,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z5668 u100 100),Z1825,Z1825⟩,⟨(R u116 (R u115 Z2696 115) 116),Z7154,(R u116 (R u115 Z2696 115) 116),(R u116 (R u115 Z2696 115) 116)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z4907 u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R Z5681 u100 100),Z1836,Z1836⟩,⟨(R u116 Z2705 116),Z7173,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z188,Z4132,Z188,Z188⟩,⟨Z970,(R Z5067 u86 86),Z970,Z970⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4506 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5219 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2240 107) u123 123),Z6815,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3430,Z7718,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z554 28),(R Z4778 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1574 u32 32),Z5471,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2438 107),Z6986,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z790 96),(R (R Z4954 u78 78) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1905,(R Z5707 u100 100),Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),Z7227,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z264,(R Z4196 u86 86),Z264,Z264⟩,⟨(R u116 Z1006 116),(R (R Z5103 u93 93) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2071,Z6717,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7493,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4636,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5260 u86 86),Z1235,Z1235⟩,⟨Z2268,Z6873,Z2268,Z2268⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩,⟨⟨Z579,(R (R Z4814 u93 93) u100 100),Z579,Z579⟩,⟨(R u1 Z1663 1),Z5503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z7053,Z2487,Z2487⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R (R Z4995 u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5770,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u115 Z2856 115),Z7293,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1062,Z5141,Z1062,Z1062⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6749,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z460 26),Z4730,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u28 Z1347 28),(R (R Z5419 u93 93) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2318 u46 46),Z6900,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3534⟩,⟨⟨Z620,(R Z4847 u100 100),Z620,Z620⟩,⟨Z1732,(R Z5547 u93 93),Z1732,Z1732⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7076,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5039 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1993 7),Z5827,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7326,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5175,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),Z6775,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3375,Z7636,Z3375,Z3375⟩⟩,⟨⟨(R Z519 u43 43),(R Z4754 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1402 28),(R Z5451 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2405,Z6928,Z2405,Z2405⟩,Z3589⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4881,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),(R Z5653 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u115 Z2643 115) 116),Z7107,(R u116 (R u115 Z2643 115) 116),(R u116 (R u115 Z2643 115) 116)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R Z4914 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1876,(R Z5687 u100 100),Z1876,Z1876⟩,⟨Z2719,Z7177,Z2719,Z2719⟩⟩,⟨⟨(R Z192 u100 100),Z4150,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z975 28),(R Z5072 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2041,Z6031,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7420,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4532,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R (R Z5224 u86 86) u93 93),Z1195,Z1195⟩,⟨Z2254,Z6833,Z2254,Z2254⟩,⟨Z3446,Z7782,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z558 28),(R Z4783 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1579,Z5484,Z1579,Z1579⟩,⟨(R u107 Z2446 107),Z7010,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z804 96),(R Z4960 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1920,Z5729,Z1920,Z1920⟩,⟨Z2827,Z7241,Z2827,Z2827⟩⟩,⟨⟨Z270,(R Z4240 u86 86),Z270,Z270⟩,⟨(R u116 Z1015 116),(R Z5113 u93 93),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2078 u100 100),Z6731,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3231,Z7498,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),Z4665,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z5275 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2274 107),Z6886,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3500⟩,⟨⟨Z587,(R Z4819 u93 93),Z587,Z587⟩,⟨(R u65 Z1692 65),Z5508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7059,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R Z5000 u78 78) u100 100),Z864,Z864⟩,⟨(R Z1972 u110 110),Z5776,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u115 Z2862 115),Z7299,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u71 Z318 71),Z4354,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5150,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,Z6756,Z2136,Z2136⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4736 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1378,(R Z5424 u93 93),Z1378,Z1378⟩,⟨Z2332,Z6905,Z2332,Z2332⟩,Z3550⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4853,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1755,(R Z5560 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z7083,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u51 51),(R Z5045 u78 78),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2007 71),Z5840,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,Z7337,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),(R Z4469 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5181,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2217 107),Z6793,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3384,Z7659,Z3384,Z3384⟩⟩,⟨⟨(R u107 Z529 107),Z4762,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5456,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R Z2423 u43 43),Z6937,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3595⟩,⟨⟨(R u7 Z713 7),Z4886,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5659 u100 100),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R u115 Z2651 115),Z7124,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z765,(R Z4920 u78 78),Z765,Z765⟩,⟨Z1893,(R Z5692 u100 100),Z1893,Z1893⟩,⟨(R Z2741 u54 54),Z7195,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4176,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z5092,Z982,Z982⟩,⟨Z2050,Z6171,Z2050,Z2050⟩,⟨(R u57 Z3031 57),Z7455,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,Z4576,Z386,Z386⟩,⟨Z1205,(R (R Z5234 u86 86) u93 93),Z1205,Z1205⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,⟨Z3455,Z7799,Z3455,Z3455⟩⟩,⟨⟨(R u28 Z563 28),Z4803,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1588 96),Z5488,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2461,Z7023,Z2461,Z2461⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4009,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨Z2839,Z7265,Z2839,Z2839⟩⟩,⟨⟨(R Z295 u78 78),(R Z4316 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1028,(R Z5130 u100 100),Z1028,Z1028⟩,⟨(R Z2082 u100 100),Z6735,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3235 u64 64),Z7507,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z440,Z4684,Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5295 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2281,Z6890,Z2281,Z2281⟩,Z3506⟩,⟨⟨(R Z596 u92 92),(R Z4824 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),(R (R Z5525 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z882 26),(R Z5015 u78 78),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5784,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2866,Z7303,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5155,Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z6760,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4744 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5429 u93 93),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6919,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R Z651 u93 93),Z4860,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1759 u100 100),(R Z5570 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7088,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨Z161,(R Z4108 u78 78),Z161,Z161⟩,⟨Z945,(R Z5056 u78 78),Z945,Z945⟩,⟨(R u71 Z2016 71),Z5849,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7349,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4484 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5191,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2224 107),Z6800,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3390,Z7673,Z3390,Z3390⟩⟩,⟨⟨Z540,Z4767,Z540,Z540⟩,⟨Z1461,Z5461,Z1461,Z1461⟩,⟨Z2429,Z6951,Z2429,Z2429⟩,Z3610⟩,⟨⟨(R u7 Z720 7),Z4892,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5664 u100 100),Z1820,Z1820⟩,⟨(R (R u115 Z2665 115) u123 123),Z7147,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z4931 u78 78) u86 86),Z780,Z780⟩,⟨Z1899,(R Z5697 u100 100),Z1899,Z1899⟩,⟨Z2761,Z7207,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4185,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z999,Z5098,Z999,Z999⟩,⟨Z2055,Z6675,Z2055,Z2055⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7474,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),(R (R Z5255 u86 86) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2262,Z6865,Z2262,Z2262⟩,⟨Z3470,Z7819,Z3470,Z3470⟩⟩,⟨⟨Z573,Z4809,Z573,Z573⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5495,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7046,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R Z4978 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z5750,Z1937,Z1937⟩,⟨(R u115 Z2852 115),Z7273,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4328,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R Z5135 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z6742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7516,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z453,Z4716,Z453,Z453⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5302 u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3522⟩,⟨⟨Z602,(R Z4842 u100 100),Z602,Z602⟩,⟨Z1723,(R (R Z5530 u93 93) u100 100),Z1723,Z1723⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7071,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3759⟩⟩,⟨⟨⟨Z87,(R Z4052 u78 78),Z87,Z87⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5020 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7309,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4376 u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨Z2171,Z6767,Z2171,Z2171⟩,⟨Z3357,Z7618,Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4749 u78 78),Z514,Z514⟩,⟨(R Z1393 u123 123),(R Z5446 u100 100),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2347 u125 125),Z6924,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3581⟩,⟨⟨Z663,Z4865,Z663,Z663⟩,⟨Z1763,(R Z5582 u93 93),Z1763,Z1763⟩,⟨(R u116 Z2602 116),Z7101,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3823⟩⟩,⟨⟨⟨Z165,(R Z4118 u78 78),Z165,Z165⟩,⟨(R u115 Z952 115),(R Z5062 u86 86),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u71 Z2022 71),Z5859,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),Z7377,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4489 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5212 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),Z6807,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3424,Z7699,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z549 28),(R Z4773 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1472 u30 30),Z5466,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2433 107),Z6965,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3642⟩,⟨⟨(R u71 Z733 71),Z4901,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z5669 u100 100),Z1827,Z1827⟩,⟨(R u116 (R u115 Z2697 115) 116),Z7158,(R u116 (R u115 Z2697 115) 116),(R u116 (R u115 Z2697 115) 116)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34538 ok34538)
